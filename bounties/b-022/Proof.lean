import Geppetto


private theorem readU64_writeU64_disj_nat {st : LeanSVM.SvmState} {a b v : UInt64}
    (h : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat)
    (ha : a.toNat + 8 < 2 ^ 64) (hb : b.toNat + 8 < 2 ^ 64) :
    (st.writeU64 a v).readU64 b = st.readU64 b := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  apply LeanSVM.SvmState.readU64_writeU64_disjoint
  · rcases h with h | h
    · left
      apply UInt64.le_iff_toNat_le.mpr
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
      omega
    · right
      apply UInt64.le_iff_toNat_le.mpr
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
      omega
  · apply UInt64.le_iff_toNat_le.mpr
    have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    omega
  · apply UInt64.le_iff_toNat_le.mpr
    have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    omega

set_option maxHeartbeats 3200000 in
open LeanSVM in
theorem Geppetto.Verify.close_exact (target recipient : AccountView) (s s' : SvmState)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') :
    s'.readU64 (target + ABI.accLamportsOffset) = 0 ∧
    s'.readU64 (recipient + ABI.accLamportsOffset) =
      s.readU64 (recipient + ABI.accLamportsOffset) + s.readU64 (target + ABI.accLamportsOffset) ∧
    s'.readU64 (target + ABI.accDataLenOffset) = 0 ∧
    ∀ k : UInt64, k < 32 → s'.mem (target + ABI.accOwnerOffset + k) = 0 := by
  unfold Geppetto.AccountView.close at h
  dsimp only [bind, SolanaM.bind] at h
  cases hw1 : Geppetto.AccountView.requireWritable target Geppetto.ProgramError.invalidAccountData s with
  | err _ _ => rw [hw1] at h; cases h
  | ok _ sw1 =>
    rw [hw1] at h; dsimp only at h
    rcases (LeanSVM.Verify.requireWritable_ok_iff target _ s sw1).mp hw1 with ⟨-, hsw1⟩
    rw [hsw1] at h
    cases hw2 : Geppetto.AccountView.requireWritable recipient Geppetto.ProgramError.invalidAccountData s with
    | err _ _ => rw [hw2] at h; cases h
    | ok _ sw2 =>
      rw [hw2] at h; dsimp only at h
      rcases (LeanSVM.Verify.requireWritable_ok_iff recipient _ s sw2).mp hw2 with ⟨-, hsw2⟩
      rw [hsw2] at h
      cases hsame : pubkeyEq (LeanSVM.AccountView.keyPtr target) (LeanSVM.AccountView.keyPtr recipient) s with
      | err _ _ => rw [hsame] at h; cases h
      | ok isSame ss =>
        rw [hsame] at h; dsimp only at h
        have hsp := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ isSame s ss).mp hsame
        rw [hsp.2] at h
        cases isSame
        · unfold SolanaM.require at h; simp only [Bool.not_false, ↓reduceIte, SolanaM.pure] at h
          unfold LeanSVM.AccountView.lamports LeanSVM.rawLoadU64 at h
          dsimp only at h
          cases hadd : checkedAdd64 (s.readU64 (recipient + ABI.accLamportsOffset))
              (s.readU64 (target + ABI.accLamportsOffset)) s with
          | err _ _ => rw [hadd] at h; cases h
          | ok newRec sadd =>
            rw [hadd] at h; dsimp only at h
            rcases (LeanSVM.Verify.checkedAdd64_ok_iff _ _ newRec s sadd).mp hadd with ⟨-, hnew, -, hsadd⟩
            rw [hsadd] at h
            unfold LeanSVM.AccountView.setLamports LeanSVM.AccountView.dataLen
              LeanSVM.AccountView.dataPtr LeanSVM.AccountView.ownerPtr
              LeanSVM.rawStoreU64 LeanSVM.rawLoadU64 at h
            dsimp only [bind, SolanaM.bind, SolanaM.pure] at h
            have h8nat : (8 : UInt64).toNat = 8 := rfl
            have h40nat : (40 : UInt64).toNat = 40 := rfl
            have htgtN : target.toNat + 256 ≤ 2 ^ 64 := by
              have h1 := UInt64.le_iff_toNat_le.mp htgt
              have h2 : (0xFFFFFFFFFFFFFF00 : UInt64).toNat = 2 ^ 64 - 256 := by decide
              omega
            have hrecN : (recipient + ABI.accLamportsOffset).toNat + 9 ≤ 2 ^ 64 := by
              have h1 := UInt64.le_iff_toNat_le.mp hrec
              have h2 : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
              omega
            have tN : ∀ n : UInt64, n.toNat ≤ 96 → (target + n).toNat = target.toNat + n.toNat := by
              intro n hn
              rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
            have e40 : (target + ABI.accOwnerOffset).toNat = target.toNat + 40 := tN 40 (by decide)
            have e48 : (target + ABI.accOwnerOffset + 8).toNat = target.toNat + 48 := by
              have : target + 40 + 8 = target + 48 := by
                apply UInt64.toBitVec_inj.mp; exact BitVec.add_assoc _ _ _
              rw [this]; exact tN 48 (by decide)
            have e56 : (target + ABI.accOwnerOffset + 16).toNat = target.toNat + 56 := by
              have : target + ABI.accOwnerOffset + 16 = target + 56 := by
                apply UInt64.toBitVec_inj.mp; exact BitVec.add_assoc _ _ _
              rw [this]; exact tN 56 (by decide)
            have e64 : (target + ABI.accOwnerOffset + 24).toNat = target.toNat + 64 := by
              have : target + ABI.accOwnerOffset + 24 = target + 64 := by
                apply UInt64.toBitVec_inj.mp; exact BitVec.add_assoc _ _ _
              rw [this]; exact tN 64 (by decide)
            have e72 : (target + ABI.accLamportsOffset).toNat = target.toNat + 72 := tN 72 (by decide)
            have e80 : (target + ABI.accDataLenOffset).toNat = target.toNat + 80 := tN 80 (by decide)
            have e88 : (target + ABI.accDataOffset).toNat = target.toNat + 88 := tN 88 (by decide)
            have hdisjN : (recipient + ABI.accLamportsOffset).toNat + 8 ≤ target.toNat + 40 ∨
                target.toNat + 96 ≤ (recipient + ABI.accLamportsOffset).toNat := by
              rcases hdisj with h | h
              · left
                have h1 := UInt64.le_iff_toNat_le.mp h
                rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), e40] at h1
                omega
              · right
                have h1 := UInt64.le_iff_toNat_le.mp h
                have e96 : (target + ABI.accDataOffset + 8).toNat = target.toNat + 96 := by
                  have hassoc : target + ABI.accDataOffset + 8 = target + 96 := by
                    apply UInt64.toBitVec_inj.mp; exact BitVec.add_assoc _ _ _
                  rw [hassoc]; exact tN 96 (by decide)
                rw [e96] at h1
                omega
            by_cases hd : ((s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
                (recipient + ABI.accLamportsOffset) newRec).readU64
                (target + ABI.accDataLenOffset) ≥ 8
            · rw [if_pos hd] at h
              dsimp only [SolanaM.bind] at h
              injection h with _ hs'
              subst hs'
              generalize hA1 : s.writeU64 (target + ABI.accLamportsOffset) 0 = A1
              generalize hA2 : A1.writeU64 (recipient + ABI.accLamportsOffset) newRec = A2
              generalize hA3 : A2.writeU64 (target + ABI.accDataOffset) 0 = A3
              generalize hA4 : A3.writeU64 (target + ABI.accDataLenOffset) 0 = A4
              generalize hA5 : A4.writeU64 (target + ABI.accOwnerOffset) 0 = A5
              generalize hA6 : A5.writeU64 (target + ABI.accOwnerOffset + 8) 0 = A6
              generalize hA7 : A6.writeU64 (target + ABI.accOwnerOffset + 16) 0 = A7
              generalize hA8 : A7.writeU64 (target + ABI.accOwnerOffset + 24) 0 = A8
              have rd : ∀ (st : LeanSVM.SvmState) (a b v : UInt64),
                  a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat →
                  a.toNat + 8 < 2 ^ 64 → b.toNat + 8 < 2 ^ 64 →
                  (st.writeU64 a v).readU64 b = st.readU64 b :=
                fun st a b v h ha hb => readU64_writeU64_disj_nat h ha hb
              refine ⟨?_, ?_, ?_, ?_⟩
              · have s8 : A8.readU64 (target + ABI.accLamportsOffset) =
                    A7.readU64 (target + ABI.accLamportsOffset) := by
                  rw [← hA8]; exact rd A7 _ _ _ (by simp only [e64, e72]; omega) (by simp only [e64]; omega)
                    (by simp only [e72]; omega)
                have s7 : A7.readU64 (target + ABI.accLamportsOffset) =
                    A6.readU64 (target + ABI.accLamportsOffset) := by
                  rw [← hA7]; exact rd A6 _ _ _ (by simp only [e56, e72]; omega) (by simp only [e56]; omega)
                    (by simp only [e72]; omega)
                have s6 : A6.readU64 (target + ABI.accLamportsOffset) =
                    A5.readU64 (target + ABI.accLamportsOffset) := by
                  rw [← hA6]; exact rd A5 _ _ _ (by simp only [e48, e72]; omega) (by simp only [e48]; omega)
                    (by simp only [e72]; omega)
                have s5 : A5.readU64 (target + ABI.accLamportsOffset) =
                    A4.readU64 (target + ABI.accLamportsOffset) := by
                  rw [← hA5]; exact rd A4 _ _ _ (by simp only [e40, e72]; omega) (by simp only [e40]; omega)
                    (by simp only [e72]; omega)
                have s4 : A4.readU64 (target + ABI.accLamportsOffset) =
                    A3.readU64 (target + ABI.accLamportsOffset) := by
                  rw [← hA4]; exact rd A3 _ _ _ (by simp only [e80, e72]; omega) (by simp only [e80]; omega)
                    (by simp only [e72]; omega)
                have s3 : A3.readU64 (target + ABI.accLamportsOffset) =
                    A2.readU64 (target + ABI.accLamportsOffset) := by
                  rw [← hA3]
                  exact rd A2 _ _ _ (by simp only [e88, e72]; omega)
                    (by simp only [e88]; omega) (by simp only [e72]; omega)
                have s2 : A2.readU64 (target + ABI.accLamportsOffset) =
                    A1.readU64 (target + ABI.accLamportsOffset) := by
                  rw [← hA2]; exact rd A1 _ _ _ (by simp only [e72]; omega) (by omega)
                    (by simp only [e72]; omega)
                rw [s8, s7, s6, s5, s4, s3, s2]
                rw [← hA1]; exact LeanSVM.SvmState.readU64_writeU64_same _ _ _
              · have s8 : A8.readU64 (recipient + ABI.accLamportsOffset) =
                    A7.readU64 (recipient + ABI.accLamportsOffset) := by
                  rw [← hA8]; exact rd A7 _ _ _ (by simp only [e64]; omega) (by simp only [e64]; omega) (by omega)
                have s7 : A7.readU64 (recipient + ABI.accLamportsOffset) =
                    A6.readU64 (recipient + ABI.accLamportsOffset) := by
                  rw [← hA7]; exact rd A6 _ _ _ (by simp only [e56]; omega) (by simp only [e56]; omega) (by omega)
                have s6 : A6.readU64 (recipient + ABI.accLamportsOffset) =
                    A5.readU64 (recipient + ABI.accLamportsOffset) := by
                  rw [← hA6]; exact rd A5 _ _ _ (by simp only [e48]; omega) (by simp only [e48]; omega) (by omega)
                have s5 : A5.readU64 (recipient + ABI.accLamportsOffset) =
                    A4.readU64 (recipient + ABI.accLamportsOffset) := by
                  rw [← hA5]; exact rd A4 _ _ _ (by simp only [e40]; omega) (by simp only [e40]; omega) (by omega)
                have s4 : A4.readU64 (recipient + ABI.accLamportsOffset) =
                    A3.readU64 (recipient + ABI.accLamportsOffset) := by
                  rw [← hA4]; exact rd A3 _ _ _ (by simp only [e80]; omega) (by simp only [e80]; omega) (by omega)
                have s3 : A3.readU64 (recipient + ABI.accLamportsOffset) =
                    A2.readU64 (recipient + ABI.accLamportsOffset) := by
                  rw [← hA3]
                  exact rd A2 _ _ _ (by simp only [e88]; omega)
                    (by simp only [e88]; omega) (by omega)
                rw [s8, s7, s6, s5, s4, s3, ← hA2, LeanSVM.SvmState.readU64_writeU64_same, hnew]
              · have s8 : A8.readU64 (target + ABI.accDataLenOffset) =
                    A7.readU64 (target + ABI.accDataLenOffset) := by
                  rw [← hA8]; exact rd A7 _ _ _ (by simp only [e64, e80]; omega) (by simp only [e64]; omega)
                    (by simp only [e80]; omega)
                have s7 : A7.readU64 (target + ABI.accDataLenOffset) =
                    A6.readU64 (target + ABI.accDataLenOffset) := by
                  rw [← hA7]; exact rd A6 _ _ _ (by simp only [e56, e80]; omega) (by simp only [e56]; omega)
                    (by simp only [e80]; omega)
                have s6 : A6.readU64 (target + ABI.accDataLenOffset) =
                    A5.readU64 (target + ABI.accDataLenOffset) := by
                  rw [← hA6]; exact rd A5 _ _ _ (by simp only [e48, e80]; omega) (by simp only [e48]; omega)
                    (by simp only [e80]; omega)
                have s5 : A5.readU64 (target + ABI.accDataLenOffset) =
                    A4.readU64 (target + ABI.accDataLenOffset) := by
                  rw [← hA5]; exact rd A4 _ _ _ (by simp only [e40, e80]; omega) (by simp only [e40]; omega)
                    (by simp only [e80]; omega)
                rw [s8, s7, s6, s5, ← hA4]
                exact LeanSVM.SvmState.readU64_writeU64_same _ _ _
              · intro k hk
                have hkN : k.toNat < 32 := UInt64.lt_iff_toNat_lt.mp hk
                have eK : (target + ABI.accOwnerOffset + k).toNat =
                    target.toNat + 40 + k.toNat := by
                  have hassoc : target + ABI.accOwnerOffset + k = target + (40 + k) := by
                    apply UInt64.toBitVec_inj.mp; exact BitVec.add_assoc _ _ _
                  rw [hassoc, tN (40 + k) (by
                    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega),
                    UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
                  omega
                by_cases hk1 : k.toNat < 8
                · have s8 : A8.mem (target + ABI.accOwnerOffset + k) =
                      A7.mem (target + ABI.accOwnerOffset + k) := by
                    rw [← hA8]; exact LeanSVM.CPI.mem_writeU64_outside_nat A7 _ _ _
                      (by simp only [e64]; omega) (by simp only [e64, eK]; omega)
                  have s7 : A7.mem (target + ABI.accOwnerOffset + k) =
                      A6.mem (target + ABI.accOwnerOffset + k) := by
                    rw [← hA7]; exact LeanSVM.CPI.mem_writeU64_outside_nat A6 _ _ _
                      (by simp only [e56]; omega) (by simp only [e56, eK]; omega)
                  have s6 : A6.mem (target + ABI.accOwnerOffset + k) =
                      A5.mem (target + ABI.accOwnerOffset + k) := by
                    rw [← hA6]; exact LeanSVM.CPI.mem_writeU64_outside_nat A5 _ _ _
                      (by simp only [e48]; omega) (by simp only [e48, eK]; omega)
                  rw [s8, s7, s6]
                  rw [← hA5]; exact LeanSVM.CPI.mem_writeU64_zero_inside A4 _ _
                    (by simp only [e40]; omega) (by simp only [e40, eK]; omega)
                    (by simp only [e40, eK]; omega)
                by_cases hk2 : k.toNat < 16
                · have s8 : A8.mem (target + ABI.accOwnerOffset + k) =
                      A7.mem (target + ABI.accOwnerOffset + k) := by
                    rw [← hA8]; exact LeanSVM.CPI.mem_writeU64_outside_nat A7 _ _ _
                      (by simp only [e64]; omega) (by simp only [e64, eK]; omega)
                  have s7 : A7.mem (target + ABI.accOwnerOffset + k) =
                      A6.mem (target + ABI.accOwnerOffset + k) := by
                    rw [← hA7]; exact LeanSVM.CPI.mem_writeU64_outside_nat A6 _ _ _
                      (by simp only [e56]; omega) (by simp only [e56, eK]; omega)
                  rw [s8, s7]
                  rw [← hA6]; exact LeanSVM.CPI.mem_writeU64_zero_inside A5 _ _
                    (by simp only [e48]; omega) (by simp only [e48, eK]; omega)
                    (by simp only [e48, eK]; omega)
                by_cases hk3 : k.toNat < 24
                · have s8 : A8.mem (target + ABI.accOwnerOffset + k) =
                      A7.mem (target + ABI.accOwnerOffset + k) := by
                    rw [← hA8]; exact LeanSVM.CPI.mem_writeU64_outside_nat A7 _ _ _
                      (by simp only [e64]; omega) (by simp only [e64, eK]; omega)
                  rw [s8]
                  rw [← hA7]; exact LeanSVM.CPI.mem_writeU64_zero_inside A6 _ _
                    (by simp only [e56]; omega) (by simp only [e56, eK]; omega)
                    (by simp only [e56, eK]; omega)
                · rw [← hA8]; exact LeanSVM.CPI.mem_writeU64_zero_inside A7 _ _
                    (by simp only [e64]; omega) (by simp only [e64, eK]; omega)
                    (by simp only [e64, eK]; omega)
            · rw [if_neg hd] at h
              dsimp only [SolanaM.bind] at h
              injection h with _ hs'
              subst hs'
              generalize hA1 : s.writeU64 (target + ABI.accLamportsOffset) 0 = A1
              generalize hA2 : A1.writeU64 (recipient + ABI.accLamportsOffset) newRec = A2
              generalize hA3 : A2 = A3
              generalize hA4 : A3.writeU64 (target + ABI.accDataLenOffset) 0 = A4
              generalize hA5 : A4.writeU64 (target + ABI.accOwnerOffset) 0 = A5
              generalize hA6 : A5.writeU64 (target + ABI.accOwnerOffset + 8) 0 = A6
              generalize hA7 : A6.writeU64 (target + ABI.accOwnerOffset + 16) 0 = A7
              generalize hA8 : A7.writeU64 (target + ABI.accOwnerOffset + 24) 0 = A8
              have rd : ∀ (st : LeanSVM.SvmState) (a b v : UInt64),
                  a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat →
                  a.toNat + 8 < 2 ^ 64 → b.toNat + 8 < 2 ^ 64 →
                  (st.writeU64 a v).readU64 b = st.readU64 b :=
                fun st a b v h ha hb => readU64_writeU64_disj_nat h ha hb
              refine ⟨?_, ?_, ?_, ?_⟩
              · have s8 : A8.readU64 (target + ABI.accLamportsOffset) =
                    A7.readU64 (target + ABI.accLamportsOffset) := by
                  rw [← hA8]; exact rd A7 _ _ _ (by simp only [e64, e72]; omega) (by simp only [e64]; omega)
                    (by simp only [e72]; omega)
                have s7 : A7.readU64 (target + ABI.accLamportsOffset) =
                    A6.readU64 (target + ABI.accLamportsOffset) := by
                  rw [← hA7]; exact rd A6 _ _ _ (by simp only [e56, e72]; omega) (by simp only [e56]; omega)
                    (by simp only [e72]; omega)
                have s6 : A6.readU64 (target + ABI.accLamportsOffset) =
                    A5.readU64 (target + ABI.accLamportsOffset) := by
                  rw [← hA6]; exact rd A5 _ _ _ (by simp only [e48, e72]; omega) (by simp only [e48]; omega)
                    (by simp only [e72]; omega)
                have s5 : A5.readU64 (target + ABI.accLamportsOffset) =
                    A4.readU64 (target + ABI.accLamportsOffset) := by
                  rw [← hA5]; exact rd A4 _ _ _ (by simp only [e40, e72]; omega) (by simp only [e40]; omega)
                    (by simp only [e72]; omega)
                have s4 : A4.readU64 (target + ABI.accLamportsOffset) =
                    A3.readU64 (target + ABI.accLamportsOffset) := by
                  rw [← hA4]; exact rd A3 _ _ _ (by simp only [e80, e72]; omega) (by simp only [e80]; omega)
                    (by simp only [e72]; omega)
                have s3 : A3.readU64 (target + ABI.accLamportsOffset) =
                    A2.readU64 (target + ABI.accLamportsOffset) := by
                  rw [← hA3]
                have s2 : A2.readU64 (target + ABI.accLamportsOffset) =
                    A1.readU64 (target + ABI.accLamportsOffset) := by
                  rw [← hA2]; exact rd A1 _ _ _ (by simp only [e72]; omega) (by omega)
                    (by simp only [e72]; omega)
                rw [s8, s7, s6, s5, s4, s3, s2]
                rw [← hA1]; exact LeanSVM.SvmState.readU64_writeU64_same _ _ _
              · have s8 : A8.readU64 (recipient + ABI.accLamportsOffset) =
                    A7.readU64 (recipient + ABI.accLamportsOffset) := by
                  rw [← hA8]; exact rd A7 _ _ _ (by simp only [e64]; omega) (by simp only [e64]; omega) (by omega)
                have s7 : A7.readU64 (recipient + ABI.accLamportsOffset) =
                    A6.readU64 (recipient + ABI.accLamportsOffset) := by
                  rw [← hA7]; exact rd A6 _ _ _ (by simp only [e56]; omega) (by simp only [e56]; omega) (by omega)
                have s6 : A6.readU64 (recipient + ABI.accLamportsOffset) =
                    A5.readU64 (recipient + ABI.accLamportsOffset) := by
                  rw [← hA6]; exact rd A5 _ _ _ (by simp only [e48]; omega) (by simp only [e48]; omega) (by omega)
                have s5 : A5.readU64 (recipient + ABI.accLamportsOffset) =
                    A4.readU64 (recipient + ABI.accLamportsOffset) := by
                  rw [← hA5]; exact rd A4 _ _ _ (by simp only [e40]; omega) (by simp only [e40]; omega) (by omega)
                have s4 : A4.readU64 (recipient + ABI.accLamportsOffset) =
                    A3.readU64 (recipient + ABI.accLamportsOffset) := by
                  rw [← hA4]; exact rd A3 _ _ _ (by simp only [e80]; omega) (by simp only [e80]; omega) (by omega)
                have s3 : A3.readU64 (recipient + ABI.accLamportsOffset) =
                    A2.readU64 (recipient + ABI.accLamportsOffset) := by
                  rw [← hA3]
                rw [s8, s7, s6, s5, s4, s3, ← hA2, LeanSVM.SvmState.readU64_writeU64_same, hnew]
              · have s8 : A8.readU64 (target + ABI.accDataLenOffset) =
                    A7.readU64 (target + ABI.accDataLenOffset) := by
                  rw [← hA8]; exact rd A7 _ _ _ (by simp only [e64, e80]; omega) (by simp only [e64]; omega)
                    (by simp only [e80]; omega)
                have s7 : A7.readU64 (target + ABI.accDataLenOffset) =
                    A6.readU64 (target + ABI.accDataLenOffset) := by
                  rw [← hA7]; exact rd A6 _ _ _ (by simp only [e56, e80]; omega) (by simp only [e56]; omega)
                    (by simp only [e80]; omega)
                have s6 : A6.readU64 (target + ABI.accDataLenOffset) =
                    A5.readU64 (target + ABI.accDataLenOffset) := by
                  rw [← hA6]; exact rd A5 _ _ _ (by simp only [e48, e80]; omega) (by simp only [e48]; omega)
                    (by simp only [e80]; omega)
                have s5 : A5.readU64 (target + ABI.accDataLenOffset) =
                    A4.readU64 (target + ABI.accDataLenOffset) := by
                  rw [← hA5]; exact rd A4 _ _ _ (by simp only [e40, e80]; omega) (by simp only [e40]; omega)
                    (by simp only [e80]; omega)
                rw [s8, s7, s6, s5, ← hA4]
                exact LeanSVM.SvmState.readU64_writeU64_same _ _ _
              · intro k hk
                have hkN : k.toNat < 32 := UInt64.lt_iff_toNat_lt.mp hk
                have eK : (target + ABI.accOwnerOffset + k).toNat =
                    target.toNat + 40 + k.toNat := by
                  have hassoc : target + ABI.accOwnerOffset + k = target + (40 + k) := by
                    apply UInt64.toBitVec_inj.mp; exact BitVec.add_assoc _ _ _
                  rw [hassoc, tN (40 + k) (by
                    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega),
                    UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
                  omega
                by_cases hk1 : k.toNat < 8
                · have s8 : A8.mem (target + ABI.accOwnerOffset + k) =
                      A7.mem (target + ABI.accOwnerOffset + k) := by
                    rw [← hA8]; exact LeanSVM.CPI.mem_writeU64_outside_nat A7 _ _ _
                      (by simp only [e64]; omega) (by simp only [e64, eK]; omega)
                  have s7 : A7.mem (target + ABI.accOwnerOffset + k) =
                      A6.mem (target + ABI.accOwnerOffset + k) := by
                    rw [← hA7]; exact LeanSVM.CPI.mem_writeU64_outside_nat A6 _ _ _
                      (by simp only [e56]; omega) (by simp only [e56, eK]; omega)
                  have s6 : A6.mem (target + ABI.accOwnerOffset + k) =
                      A5.mem (target + ABI.accOwnerOffset + k) := by
                    rw [← hA6]; exact LeanSVM.CPI.mem_writeU64_outside_nat A5 _ _ _
                      (by simp only [e48]; omega) (by simp only [e48, eK]; omega)
                  rw [s8, s7, s6]
                  rw [← hA5]; exact LeanSVM.CPI.mem_writeU64_zero_inside A4 _ _
                    (by simp only [e40]; omega) (by simp only [e40, eK]; omega)
                    (by simp only [e40, eK]; omega)
                by_cases hk2 : k.toNat < 16
                · have s8 : A8.mem (target + ABI.accOwnerOffset + k) =
                      A7.mem (target + ABI.accOwnerOffset + k) := by
                    rw [← hA8]; exact LeanSVM.CPI.mem_writeU64_outside_nat A7 _ _ _
                      (by simp only [e64]; omega) (by simp only [e64, eK]; omega)
                  have s7 : A7.mem (target + ABI.accOwnerOffset + k) =
                      A6.mem (target + ABI.accOwnerOffset + k) := by
                    rw [← hA7]; exact LeanSVM.CPI.mem_writeU64_outside_nat A6 _ _ _
                      (by simp only [e56]; omega) (by simp only [e56, eK]; omega)
                  rw [s8, s7]
                  rw [← hA6]; exact LeanSVM.CPI.mem_writeU64_zero_inside A5 _ _
                    (by simp only [e48]; omega) (by simp only [e48, eK]; omega)
                    (by simp only [e48, eK]; omega)
                by_cases hk3 : k.toNat < 24
                · have s8 : A8.mem (target + ABI.accOwnerOffset + k) =
                      A7.mem (target + ABI.accOwnerOffset + k) := by
                    rw [← hA8]; exact LeanSVM.CPI.mem_writeU64_outside_nat A7 _ _ _
                      (by simp only [e64]; omega) (by simp only [e64, eK]; omega)
                  rw [s8]
                  rw [← hA7]; exact LeanSVM.CPI.mem_writeU64_zero_inside A6 _ _
                    (by simp only [e56]; omega) (by simp only [e56, eK]; omega)
                    (by simp only [e56, eK]; omega)
                · rw [← hA8]; exact LeanSVM.CPI.mem_writeU64_zero_inside A7 _ _
                    (by simp only [e64]; omega) (by simp only [e64, eK]; omega)
                    (by simp only [e64, eK]; omega)
        · simp [SolanaM.require, SolanaM.fail] at h
