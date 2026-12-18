import SVM.SBPF.Execute

open SVM.SBPF SVM.SBPF.Memory in
theorem SVM.SBPF.step_ldx_after_stx_same_addr (s : State) (w : Width)
    (dst src dst' src' : Reg) (off off' : Int)
    (notFp : dst' ≠ .r10)
    (writable : s.regions.containsWritable (effectiveAddr (s.regs.get dst) off) w.bytes = true)
    (sameAddr : effectiveAddr (s.regs.get src') off' = effectiveAddr (s.regs.get dst) off) :
    (step (.ldx w dst' src' off') (step (.stx w dst off src) s)).regs.get dst' =
      s.regs.get src % 2 ^ (w.bytes * 8) := by
  have hrange : s.regions.containsRange (effectiveAddr (s.regs.get dst) off) w.bytes = true := by
    unfold RegionTable.containsRange RegionTable.containsWritable at *
    rw [List.any_eq_true] at writable ⊢
    obtain ⟨r, hr, h⟩ := writable
    refine ⟨r, hr, ?_⟩
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1.1, h.2⟩
  have hmem : readByWidth
        (writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
          (s.regs.get src % 2 ^ (w.bytes * 8)) w)
        (effectiveAddr (s.regs.get dst) off) w =
      s.regs.get src % 2 ^ (w.bytes * 8) := by
    cases w
    · simp only [readByWidth, writeByWidth, Width.bytes]
      exact readU8_writeU8_same _ _ _ (Nat.mod_lt _ (by decide))
    · simp only [readByWidth, writeByWidth, Width.bytes]
      unfold readU16
      show (writeU16 s.mem _ _).read _ % 256 +
          (writeU16 s.mem _ _).read (_ + 1) % 256 * 0x100 = _
      rw [writeU16_read_at_0, writeU16_read_at_1]
      have hlt : s.regs.get src % 2 ^ (2 * 8) < 65536 := Nat.mod_lt _ (by decide)
      omega
    · simp only [readByWidth, writeByWidth, Width.bytes]
      exact readU32_writeU32_same _ _ _ (Nat.mod_lt _ (by decide))
    · simp only [readByWidth, writeByWidth, Width.bytes]
      exact readU64_writeU64_same _ _ _ (Nat.mod_lt _ (by decide))
  have hstx : step (.stx w dst off src) s =
      { s with mem := (writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
          (s.regs.get src % 2 ^ (w.bytes * 8)) w), pc := s.pc + 1 } := by
    simp only [step, writable, ↓reduceIte]
  rw [hstx]
  simp only [step, sameAddr, hrange, ↓reduceIte]
  show (s.regs.set dst' _).get dst' = _
  rw [RegFile.get_set_self _ _ _ notFp, hmem]
