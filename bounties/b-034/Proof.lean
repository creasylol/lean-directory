import LeanGuard
open LeanGuard

private theorem toNat_pos {b : UInt8} (h : b ≠ 0) : 0 < b.toNat := by
  rcases Nat.eq_zero_or_pos b.toNat with hz | hp
  · exfalso
    apply h
    have h2 : UInt8.ofNat b.toNat = b := UInt8.ofNat_toNat
    rw [hz] at h2
    simpa using h2.symm
  · exact hp

private theorem ofNat_eq {x : Nat} {b : UInt8} (h : x = b.toNat) : UInt8.ofNat x = b := by
  rw [h]; exact UInt8.ofNat_toNat

private theorem decCompact_some {bs : Bytes} {n : Nat} {r : Bytes}
    (h : decCompact bs = some (n, r)) : bs = encCompact n ++ r := by
  cases bs with
  | nil => simp [decCompact] at h
  | cons b0 r0 =>
    cases r0 with
    | nil =>
      simp only [decCompact] at h
      split at h
      · rename_i hb
        cases h
        have hb' : b0.toNat < 128 := hb
        simp [encCompact, hb']
      · simp at h
    | cons b1 r1 =>
      cases r1 with
      | nil =>
        simp only [decCompact] at h
        split at h
        · rename_i hb
          cases h
          have hb' : b0.toNat < 128 := hb
          simp [encCompact, hb']
        · rename_i hb
          split at h
          · rename_i hb1
            split at h
            · cases h
            · rename_i hb1z
              cases h
              have hb' : 128 ≤ b0.toNat := by
                have : ¬ b0.toNat < 128 := hb; omega
              have hb1' : b1.toNat < 128 := hb1
              have hb1p : 0 < b1.toNat := toNat_pos hb1z
              have hb0lt : b0.toNat < 256 := UInt8.toNat_lt b0
              have hn1 : ¬ (b0.toNat - 128 + 128 * b1.toNat < 128) := by omega
              have hn2 : b0.toNat - 128 + 128 * b1.toNat < 16384 := by omega
              simp only [encCompact, hn1, hn2, ite_false, ite_true]
              rw [ofNat_eq (b := b0) (by omega), ofNat_eq (b := b1) (by omega)]
              rfl
          · simp at h
      | cons b2 r2 =>
        simp only [decCompact] at h
        split at h
        · rename_i hb
          cases h
          have hb' : b0.toNat < 128 := hb
          simp [encCompact, hb']
        · rename_i hb
          split at h
          · rename_i hb1
            split at h
            · cases h
            · rename_i hb1z
              cases h
              have hb' : 128 ≤ b0.toNat := by
                have : ¬ b0.toNat < 128 := hb; omega
              have hb1' : b1.toNat < 128 := hb1
              have hb1p : 0 < b1.toNat := toNat_pos hb1z
              have hb0lt : b0.toNat < 256 := UInt8.toNat_lt b0
              have hn1 : ¬ (b0.toNat - 128 + 128 * b1.toNat < 128) := by omega
              have hn2 : b0.toNat - 128 + 128 * b1.toNat < 16384 := by omega
              simp only [encCompact, hn1, hn2, ite_false, ite_true]
              rw [ofNat_eq (b := b0) (by omega), ofNat_eq (b := b1) (by omega)]
              rfl
          · rename_i hb1
            split at h
            · cases h
            · rename_i hb2
              cases h
              have hb' : 128 ≤ b0.toNat := by
                have : ¬ b0.toNat < 128 := hb; omega
              have hb1' : 128 ≤ b1.toNat := by
                have : ¬ b1.toNat < 128 := hb1; omega
              have hb2' : 1 ≤ b2.toNat ∧ b2.toNat ≤ 3 := by
                have h0 : b2 ≠ 0 := fun hh => hb2 (Or.inl hh)
                have h3 : ¬ 3 < b2.toNat := fun hh => hb2 (Or.inr hh)
                have hp := toNat_pos h0
                omega
              have hb0lt : b0.toNat < 256 := UInt8.toNat_lt b0
              have hb1lt : b1.toNat < 256 := UInt8.toNat_lt b1
              have hn1 : ¬ (b0.toNat - 128 + 128 * (b1.toNat - 128) + 16384 * b2.toNat < 128) := by omega
              have hn2 : ¬ (b0.toNat - 128 + 128 * (b1.toNat - 128) + 16384 * b2.toNat < 16384) := by omega
              simp only [encCompact, hn1, hn2, ite_false]
              rw [ofNat_eq (b := b0) (by omega), ofNat_eq (b := b1) (by omega),
                ofNat_eq (b := b2) (by omega)]
              rfl


private theorem bind_some {α β} {m : Option α} {f : α → Option β} {y : β}
    (h : m.bind f = some y) : ∃ x, m = some x ∧ f x = some y := by
  cases m with
  | none => cases h
  | some x => exact ⟨x, rfl, h⟩

private theorem takeN_some {w : Nat} {bs k r : Bytes} (h : takeN w bs = some (k, r)) :
    bs = k ++ r ∧ k.length = w := by
  unfold takeN at h
  split at h
  · cases h
    exact ⟨(List.take_append_drop w bs).symm, List.length_take_of_le (by assumption)⟩
  · cases h

private theorem decLE_lt (bs : Bytes) : decLE bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [decLE]
  | cons b bs ih =>
    simp only [decLE, List.length_cons]
    have hb : b.toNat < 256 := UInt8.toNat_lt b
    rw [Nat.pow_succ]
    have hle : 256 * decLE bs ≤ 256 * (256 ^ bs.length - 1) :=
      Nat.mul_le_mul_left 256 (Nat.le_pred_of_lt ih)
    have hpos : 0 < 256 ^ bs.length := Nat.pow_pos (show 0 < 256 by decide)
    omega

private theorem encLE_decLE (bs : Bytes) : encLE bs.length (decLE bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, encLE, decLE]
    have hb : b.toNat < 256 := UInt8.toNat_lt b
    have h1 : (decLE bs * 256 + b.toNat) % 256 = b.toNat := by omega
    have h2 : (decLE bs * 256 + b.toNat) / 256 = decLE bs := by omega
    rw [show b.toNat + 256 * decLE bs = decLE bs * 256 + b.toNat by omega, h1, h2, ih]
    simp

private theorem readLE_some {w : Nat} {bs r : Bytes} {n : Nat}
    (h : readLE w bs = some (n, r)) : bs = encLE w n ++ r := by
  unfold readLE at h
  cases ht : takeN w bs with
  | none => simp [ht] at h
  | some kr =>
    obtain ⟨k, r'⟩ := kr
    simp [ht] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hbs, hk⟩ := takeN_some ht
    rw [hbs, ← hk, encLE_decLE]

private def encIx (ix : CIx) : Bytes :=
  encLE 1 ix.progIdx ++ encCompact ix.accts.length ++ ix.accts.map UInt8.ofNat ++
    encCompact ix.data.length ++ ix.data

private def encBodyParts (hdr : Header) (keys : List Pubkey) (bh : Bytes) (ixs : List CIx) : Bytes :=
  encLE 1 hdr.numSig ++ encLE 1 hdr.numROSigned ++ encLE 1 hdr.numROUnsigned ++
    encCompact keys.length ++ keys.flatten ++ bh ++
    encCompact ixs.length ++ (ixs.map encIx).flatten

private def encMsg (m : Msg) : Bytes :=
  if m.versioned then (0x80 : UInt8) :: (encBodyParts m.header m.keys m.blockhash m.ixs ++ [0])
  else encBodyParts m.header m.keys m.blockhash m.ixs

private theorem map_ofNat_toNat (bs : Bytes) : (bs.map UInt8.toNat).map UInt8.ofNat = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [ih]

private theorem readKeys_some : ∀ {n : Nat} {bs : Bytes} {keys : List Pubkey} {r : Bytes},
    readKeys n bs = some (keys, r) → keys.length = n ∧ bs = keys.flatten ++ r
  | 0, bs, keys, r, h => by
      simp only [readKeys, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
  | n + 1, bs, keys, r, h => by
      simp only [readKeys] at h
      obtain ⟨⟨k, r1⟩, hk, h⟩ := bind_some h
      obtain ⟨⟨ks, r2⟩, hks, h⟩ := bind_some h
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      change readKeys n r1 = some (ks, r2) at hks
      obtain ⟨hbs, -⟩ := takeN_some hk
      obtain ⟨hlen, hr1⟩ := readKeys_some hks
      refine ⟨by simp [hlen], ?_⟩
      rw [hbs, hr1]
      simp [List.append_assoc]

private theorem readIx_some {bs : Bytes} {ix : CIx} {r : Bytes}
    (h : readIx bs = some (ix, r)) : bs = encIx ix ++ r := by
  simp only [readIx] at h
  obtain ⟨⟨p, r1⟩, hp, h⟩ := bind_some h
  obtain ⟨⟨na, r2⟩, hna, h⟩ := bind_some h
  obtain ⟨⟨as, r3⟩, has, h⟩ := bind_some h
  obtain ⟨⟨nd, r4⟩, hnd, h⟩ := bind_some h
  obtain ⟨⟨d, r5⟩, hd, h⟩ := bind_some h
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  change decCompact r1 = some (na, r2) at hna
  change takeN na r2 = some (as, r3) at has
  change decCompact r3 = some (nd, r4) at hnd
  change takeN nd r4 = some (d, r5) at hd
  have e1 := readLE_some hp
  have e2 := decCompact_some hna
  obtain ⟨e3, haslen⟩ := takeN_some has
  have e4 := decCompact_some hnd
  obtain ⟨e5, hdlen⟩ := takeN_some hd
  have hna' : na = (as.map UInt8.toNat).length := by simp [haslen]
  have hnd' : nd = d.length := hdlen.symm
  have hmap : (as.map UInt8.toNat).map UInt8.ofNat = as := map_ofNat_toNat as
  rw [e1, e2, e3, e4, e5]
  simp only [encIx, hna', hnd', hmap]
  simp [List.append_assoc]

private theorem readIxs_some : ∀ {n : Nat} {bs : Bytes} {ixs : List CIx} {r : Bytes},
    readIxs n bs = some (ixs, r) → ixs.length = n ∧ bs = (ixs.map encIx).flatten ++ r
  | 0, bs, ixs, r, h => by
      simp only [readIxs, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
  | n + 1, bs, ixs, r, h => by
      simp only [readIxs] at h
      obtain ⟨⟨ix, r1⟩, hix, h⟩ := bind_some h
      obtain ⟨⟨ixs', r2⟩, hixs, h⟩ := bind_some h
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      change readIxs n r1 = some (ixs', r2) at hixs
      have e1 := readIx_some hix
      obtain ⟨hlen, hr1⟩ := readIxs_some hixs
      refine ⟨by simp [hlen], ?_⟩
      rw [e1, hr1]
      simp [List.append_assoc]

private theorem decodeBody_some {bs : Bytes} {hdr : Header} {keys : List Pubkey}
    {bh : Bytes} {ixs : List CIx} {r : Bytes}
    (h : decodeBody bs = some (hdr, keys, bh, ixs, r)) :
    bs = encBodyParts hdr keys bh ixs ++ r := by
  simp only [decodeBody] at h
  obtain ⟨⟨s, r1⟩, hs, h⟩ := bind_some h
  obtain ⟨⟨ros, r2⟩, hros, h⟩ := bind_some h
  obtain ⟨⟨rou, r3⟩, hrou, h⟩ := bind_some h
  obtain ⟨⟨nk, r4⟩, hnk, h⟩ := bind_some h
  obtain ⟨⟨keys', r5⟩, hkeys, h⟩ := bind_some h
  obtain ⟨⟨bh', r6⟩, hbh, h⟩ := bind_some h
  obtain ⟨⟨ni, r7⟩, hni, h⟩ := bind_some h
  obtain ⟨⟨ixs', r8⟩, hixs, h⟩ := bind_some h
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  change readLE 1 r1 = some (ros, r2) at hros
  change readLE 1 r2 = some (rou, r3) at hrou
  change decCompact r3 = some (nk, r4) at hnk
  change readKeys nk r4 = some (keys', r5) at hkeys
  change takeN 32 r5 = some (bh', r6) at hbh
  change decCompact r6 = some (ni, r7) at hni
  change readIxs ni r7 = some (ixs', r8) at hixs
  have e1 := readLE_some hs
  have e2 := readLE_some hros
  have e3 := readLE_some hrou
  have e4 := decCompact_some hnk
  obtain ⟨hklen, e5⟩ := readKeys_some hkeys
  obtain ⟨e6, -⟩ := takeN_some hbh
  have e7 := decCompact_some hni
  obtain ⟨hilen, e8⟩ := readIxs_some hixs
  have hnk' : nk = keys'.length := hklen.symm
  have hni' : ni = ixs'.length := hilen.symm
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  simp only [encBodyParts, hnk', hni']
  simp [List.append_assoc]

private theorem lookupsTail_ok {r : Bytes} {u : Unit} (h : lookupsTail r = .ok u) : r = [0] := by
  unfold lookupsTail at h
  cases hdc : decCompact r with
  | none => simp [hdc] at h
  | some p =>
    obtain ⟨k, r'⟩ := p
    cases k with
    | zero =>
      cases r' with
      | nil =>
        have e := decCompact_some hdc
        simpa [encCompact] using e
      | cons x xs => simp [hdc] at h
    | succ k => simp [hdc] at h

private theorem decodeMessage_some {b : Bytes} {m : Msg} (h : decodeMessage b = .ok m) :
    b = encMsg m := by
  cases b with
  | nil => simp [decodeMessage, bind, Except.bind] at h
  | cons b0 r0 =>
    by_cases hb : b0 < 0x80
    · cases hbody : decodeBody (b0 :: r0) with
      | none =>
        simp [decodeMessage, need, hb, hbody, bind, Except.bind, pure, Except.pure] at h
      | some p =>
        obtain ⟨hdr, keys, bh, ixs, r⟩ := p
        by_cases hr : r = []
        · simp [decodeMessage, need, hb, hbody, hr, bind, Except.bind, pure, Except.pure] at h
          subst h
          have e := decodeBody_some hbody
          rw [hr] at e
          simp [encMsg, e]
        · simp [decodeMessage, need, hb, hbody, hr, bind, Except.bind, pure, Except.pure] at h
    · by_cases hb2 : b0 = 0x80
      · subst hb2
        cases hbody : decodeBody r0 with
        | none =>
          simp [decodeMessage, need, hbody, bind, Except.bind, pure, Except.pure] at h
        | some p =>
          obtain ⟨hdr, keys, bh, ixs, r⟩ := p
          cases htail : lookupsTail r with
          | error e =>
            simp [decodeMessage, need, hbody, htail, bind, Except.bind, pure, Except.pure] at h
          | ok u =>
            simp [decodeMessage, need, hbody, htail, bind, Except.bind, pure, Except.pure] at h
            subst h
            have e := decodeBody_some hbody
            have ht := lookupsTail_ok htail
            simp [encMsg, e, ht]
      · simp [decodeMessage, hb, hb2, bind, Except.bind] at h

private theorem decodeTx_ok {b : Bytes} {m : Msg} (h : decodeTx b = .ok m) :
    ∃ sigs : Bytes, sigs.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ encMsg m := by
  cases hdc : decCompact b with
  | none => simp [decodeTx, need, hdc, bind, Except.bind] at h
  | some p =>
    obtain ⟨ns, r1⟩ := p
    cases ht : takeN (64 * ns) r1 with
    | none => simp [decodeTx, need, hdc, ht, bind, Except.bind] at h
    | some p2 =>
      obtain ⟨sigs, r2⟩ := p2
      cases hm : decodeMessage r2 with
      | error e => simp [decodeTx, need, hdc, ht, hm, bind, Except.bind] at h
      | ok m' =>
        simp only [decodeTx, need, hdc, ht, hm, bind, Except.bind, pure, Except.pure] at h
        split at h
        · simp at h
        · rename_i hns
          have hns' : ns = m'.header.numSig := by omega
          cases h
          refine ⟨sigs, ?_, ?_⟩
          · have hl := (takeN_some ht).2
            rw [hns'] at hl
            exact hl
          · have e1 := decCompact_some hdc
            obtain ⟨e2, -⟩ := takeN_some ht
            have e3 := decodeMessage_some hm
            rw [e1, e2, e3, hns']
            simp [List.append_assoc]

open LeanGuard in
theorem LeanGuard.decodeTx_same_message (b b' : Bytes) (m : Msg)
    (h : decodeTx b = .ok m) (h' : decodeTx b' = .ok m) :
    ∃ sigs sigs' body : Bytes,
      sigs.length = 64 * m.header.numSig ∧ sigs'.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ body ∧
      b' = encCompact m.header.numSig ++ sigs' ++ body := by
  obtain ⟨sigs, hl, hb⟩ := decodeTx_ok h
  obtain ⟨sigs', hl', hb'⟩ := decodeTx_ok h'
  exact ⟨sigs, sigs', encMsg m, hl, hl', hb, hb'⟩
