import LeanGuard

open LeanGuard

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
    -- goal shape may differ; normalize arithmetic form
    rw [show b.toNat + 256 * decLE bs = decLE bs * 256 + b.toNat by omega, h1, h2, ih]
    simp

private theorem takeN_some {w : Nat} {bs k r : Bytes} (h : takeN w bs = some (k, r)) :
    bs = k ++ r ∧ k.length = w := by
  unfold takeN at h
  split at h
  · cases h
    exact ⟨(List.take_append_drop w bs).symm, List.length_take_of_le (by assumption)⟩
  · cases h

private theorem readLE_some {w : Nat} {bs r : Bytes} {n : Nat}
    (h : readLE w bs = some (n, r)) : bs = encLE w n ++ r ∧ n < 256 ^ w := by
  unfold readLE at h
  cases ht : takeN w bs with
  | none => simp [ht] at h
  | some kr =>
    obtain ⟨k, r'⟩ := kr
    simp [ht] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hbs, hk⟩ := takeN_some ht
    constructor
    · rw [hbs, ← hk, encLE_decLE]
    · rw [← hk]; exact decLE_lt k

private theorem done_some {α} {a : α} {r : Bytes} {y : α} (h : done a r = some y) :
    r = [] ∧ a = y := by
  unfold done at h
  split at h
  · cases h; exact ⟨by assumption, rfl⟩
  · cases h

private theorem bind_some {α β} {m : Option α} {f : α → Option β} {y : β}
    (h : m.bind f = some y) : ∃ x, m = some x ∧ f x = some y := by
  cases m with
  | none => cases h
  | some x => exact ⟨x, rfl, h⟩

private theorem bound64 {n : Nat} (h : n < 256 ^ 8) : n < 2 ^ 64 := by
  have : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  rwa [this] at h

open LeanGuard in
theorem LeanGuard.decodeOp_canonical (k : Kind) (d : Bytes) (op : Op)
    (h : decodeOp k d = some op) :
    op.kind = k ∧ op.WellFormed ∧ encodeOp op = d := by
  cases k with
  | memo =>
    simp only [decodeOp] at h
    cases h
    exact ⟨rfl, trivial, rfl⟩
  | ata =>
    simp only [decodeOp] at h
    unfold decodeAta at h
    split at h
    · cases h; exact ⟨rfl, trivial, rfl⟩
    · cases h
  | system =>
    simp only [decodeOp] at h
    unfold decodeSystem at h
    split at h
    · rename_i r
      obtain ⟨⟨a, r'⟩, hr, hd⟩ := bind_some h
      obtain ⟨hbs, ha⟩ := readLE_some hr
      obtain ⟨hr0, hop⟩ := done_some hd
      subst hop
      refine ⟨rfl, bound64 ha, ?_⟩
      simp [encodeOp, hbs, hr0]
    · cases h
  | computeBudget =>
    simp only [decodeOp] at h
    unfold decodeComputeBudget at h
    split at h
    · rename_i r
      obtain ⟨⟨u, r'⟩, hr, hd⟩ := bind_some h
      obtain ⟨hbs, hu⟩ := readLE_some hr
      obtain ⟨hr0, hop⟩ := done_some hd
      subst hop
      refine ⟨rfl, ?_, ?_⟩ <;> simp [Op.WellFormed, encodeOp, hbs, hr0]
      have : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
      rwa [this] at hu
    · rename_i r
      obtain ⟨⟨a, r'⟩, hr, hd⟩ := bind_some h
      obtain ⟨hbs, ha⟩ := readLE_some hr
      obtain ⟨hr0, hop⟩ := done_some hd
      subst hop
      refine ⟨rfl, bound64 ha, ?_⟩
      simp [encodeOp, hbs, hr0]
    · cases h
  | token =>
    simp only [decodeOp] at h
    unfold decodeToken at h
    split at h
    · -- tokTransfer
      rename_i r
      obtain ⟨⟨a, r'⟩, hr, hd⟩ := bind_some h
      obtain ⟨hbs, ha⟩ := readLE_some hr
      obtain ⟨hr0, hop⟩ := done_some hd
      subst hop
      exact ⟨rfl, bound64 ha, by simp [encodeOp, hbs, hr0]⟩
    · -- tokTransferChecked
      rename_i r
      obtain ⟨⟨a, r1⟩, hr1, h2⟩ := bind_some h
      obtain ⟨hbs1, ha⟩ := readLE_some hr1
      obtain ⟨⟨dec, r2⟩, hr2, hd⟩ := bind_some h2
      obtain ⟨hbs2, hdec⟩ := readLE_some hr2
      obtain ⟨hr0, hop⟩ := done_some hd
      subst hop
      refine ⟨rfl, ⟨bound64 ha, ?_⟩, ?_⟩
      · simpa using hdec
      · simp [encodeOp, hbs1, hbs2, hr0]
    · -- tokApprove
      rename_i r
      obtain ⟨⟨a, r'⟩, hr, hd⟩ := bind_some h
      obtain ⟨hbs, ha⟩ := readLE_some hr
      obtain ⟨hr0, hop⟩ := done_some hd
      subst hop
      exact ⟨rfl, bound64 ha, by simp [encodeOp, hbs, hr0]⟩
    · -- tokApproveChecked
      rename_i r
      obtain ⟨⟨a, r1⟩, hr1, h2⟩ := bind_some h
      obtain ⟨hbs1, ha⟩ := readLE_some hr1
      obtain ⟨⟨dec, r2⟩, hr2, hd⟩ := bind_some h2
      obtain ⟨hbs2, hdec⟩ := readLE_some hr2
      obtain ⟨hr0, hop⟩ := done_some hd
      subst hop
      refine ⟨rfl, ⟨bound64 ha, ?_⟩, ?_⟩
      · simpa using hdec
      · simp [encodeOp, hbs1, hbs2, hr0]
    · -- tokSetAuthority
      rename_i r
      obtain ⟨⟨t, r1⟩, hr1, h2⟩ := bind_some h
      obtain ⟨hbs1, ht⟩ := readLE_some hr1
      obtain ⟨⟨key, r2⟩, hk, hd⟩ := bind_some h2
      obtain ⟨hr0, hop⟩ := done_some hd
      subst hop
      -- decodeOptKey analysis
      have hkey : (key = none ∧ r1 = 0 :: r2) ∨
          (∃ kk, key = some kk ∧ kk.length = 32 ∧ r1 = 1 :: kk ++ r2) := by
        unfold decodeOptKey at hk
        split at hk
        · cases hk; exact Or.inl ⟨rfl, rfl⟩
        · rename_i r1'
          simp only [Option.map_eq_some_iff] at hk
          obtain ⟨⟨kk, r''⟩, htake, hkk⟩ := hk
          obtain ⟨hbs, hlen⟩ := takeN_some htake
          cases hkk
          exact Or.inr ⟨kk, rfl, hlen, by simp [hbs]⟩
        · cases hk
      refine ⟨rfl, ⟨by simpa using ht, ?_⟩, ?_⟩
      · intro kk hkk
        rcases hkey with ⟨h1, -⟩ | ⟨kk', h2, hlen, -⟩
        · rw [h1] at hkk; cases hkk
        · rw [h2] at hkk; cases hkk; exact hlen
      · rcases hkey with ⟨h1, h2⟩ | ⟨kk, h1, hlen, h2⟩ <;>
          simp [encodeOp, hbs1, h2, hr0, h1]
    · -- tokClose
      rename_i r
      obtain ⟨hr0, hop⟩ := done_some h
      subst hop
      exact ⟨rfl, trivial, by simp [encodeOp, hr0]⟩
    · -- tokBurn
      rename_i r
      obtain ⟨⟨a, r'⟩, hr, hd⟩ := bind_some h
      obtain ⟨hbs, ha⟩ := readLE_some hr
      obtain ⟨hr0, hop⟩ := done_some hd
      subst hop
      exact ⟨rfl, bound64 ha, by simp [encodeOp, hbs, hr0]⟩
    · -- tokBurnChecked
      rename_i r
      obtain ⟨⟨a, r1⟩, hr1, h2⟩ := bind_some h
      obtain ⟨hbs1, ha⟩ := readLE_some hr1
      obtain ⟨⟨dec, r2⟩, hr2, hd⟩ := bind_some h2
      obtain ⟨hbs2, hdec⟩ := readLE_some hr2
      obtain ⟨hr0, hop⟩ := done_some hd
      subst hop
      refine ⟨rfl, ⟨bound64 ha, ?_⟩, ?_⟩
      · simpa using hdec
      · simp [encodeOp, hbs1, hbs2, hr0]
    · cases h
  | escrow =>
    simp only [decodeOp, Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    unfold decodeEsc at he
    split at he
    · -- openEscrow
      rename_i r
      obtain ⟨⟨a, r'⟩, ht, hd⟩ := bind_some he
      obtain ⟨hbs, hlen⟩ := takeN_some ht
      obtain ⟨hr0, hop⟩ := done_some hd
      subst hop
      exact ⟨rfl, hlen, by simp [encodeOp, hbs, hr0]⟩
    · -- commit
      rename_i r
      obtain ⟨⟨a, r'⟩, ht, hd⟩ := bind_some he
      obtain ⟨hbs, hlen⟩ := takeN_some ht
      obtain ⟨hr0, hop⟩ := done_some hd
      subst hop
      exact ⟨rfl, hlen, by simp [encodeOp, hbs, hr0]⟩
    · -- release
      rename_i r
      obtain ⟨⟨ph, r1⟩, ht1, h2⟩ := bind_some he
      obtain ⟨hbs1, hlen1⟩ := takeN_some ht1
      obtain ⟨⟨pay, r2⟩, ht2, h3⟩ := bind_some h2
      obtain ⟨hbs2, hlen2⟩ := takeN_some ht2
      obtain ⟨⟨salt, r3⟩, ht3, h4⟩ := bind_some h3
      obtain ⟨hbs3, hlen3⟩ := takeN_some ht3
      obtain ⟨⟨n, r4⟩, hr4, h5⟩ := bind_some h4
      obtain ⟨hbs4, hn⟩ := readLE_some hr4
      obtain ⟨⟨proof, r5⟩, ht5, h6⟩ := bind_some h5
      obtain ⟨hbs5, hlen5⟩ := takeN_some ht5
      obtain ⟨⟨pv, r6⟩, ht6, hd⟩ := bind_some h6
      obtain ⟨hbs6, hlen6⟩ := takeN_some ht6
      obtain ⟨hr0, hop⟩ := done_some hd
      subst hop
      have hproof_len : proof.length = n := hlen5
      refine ⟨rfl, ⟨hlen1, hlen2, hlen3, ?_, hlen6⟩, ?_⟩
      · rw [hproof_len]
        have : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
        rwa [this] at hn
      · simp [encodeOp, hbs1, hbs2, hbs3, hbs4, hbs5, hbs6, hr0, ← hproof_len]
    · -- withdraw
      cases he
      exact ⟨rfl, trivial, rfl⟩
    · -- closeCommitment
      cases he
      exact ⟨rfl, trivial, rfl⟩
    · -- rotateAttestor
      rename_i r
      obtain ⟨⟨a, r'⟩, ht, hd⟩ := bind_some he
      obtain ⟨hbs, hlen⟩ := takeN_some ht
      obtain ⟨hr0, hop⟩ := done_some hd
      subst hop
      exact ⟨rfl, hlen, by simp [encodeOp, hbs, hr0]⟩
    · cases he
