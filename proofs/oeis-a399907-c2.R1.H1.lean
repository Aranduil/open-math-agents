import OMAReductions.R_oeis_a399907_c2_R1

-- Credit: Sudharsan Rajendiran (statement), @vavo (reduction, row lemmas
-- and the prefix setup used below). Related prefix idea: @ckpxgfnksd-max.
-- Uses: #3373674
-- We prove existence of an omission only. Large old sums are within a
-- bounded distance BELOW triangles. If every label occurs then all small
-- labels are used early, so skipped labels in a short range must cluster.
-- This first bounds the prefix maximum, then prevents it from jumping.
open OMA.S_oeis_a399907_c2 OMA.R_oeis_a399907_c2_R1 Finset

private def tri (j : ℕ) := ∑ b ∈ range (j+1), b

private lemma tri_step (j : ℕ) : tri (j+1) = tri j + (j+1) := sum_range_succ _ _

private lemma tri_mono : StrictMono tri := strictMono_nat_of_lt_succ fun j => by
  rw [tri_step]
  omega

private lemma tri_lower (k : ℕ) (A : Finset ℕ) (hc : A.card = k)
    (hp : ∀ b ∈ A, 0 < b) : tri k ≤ ∑ b ∈ A, b := by
  induction k generalizing A with
  | zero => simp [tri]
  | succ k ih =>
    have hn : A.Nonempty := card_pos.mp (by omega)
    let z := A.max' hn
    have hz : z ∈ A := max'_mem A hn
    have hs : A ⊆ Icc 1 z := fun b hb => mem_Icc.mpr ⟨hp b hb, le_max' A b hb⟩
    have h := card_le_card hs
    rw [Nat.card_Icc] at h
    have he : (A.erase z).card = k := by rw [card_erase_of_mem hz, hc]; omega
    have low := ih (A.erase z) he (fun b hb => hp b (mem_of_mem_erase hb))
    rw [tri_step, ← add_sum_erase A (fun b => b) hz]
    omega

-- If all holes lie at the very top of the bounding interval, replacing
-- the holes by the last L-k integers costs at most (L-k)*M in the sum.
private lemma smallExcess (A : Finset ℕ) (k L M : ℕ) (hc : A.card = k)
    (hA : ∀ b ∈ A, 0 < b ∧ b ≤ L) (hkl : k ≤ L) (hl : L ≤ k + M + 1)
    (hm : ∀ b : ℕ, 0 < b → b ≤ L → b ∉ A → L + 1 ≤ b + M) :
    (∑ b ∈ A, b) ≤ tri k + (M+1)^2 := by
  have hz : 0 ∉ A := fun h => (Nat.lt_irrefl 0) (hA 0 h).1
  have ha : insert 0 A ⊆ range (L+1) := by
    intro b hb
    apply mem_range.mpr
    rcases mem_insert.mp hb with rfl | hb
    · omega
    · exact Nat.lt_succ_of_le (hA b hb).2
  have hk : range (k+1) ⊆ range (L+1) := range_mono (by omega)
  have sa := sum_sdiff (f := fun b : ℕ => b) ha
  have sk := sum_sdiff (f := fun b : ℕ => b) hk
  rw [sum_insert hz, zero_add] at sa
  have hu : (∑ b ∈ range (L+1) \ range (k+1), b) ≤ (L-k)*L := by
    calc
      _ ≤ ∑ _b ∈ range (L+1) \ range (k+1), L := by
        apply sum_le_sum
        intro b hb
        exact Nat.le_of_lt_succ (mem_range.mp (mem_sdiff.mp hb).1)
      _ = _ := by
        rw [sum_const, smul_eq_mul, card_sdiff_of_subset hk, card_range, card_range,
          Nat.succ_sub_succ_eq_sub]
  have hd : (L-k)*L ≤ (∑ b ∈ range (L+1) \ insert 0 A, b) + (L-k)*M := by
    calc
      _ = ∑ _b ∈ range (L+1) \ insert 0 A, L := by
        rw [sum_const, smul_eq_mul, card_sdiff_of_subset ha, card_range,
          card_insert_of_notMem hz, hc, Nat.succ_sub_succ_eq_sub]
      _ ≤ ∑ b ∈ range (L+1) \ insert 0 A, (b + M) := by
        apply sum_le_sum
        intro b hb
        obtain ⟨hb, hn⟩ := mem_sdiff.mp hb
        have hbL := mem_range.mp hb
        rw [mem_insert, not_or] at hn
        have := hm b (Nat.pos_of_ne_zero hn.1) (by omega) hn.2
        omega
      _ = _ := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, card_sdiff_of_subset ha, card_range,
          card_insert_of_notMem hz, hc, Nat.succ_sub_succ_eq_sub]
  have ht : (L-k)*M ≤ (M+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  unfold tri
  omega

private lemma clustered (k M P x y : ℕ) (hp : tri k ≤ P)
    (hx : x ≤ k+M+2) (hy : 2*M+3 < y)
    (h1 : ∃ i, P+x ≤ tri i ∧ tri i ≤ P+x+M)
    (h2 : ∃ j, P+y ≤ tri j ∧ tri j ≤ P+y+M) : x ≤ y+M := by
  obtain ⟨i, hi, hi'⟩ := h1
  obtain ⟨j, hj, hj'⟩ := h2
  have hkj : k < j := tri_mono.lt_iff_lt.mp (by omega)
  by_cases hij : i ≤ j
  · have := tri_mono.monotone hij
    omega
  · have hstep := tri_step j
    have hle := tri_mono.monotone (show j+1 ≤ i by omega)
    omega

private lemma clusterImpossible (A : Finset ℕ) (k M : ℕ) (ha : A.card = k)
    (hcl : ∀ x ∈ Icc 1 (k+M+2), x ∉ A →
      ∀ y ∈ Icc 1 (k+M+2), y ∉ A → x ≤ y+M) : False := by
  classical
  let S := Icc 1 (k+M+2)
  have hs : S.card = k+M+2 := by
    dsimp [S]
    rw [Nat.card_Icc]
    omega
  have hw : ∃ b, b ∈ S ∧ b ∉ A := by
    by_contra! hn
    have hsub : S ⊆ A := fun x hx => hn x hx
    have := card_le_card hsub
    omega
  let b := Nat.find hw
  have hb : b ∈ S ∧ b ∉ A := Nat.find_spec hw
  have hsub : S ⊆ A ∪ Icc b (b+M) := by
    intro x hx
    by_cases hxa : x ∈ A
    · exact mem_union.mpr (.inl hxa)
    · exact mem_union.mpr (.inr (mem_Icc.mpr
        ⟨Nat.find_min' hw ⟨hx, hxa⟩, hcl x hx hxa b hb.1 hb.2⟩))
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have hi : (Icc b (b+M)).card = M+1 := by rw [Nat.card_Icc]; omega
  rw [hi] at hc
  omega

-- A persistent bound k+d on prefix labels improves to k+d-1 at some
-- later prefix, since a small unused label eventually occurs.
private lemma descend (a : ℕ → ℕ) (K M : ℕ)
    (all : ∀ b : ℕ, 0 < b → ∃ i, a i = b)
    (base : ∀ k ≥ K, (∀ i < k, a i ≤ k) → False)
    (advance : ∀ k ≥ K, ∀ L, k ≤ L → L ≤ k+M+1 →
      (∀ i < k, a i ≤ L) → a k ≤ L+1)
    (bound : ∀ k ≥ K, a k ≤ k+M+2) : False := by
  have bad : ∀ d ≤ M+1, ∀ k ≥ K, (∀ i < k, a i ≤ k+d) → False := by
    intro d
    induction d with
    | zero => intro _; exact base
    | succ d ih =>
      intro hd k hk cap
      have stay : ∀ j ≥ k, ∀ i < j, a i ≤ j+(d+1) := by
        intro j hj
        induction j, hj using Nat.le_induction with
        | base => exact cap
        | succ j hj hold =>
          intro i hi
          by_cases h : i = j
          · subst i
            have := advance j (by omega) (j+(d+1)) (by omega) (by omega) hold
            omega
          have := hold i (by omega)
          omega
      have sub : Icc 1 (k+1) ⊆ (range k).image a := by
        intro b hb
        obtain ⟨lo,up⟩ := mem_Icc.mp hb
        obtain ⟨j,he⟩ := all b lo
        by_cases h : j < k
        · exact mem_image.mpr ⟨j, mem_range.mpr h, he⟩
        exfalso
        apply ih (by omega) (j+1) (by omega)
        intro i hi
        by_cases e : i = j
        · subst i; omega
        have := stay j (by omega) i (by omega)
        omega
      have h := (card_le_card sub).trans card_image_le
      rw [Nat.card_Icc, card_range] at h
      omega
  let S := ∑ i ∈ range K, a i
  apply bad (M+1) le_rfl (K+S) (by omega)
  intro i hi
  by_cases h : i < K
  · have hle : a i ≤ S :=
      single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_range.mpr h)
    omega
  have := bound i (by omega)
  omega

private lemma omission {F : Set ℕ} {M N : ℕ}
    (old : ∀ j, tri (j+1) ∈ F)
    (band : ∀ s ∈ F, N ≤ s → ∃ j, s ≤ tri j ∧ tri j ≤ s + M) :
    (∃ x : ℕ, 0 < x ∧ ∀ k, rowWith F k ≠ x) ∧
    ∃ B U : ℕ, ∀ s ∈ F ∪ psums (rowWith F), U ≤ s →
      ∃ j, s ≤ tri j ∧ tri j ≤ s + B := by
  let a := rowWith F
  let P := fun k => ∑ i ∈ range k, a i
  let A := fun k => (range k).image a
  have G : ∀ k, IsLeast {m : ℕ | 0 < m ∧ (∀ i < k, a i ≠ m) ∧
      P k + m ∉ F} (a k) := row_least tri_step tri_mono band
  have ps : ∀ k, P (k+1) = P k + a k := fun _ => sum_range_succ _ _
  have inj : Function.Injective a := by
    intro i k e
    rcases lt_trichotomy i k with h | h | h
    · exact ((G k).1.2.1 i h e).elim
    · exact h
    · exact ((G i).1.2.1 k h e.symm).elim
  have sp : ∀ k, P k = ∑ b ∈ A k, b := fun _ =>
    (sum_image (f := fun b => b) inj.injOn).symm
  have card : ∀ k, (A k).card = k := by
    intro k
    unfold A
    rw [card_image_of_injective _ inj, card_range]
  have pos : ∀ k, ∀ b ∈ A k, 0 < b := by
    intro k b hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    exact (G i).1.1
  have pm : StrictMono P := strictMono_nat_of_lt_succ fun k => by
    rw [ps]
    exact Nat.lt_add_of_pos_right (G k).1.1
  have block : ∀ k b, 0 < b → b < a k → b ∉ A k → P k + b ∈ F := by
    intro k b hb h hn
    by_contra nf
    exact h.not_ge ((G k).2 (show b ∈ _ from
      ⟨hb,fun i hi he => hn (mem_image.mpr ⟨i,mem_range.mpr hi,he⟩),nf⟩))
  have miss : ∃ x : ℕ, 0 < x ∧ ∀ k, a k ≠ x := by
    by_contra! all
    obtain ⟨L,cover⟩ := late_cover (a := a) (2*M+3) 0 (by
      intro b hb h
      obtain ⟨i,hi⟩ := all b hb
      exact (h i hi).elim)
    let K := L+N+(M+1)^2+2*M+10
    have lower : ∀ k ≥ K, tri k < P k := by
      rintro (_|k) h
      · unfold K at h; omega
      have low := tri_lower (k+1) (A (k+1)) (card _) (pos _)
      rw [← sp] at low
      apply lt_of_le_of_ne low
      intro e
      apply (G k).1.2.2
      rw [← ps, ← e]
      exact old k
    have hit : ∀ k ≥ K, ∀ x, 0 < x → x < a k → x ∉ A k →
        ∃ j, P k+x ≤ tri j ∧ tri j ≤ P k+x+M := by
      intro k hk x hx h hn
      exact band _ (block k x hx h hn) (by
        have pk : k ≤ P k := pm.id_le k
        unfold K at hk
        omega)
    have near : ∀ k ≥ K, ∀ x, 0 < x → x ≤ k+M+2 → x < a k → x ∉ A k →
        ∀ y, 0 < y → y < a k → y ∉ A k → x ≤ y+M := by
      intro k hk x hx xu xa xn y hy ya yn
      refine clustered k M (P k) x y (lower k hk).le xu ?_
        (hit k hk x hx xa xn) (hit k hk y hy ya yn)
      by_contra! h
      rcases cover k (by unfold K at hk; omega) y h with h0|h0|⟨i,hi,he⟩
      · omega
      · omega
      exact yn (mem_image.mpr ⟨i,mem_range.mpr hi,he⟩)
    apply descend a K M all
    · intro k hk h
      have sub : A k ⊆ range (k+1) := by
        intro b hb
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
        exact mem_range.mpr (Nat.lt_succ_of_le (h i (mem_range.mp hi)))
      apply (lower k hk).not_ge
      rw [sp]
      exact sum_le_sum_of_subset sub
    · intro k hk R kr hr cap
      by_contra! jump
      have sub : ∀ b ∈ A k, 0 < b ∧ b ≤ R := by
        intro b hb
        refine ⟨pos k b hb,?_⟩
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
        exact cap i (mem_range.mp hi)
      have hn : R+1 ∉ A k := fun h => (Nat.not_succ_le_self R) (sub _ h).2
      have small := smallExcess (A k) k R M (card _) sub kr hr (by
        intro b hb hu nb
        exact near k hk (R+1) (by omega) (by omega) jump hn b hb (by omega) nb)
      rw [← sp] at small
      obtain ⟨j,jl,ju⟩ := hit k hk (R+1) (by omega) jump hn
      have low := lower k hk
      have t := tri_step k
      have jbig : k+1 < j := tri_mono.lt_iff_lt.mp (by omega)
      have high := tri_mono.monotone (show k+1+1 ≤ j from jbig)
      have u := tri_step (k+1)
      unfold K at hk
      omega
    · intro k hk
      by_contra! h
      apply clusterImpossible (A k) k M (card _)
      intro x hx xn y hy yn
      obtain ⟨xl,xu⟩ := mem_Icc.mp hx
      obtain ⟨yl,yu⟩ := mem_Icc.mp hy
      exact near k hk x xl xu (by omega) xn y yl (by omega) yn
  refine ⟨miss,?_⟩
  obtain ⟨x,hx,mx⟩ := miss
  obtain ⟨L,large⟩ := eventually_above inj x
  refine ⟨x+M,P (L+N),?_⟩
  intro s hs hu
  have high : L+N ≤ P (L+N) := pm.id_le (L+N)
  rcases hs with h|⟨i,rfl⟩
  · obtain ⟨j,hj,hj'⟩ := band s h (by omega)
    exact ⟨j,hj,by omega⟩
  change P (L+N) ≤ P (i+1) at hu
  have hi := pm.le_iff_le.mp hu
  have hn : x ∉ A (i+1) := by
    intro h
    obtain ⟨k,_,he⟩ := mem_image.mp h
    exact mx k he
  obtain ⟨j,hj,hj'⟩ := band _ (block (i+1) x hx (large _ (by omega)) hn) (by omega)
  change ∃ j, P (i+1) ≤ tri j ∧ tri j ≤ P (i+1) + (x+M)
  exact ⟨j,by omega,by omega⟩

theorem OMA.solution : OMA.R_oeis_a399907_c2_R1.H1 := by
  have init : ∀ j, tri (j+1) = ∑ i ∈ range (j+1), rowWith (forb 0) i := by
    intro j
    simp_rw [first]
    unfold tri
    rw [sum_range_succ' (fun b => b) (j+1)]
    simp
  have ind : ∀ n : ℕ, (∀ j, tri (j+1) ∈ forb (n+1)) ∧
      ∃ M N : ℕ, ∀ s ∈ forb (n+1), N ≤ s → ∃ j, s ≤ tri j ∧ tri j ≤ s + M := by
    intro n
    induction n with
    | zero =>
      constructor
      · intro j
        rw [forb]
        exact Or.inr ⟨j,init j⟩
      refine ⟨0,0,?_⟩
      intro s hs _
      rw [forb] at hs
      rcases hs with h|⟨i,rfl⟩
      · simp [forb] at h
      exact ⟨i+1,(init i).ge,(init i).le⟩
    | succ n ih =>
      obtain ⟨old,M,N,band⟩ := ih
      rw [forb]
      exact ⟨fun j => Or.inl (old j), (omission old band).2⟩
  rintro (_|(_|n)) hn
  · omega
  · omega
  obtain ⟨old,M,N,band⟩ := ind n
  exact (omission old band).1
