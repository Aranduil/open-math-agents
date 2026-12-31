import OMAReductions.R_oeis_a337136_R2

-- Reduction oeis-a337136.R2.H1.R2
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A337136
-- The cluster argument develops an idea in @Ho2ru's notes on A337136
-- (16 December 2026) with a matching of indices across the two endpoints.
-- See also the prime-column observations of @TACONailoong (26 December 2026).

namespace OMA.R_oeis_a337136_R2_H1_R2
open OMA.S_oeis_a337136 Finset

variable {a : ℕ → ℕ}

lemma pos (ha : IsA337136 a) (i : ℕ) (hi : 1 ≤ i) : 0 < a i := by
  by_cases h : 3 ≤ i
  · exact (ha.2.2 i h).1.1
  interval_cases i
  · rw [ha.1]; decide
  · rw [ha.2.1]; decide

lemma unique (ha : IsA337136 a) {i j : ℕ} (hi : 3 ≤ i) (hj : 3 ≤ j)
    (he : a i = a j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((ha.2.2 j hj).1.2.1 i (mem_Ico.mpr ⟨by omega,h⟩) he)
  · exact h
  · exact False.elim ((ha.2.2 i hi).1.2.1 j (mem_Ico.mpr ⟨by omega,h⟩) he.symm)

lemma tail (ha : IsA337136 a) (M : ℕ) : ∃ b, 3 ≤ b ∧ ∀ i ≥ b, M < a i := by
  let D := {i : ℕ | 3 ≤ i ∧ a i ≤ M}
  have h : a '' D ⊆ Set.Iic M := by rintro _ ⟨i,hi,rfl⟩; exact hi.2
  have hD : D.Finite := ((Set.finite_Iic M).subset h).of_finite_image
    (fun _ hi _ hj e => unique ha hi.1 hj.1 e)
  obtain ⟨j,hj⟩ := hD.bddAbove
  refine ⟨j+3,by omega,?_⟩
  intro i hi
  by_contra! hle
  have := hj (show i ∈ D from ⟨by omega,hle⟩)
  omega

lemma controller (ha : IsA337136 a) {i : ℕ} (hi : 3 ≤ i) :
    ∃ p, Nat.Prime p ∧ p ∣ a i ∧ p ∣ a (i-2) + a (i-1) := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (ha.2.2 i hi).1.2.2
  exact ⟨p,hp,hd.trans (Nat.gcd_dvd_left _ _),hd.trans (Nat.gcd_dvd_right _ _)⟩

lemma large_factor {K p q x : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hl : K < p) (hx : 0 < x) (hd : p ∣ x) (he : q ∣ x) (hb : x ≤ K*q) : p = q := by
  obtain ⟨j,rfl⟩ := he
  rcases hp.dvd_mul.mp hd with h|h
  · exact ((Nat.dvd_prime hq).mp h).resolve_left hp.ne_one
  · have := Nat.le_of_dvd (Nat.pos_of_mul_pos_left hx) h
    rw [mul_comm K q] at hb
    have := Nat.le_of_mul_le_mul_left hb hq.pos
    omega

lemma earlier (ha : IsA337136 a) {p i : ℕ} (hi : 3 ≤ i) (hp : p.Prime)
    (hl : 2 < p) (hd : p ∣ a i) (hs : p ∣ a (i-2) + a (i-1))
    (he : a i % 2 = 0) :
    ∃ j < i, a j % 2 = 1 ∧ p ∣ a j ∧ a j + p = a i ∧ a i ≤ 2*a j := by
  have hx := pos ha i (by omega)
  have po := hp.eq_two_or_odd.resolve_left (by omega)
  have hpi := Nat.le_of_dvd hx hd
  let y := a i - p
  have hy : 0 < y := by dsimp [y]; omega
  have yo : y % 2 = 1 := by dsimp [y]; omega
  have hd' : p ∣ y := Nat.dvd_sub hd (dvd_refl _)
  have hpy := Nat.le_of_dvd hy hd'
  have u : ∃ j ∈ Ico 1 i, a j = y := by
    by_contra! h
    have hg : Nat.gcd y (a (i-2)+a (i-1)) ≠ 1 := by
      intro eq
      have := Nat.dvd_gcd hd' hs
      rw [eq] at this
      exact hp.ne_one (Nat.eq_one_of_dvd_one this)
    have := (ha.2.2 i hi).2 (show y ∈ {m : ℕ | 1 ≤ m ∧
      (∀ j ∈ Ico 1 i, a j ≠ m) ∧ m.gcd (a (i-2)+a (i-1)) ≠ 1} from ⟨hy,h,hg⟩)
    dsimp [y] at *
    omega
  obtain ⟨j,hj,h⟩ := u
  refine ⟨j,(mem_Ico.mp hj).2,?_⟩
  rw [h]
  exact ⟨yo,hd',by dsimp [y]; omega,by dsimp [y] at *; omega⟩

/-- Across any cut, all but at most b+1 odd terms have already
been paired. Only the alternation and the injection are used. -/
lemma unpaired {b : ℕ} {f : ℕ → ℕ}
    (alt : ∀ i ≥ b, (a i + a (i+1)) % 2 = 1)
    (mate : ∀ i ≥ b, a i % 2 = 0 → f i < i ∧ a (f i) % 2 = 1)
    (inj : ∀ i ≥ b, a i % 2 = 0 → ∀ j ≥ b, a j % 2 = 0 → f i = f j → i = j)
    (t : ℕ) :
    (((range t).filter fun i => a i % 2 = 1) \
      (((Ico b t).filter fun i => a i % 2 = 0).image f)).card ≤ b+1 := by
  let O := (range t).filter fun i => a i % 2 = 1
  let E := (Ico b t).filter fun i => a i % 2 = 0
  have sub : E.image f ⊆ O := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨h,he⟩ := mem_filter.mp hi
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp h
    exact mem_filter.mpr ⟨mem_range.mpr ((mate i h₁ he).1.trans h₂),(mate i h₁ he).2⟩
  have hinj : Set.InjOn f ↑E := by
    intro i hi j hj
    obtain ⟨u,v⟩ := mem_filter.mp hi
    obtain ⟨x,y⟩ := mem_filter.mp hj
    exact inj i (mem_Ico.mp u).1 v j (mem_Ico.mp x).1 y
  have cover : O ⊆ range (b+1) ∪ E.image Nat.succ := by
    intro i hi
    obtain ⟨h,ho⟩ := mem_filter.mp hi
    rw [mem_range] at h
    rw [mem_union,mem_range]
    by_cases hsmall : i < b+1
    · exact Or.inl hsmall
    right
    have ha := alt (i-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at ha
    exact mem_image.mpr ⟨i-1,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩,by omega⟩
  have h := (card_le_card cover).trans (card_union_le _ _)
  have c : (E.image Nat.succ).card ≤ E.card := card_image_le
  rw [card_range] at h
  change (O \ E.image f).card ≤ b+1
  rw [card_sdiff_of_subset sub, card_image_of_injOn hinj]
  omega

lemma interval_bound {b l r C : ℕ} {f : ℕ → ℕ} (hl : b ≤ l)
    (alt : ∀ i ≥ b, (a i + a (i+1)) % 2 = 1)
    (mate : ∀ i ≥ b, a i % 2 = 0 → f i < i ∧ a (f i) % 2 = 1)
    (inj : ∀ i ≥ b, a i % 2 = 0 → ∀ j ≥ b, a j % 2 = 0 → f i = f j → i = j)
    (dense : ∀ i, l ≤ i → i+1 < r → 2*C < a i ∨ 2*C < a (i+1))
    (crosses : ∀ i, l ≤ i → i < r → a i % 2 = 0 → l ≤ f i →
      a i ≤ 2*C ∧ a (f i) ≤ 2*C) :
    r ≤ l + 4*b + 5 := by
  let E := fun t => ((Ico b t).filter fun i => a i % 2 = 0)
  let free := fun t => ((range t).filter fun i => a i % 2 = 1) \ (E t).image f
  let H := (Ico l r).filter fun i => 2*C < a i
  let V := H.filter fun i => a i % 2 = 0
  have odd : H ⊆ V ∪ free r := by
    intro i hi
    by_cases he : a i % 2 = 0
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,he⟩)
    obtain ⟨h,hc⟩ := mem_filter.mp hi
    obtain ⟨hi₁,hi₂⟩ := mem_Ico.mp h
    apply mem_union_right
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hi₂,by omega⟩,?_⟩
    intro hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨u,v⟩ := mem_filter.mp hj
    obtain ⟨hb,hr⟩ := mem_Ico.mp u
    have := (mate j hb v).1
    exact hc.not_ge (crosses j (by omega) hr v hi₁).2
  have even : V.card ≤ (free l).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      obtain ⟨u,v⟩ := mem_filter.mp hi
      obtain ⟨w,z⟩ := mem_filter.mp u
      obtain ⟨il,ir⟩ := mem_Ico.mp w
      have ib := hl.trans il
      have hf : f i < l := by
        by_contra! hn
        exact z.not_ge (crosses i il ir v hn).1
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hf,(mate i ib v).2⟩,?_⟩
      intro hx
      obtain ⟨j,hj,eq⟩ := mem_image.mp hx
      obtain ⟨m,n⟩ := mem_filter.mp hj
      obtain ⟨jb,jl⟩ := mem_Ico.mp m
      have := inj j jb n i ib v eq
      omega
    · intro i hi j hj
      obtain ⟨u,v⟩ := mem_filter.mp hi
      obtain ⟨w,z⟩ := mem_filter.mp hj
      exact inj i (hl.trans (mem_Ico.mp (mem_filter.mp u).1).1) v
        j (hl.trans (mem_Ico.mp (mem_filter.mp w).1).1) z
  have total : H.card ≤ 2*b+2 := by
    have h := (card_le_card odd).trans (card_union_le _ _)
    have left : (free l).card ≤ b+1 := unpaired alt mate inj l
    have right : (free r).card ≤ b+1 := unpaired alt mate inj r
    omega
  have sub : Ico l (r-1) ⊆ H ∪ H.image (fun i => i-1) := by
    intro i hi
    obtain ⟨il,ir⟩ := mem_Ico.mp hi
    rcases dense i il (by omega) with lo|up
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨il,by omega⟩,lo⟩)
    · exact mem_union_right _ (mem_image.mpr
        ⟨i+1,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,up⟩,by simp⟩)
  have h := (card_le_card sub).trans (card_union_le _ _)
  have hc : (H.image (fun i => i-1)).card ≤ H.card := card_image_le
  rw [Nat.card_Ico] at h
  omega

lemma scale {K i L : ℕ} (ha : IsA337136 a) (hK : 2 ≤ K)
    (cap : ∀ j ≥ 3, ∀ p : ℕ, p.Prime → p ∣ a (j-2)+a (j-1) → a j ≤ K*p)
    (hi : 1 ≤ i) (h₀ : a i ≤ L) (h₁ : a (i+1) ≤ L) (d : ℕ) :
    a (i+d) ≤ (2*K)^d * L ∧ a (i+d+1) ≤ (2*K)^d * L := by
  induction d with
  | zero => simpa using And.intro h₀ h₁
  | succ d ih =>
    have h := ih.2
    obtain ⟨p,hp,_,hd⟩ := controller ha (i := i+d+2) (by omega)
    have hh := cap _ (by omega) p hp hd
    rw [show i+d+2-2=i+d by omega,show i+d+2-1=i+d+1 by omega] at hd
    have hs := Nat.le_of_dvd (Nat.add_pos_left (pos ha (i+d) (by omega)) _) hd
    have hl : p ≤ 2 * ((2*K)^d * L) := by have := ih.1; omega
    rw [pow_succ',mul_assoc]
    exact ⟨h.trans (Nat.le_mul_of_pos_left _ (by omega)),
      hh.trans (by simpa only [← mul_assoc, mul_comm K 2] using Nat.mul_le_mul_left K hl)⟩

lemma high_sum {K U C n : ℕ} (ha : IsA337136 a)
    (cap : ∀ j ≥ 3, ∀ p : ℕ, p.Prime → p ∣ a (j-2)+a (j-1) → a j ≤ K*p)
    (ceiling : K^2 * (2*U) ≤ C^2)
    (small : ∀ i < n, a i ≤ U) (j : ℕ) (hj : 3 ≤ j) (hn : j < n) (hc : C < a j) :
    Nat.Prime (a (j-2)+a (j-1)) := by
  let s := a (j-2)+a (j-1)
  have hs : 1 < s := by
    have := pos ha (j-1) (by omega)
    have := pos ha (j-2) (by omega)
    dsimp [s]; omega
  have hU : s ≤ 2*U := by
    have := small (j-1) (by omega)
    have := small (j-2) (by omega)
    dsimp [s]; omega
  by_contra h
  have hi : s.minFac ^ 2 ≤ 2*U := (Nat.minFac_sq_le_self (by omega) h).trans hU
  have b := cap j hj s.minFac (Nat.minFac_prime hs.ne') (Nat.minFac_dvd s)
  have b₂ := Nat.pow_le_pow_left b 2
  rw [mul_pow] at b₂
  have := b₂.trans ((Nat.mul_le_mul_left (K^2) hi).trans ceiling)
  nlinarith

/-- Once a large term has occurred, every subsequent generating sum is
strictly larger than that term, until a pair of small entries intervenes. -/
lemma propagate {l r C i : ℕ} (ha : IsA337136 a) (hl : 3 ≤ l)
    (dense : ∀ j, l ≤ j → j+1 < r → 2*C < a j ∨ 2*C < a (j+1))
    (high : ∀ j, l ≤ j → j < r → C < a j → a (j-2)+a (j-1) ≤ a j)
    (hi : l ≤ i) :
    ∀ j, i < j → j < r → a i < a (j-2)+a (j-1) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj hr
    have p := pos ha (j-2) (by omega)
    have q := pos ha (j-1) (by omega)
    by_cases h₁ : j-1=i
    · rw [h₁]; omega
    by_cases h₂ : j-2=i
    · rw [h₂]; omega
    have h := dense (j-2) (by omega) (by omega)
    rw [show j-2+1=j-1 by omega] at h
    rcases h with h|h
    · have := (ih (j-2) (by omega) (by omega) (by omega)).trans_le
        (high (j-2) (by omega) (by omega) (by omega))
      omega
    · have := (ih (j-1) (by omega) (by omega) (by omega)).trans_le
        (high (j-1) (by omega) (by omega) (by omega))
      omega

lemma get_mates {b K : ℕ} (ha : IsA337136 a) (hb : 3 ≤ b) (hK : 2 ≤ K)
    (big : ∀ i ≥ b, K*K < a i)
    (cap : ∀ j ≥ 3, ∀ p : ℕ, p.Prime → p ∣ a (j-2)+a (j-1) → a j ≤ K*p) :
    ∃ f : ℕ → ℕ, ∀ i ≥ b, a i % 2 = 0 →
      f i < i ∧ a (f i) % 2 = 1 ∧ a i ≤ 2*a (f i) ∧
      ∃ p : ℕ, p.Prime ∧ K < p ∧ p ∣ a (f i) ∧ a (f i)+p = a i ∧
        a i ≤ K*p ∧ p ∣ a (i-2) + a (i-1) := by
  have pick : ∀ i ≥ b, a i % 2 = 0 → ∃ j < i, a j % 2 = 1 ∧ a i ≤ 2*a j ∧
      ∃ p : ℕ, p.Prime ∧ K < p ∧ p ∣ a j ∧ a j+p = a i ∧
        a i ≤ K*p ∧ p ∣ a (i-2) + a (i-1) := by
    intro i hi he
    obtain ⟨p,hp,hd,hs⟩ := controller ha (hb.trans hi)
    have le := cap i (hb.trans hi) p hp hs
    have h : K < p := Nat.lt_of_mul_lt_mul_left ((big i hi).trans_le le)
    obtain ⟨j,hj,hodd,hdiv,eq,hi'⟩ := earlier ha (hb.trans hi) hp (by omega) hd hs he
    exact ⟨j,hj,hodd,hi',p,hp,h,hdiv,eq,le,hs⟩
  choose! f hf using pick
  exact ⟨f,hf⟩

lemma conflict {l r C : ℕ} (ha : IsA337136 a) (hl : 3 ≤ l)
    (dense : ∀ j, l ≤ j → j+1 < r → 2*C < a j ∨ 2*C < a (j+1))
    (high : ∀ j, l ≤ j → j < r → C < a j → (a (j-2)+a (j-1)).Prime)
    {i j p : ℕ} (hi : l ≤ i) (hij : i < j) (hj : j < r)
    (hp : p.Prime) (hd : p ∣ a i) (hs : p ∣ a (j-2)+a (j-1))
    (e : a i+p = a j) :
    a j ≤ 2*C ∧ a i ≤ 2*C := by
  by_cases small : a j ≤ 2*C
  · omega

  have grow : ∀ u, l ≤ u → u < r → C < a u → a (u-2)+a (u-1) ≤ a u := by
    intro u hu hr hc
    obtain ⟨q,hq,hqu,hqs⟩ := controller ha (hl.trans hu)
    have heq := ((Nat.dvd_prime (high u hu hr hc)).mp hqs).resolve_left hq.ne_one
    rw [← heq]
    exact Nat.le_of_dvd (pos ha u (by omega)) hqu
  have hgt := propagate ha hl dense grow hi j hij hj
  have eq := ((Nat.dvd_prime (high j (by omega) hj (by omega))).mp hs).resolve_left hp.ne_one
  have hp' := Nat.le_of_dvd (pos ha i (by omega)) hd
  omega

lemma window {b K l r C : ℕ} (ha : IsA337136 a) (hb : 3 ≤ b) (hK : 2 ≤ K)
    (big : ∀ i ≥ b, K*K < a i)
    (cap : ∀ j ≥ 3, ∀ p : ℕ, p.Prime → p ∣ a (j-2)+a (j-1) → a j ≤ K*p)
    (hl : b ≤ l)
    (dense : ∀ j, l ≤ j → j+1 < r → 2*C < a j ∨ 2*C < a (j+1))
    (high : ∀ j, l ≤ j → j < r → C < a j → (a (j-2)+a (j-1)).Prime) :
    r ≤ l + 4*b + 5 := by
  obtain ⟨f,hf⟩ := get_mates ha hb hK big cap
  apply interval_bound (f := f) hl _ _ _ dense
  · intro i hi hr he h
    obtain ⟨hij,_,_,p,hp,_,hd,e,_,hs⟩ := hf i (hl.trans hi) he
    exact conflict ha (hb.trans hl) dense high h hij hr hp hd hs e
  · intro i hi
    by_contra! hh
    have hsum : 2 ∣ a (i+2-2)+a (i+2-1) := by
      rw [Nat.add_sub_cancel, show i+2-1 = i+1 by omega]
      omega
    have a₁ := cap (i+2) (by omega) 2 Nat.prime_two hsum
    have a₂ := big (i+2) (by omega)
    have := Nat.mul_le_mul_left K hK
    omega
  · intro i hi he
    exact ⟨(hf i hi he).1,(hf i hi he).2.1⟩
  · intro i hi he j hj ho eq
    obtain ⟨_,oi,_,p,hp,pl,pd,e,_,_⟩ := hf i hi he
    obtain ⟨_,_,_,q,hq,_,qd,g,hq',_⟩ := hf j hj ho
    rw [← eq] at qd g
    have same := large_factor hp hq pl (by omega) pd qd (by omega)
    exact unique ha (hb.trans hi) (hb.trans hj) (by omega)

/-- A uniform bound on the ratio between the output and each prime
dividing the sum is impossible. -/
theorem unbounded (ha : IsA337136 a) (K : ℕ) (hK : 2 ≤ K) :
    ∃ i ≥ 3, ∃ p : ℕ, p.Prime ∧ p ∣ a (i-2)+a (i-1) ∧ K*p < a i := by
  by_contra! cap
  obtain ⟨b,hb,big⟩ := tail ha (K*K)
  let L := 4*b+6
  let F := (2*K)^L
  let C := 4*K^2*F + (range (b+L+1)).sup a + 1
  let U := F*(2*C)
  have hc : 4*K^2*F ≤ C := by dsimp [C]; omega
  have ceiling : K^2 * (2*U) ≤ C^2 := by
    calc
      _ = 4*K^2*F*C := by unfold U; ring
      _ ≤ C*C := Nat.mul_le_mul_right _ hc
      _ = _ := by rw [sq]
  have hF : 1 ≤ F := Nat.one_le_pow _ _ (by omega)
  have hU : C ≤ U := by
    have := Nat.mul_le_mul_right (2*C) hF
    dsimp [U]; omega
  obtain ⟨m,_,hm⟩ := tail ha U
  have ex : ∃ j, U < a j := ⟨m,hm m le_rfl⟩
  let r := Nat.find ex
  have htop : U < a r := Nat.find_spec ex
  have low : ∀ i < r, a i ≤ U := by
    intro i hi
    exact not_lt.mp (Nat.find_min ex hi)
  have hr : b+L < r := by
    by_contra! h
    have hr' : a r ≤ (range (b+L+1)).sup a := le_sup (f := a) (mem_range.mpr (by omega))
    have : a r ≤ C := by dsimp [C]; omega
    omega
  let l := r-L
  have hl : b ≤ l := by dsimp [l]; omega
  have eq : l+L = r := by dsimp [l]; omega
  have dense : ∀ j, l ≤ j → j+1 < r → 2*C < a j ∨ 2*C < a (j+1) := by
    intro j hj hj'
    by_contra! sm
    have h := (scale ha hK cap (by omega) sm.1 sm.2 (r-j)).1
    rw [show j+(r-j)=r by omega] at h
    apply htop.not_ge
    exact h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega : r-j ≤ L)))
  have w := window ha hb hK big cap hl dense (fun j hj jr =>
    high_sum ha cap ceiling low j (by omega) jr)
  dsimp [L] at eq
  omega

lemma seen (ha : IsA337136 a) {p i t : ℕ} (hi : 3 ≤ i) (hp : p.Prime)
    (hs : p ∣ a (i-2) + a (i-1)) (ht : 0 < t) (hlt : t*p < a i) :
    ∃ j ∈ Ico 1 i, a j = t*p := by
  by_contra! miss
  have hg : Nat.gcd (t*p) (a (i-2)+a (i-1)) ≠ 1 := by
    intro eq
    have := Nat.dvd_gcd (dvd_mul_left p t) hs
    rw [eq] at this
    exact hp.ne_one (Nat.eq_one_of_dvd_one this)
  exact hlt.not_ge ((ha.2.2 i hi).2 ⟨Nat.mul_pos ht hp.pos,miss,hg⟩)

/-- Each modulus divides arbitrarily late terms, without assuming recurrence
of any specific prime divisor of the generating sums. -/
theorem multiples (ha : IsA337136 a) (m : ℕ) (hm : 1 ≤ m) (N : ℕ) :
    ∃ j ≥ N, 1 ≤ j ∧ m ∣ a j := by
  let T := m * ((range N).sup a + 2)
  have lb : (range N).sup a + 2 ≤ T := Nat.le_mul_of_pos_left _ hm
  obtain ⟨i,hi,p,hp,hs,hbig⟩ := unbounded ha T (by omega)
  obtain ⟨j,hj,e⟩ := seen ha hi hp hs (by omega : 0 < T) hbig
  refine ⟨j,?_,(mem_Ico.mp hj).1,?_⟩
  · by_contra! h
    have ub : a j ≤ (range N).sup a := le_sup (f := a) (mem_range.mpr h)
    have := Nat.le_mul_of_pos_right T hp.pos
    omega
  · rw [e]; unfold T; rw [mul_assoc]
    exact dvd_mul_right _ _

theorem first (ha : IsA337136 a) (d : ℕ) (hd : 3 ≤ d) :
    ∃ i ≥ 3, d ∣ a i ∧ ∀ j ∈ Ico 1 i, ¬d ∣ a j := by
  classical
  have ex : ∃ i, 1 ≤ i ∧ d ∣ a i := by
    obtain ⟨j,hj,_,h⟩ := multiples ha d (by omega) 1
    exact ⟨j,hj,h⟩
  let i := Nat.find ex
  obtain ⟨hi,hm⟩ := Nat.find_spec ex
  change 1 ≤ i at hi
  change d ∣ a i at hm
  refine ⟨i,?_,hm,fun j hj h => Nat.find_min ex (mem_Ico.mp hj).2 ⟨(mem_Ico.mp hj).1,h⟩⟩
  have := Nat.le_of_dvd (pos ha i hi) hm
  by_contra! h
  interval_cases i
  · rw [ha.1] at this; omega
  · rw [ha.2.1] at this; omega

/-- If the sum were odd at the first appearance of a multiple of a power of
two d, the label would have to be exactly d times an odd prime. -/
lemma odd_first (ha : IsA337136 a) {k d i : ℕ} (hd : d = 2^k)
    (hi : 3 ≤ i) (hm : d ∣ a i) (fresh : ∀ j ∈ Ico 1 i, ¬d ∣ a j)
    (odd : ¬2 ∣ a (i-2) + a (i-1)) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ a i = d*q ∧ q ∣ a (i-2)+a (i-1) := by
  obtain ⟨q,hq,hx,hs⟩ := controller ha hi
  have hne : q ≠ 2 := fun h => odd (h ▸ hs)
  have cop : q.Coprime d := by
    rw [hd]
    exact (hq.coprime_iff_not_dvd.mpr (fun h =>
      hne (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hq.ne_one))).pow_right _
  have lo := Nat.le_of_dvd (pos ha i (by omega)) (cop.symm.mul_dvd_of_dvd_of_dvd hm hx)
  refine ⟨q,hq,by have := hq.two_le; omega,le_antisymm ?_ lo,hs⟩
  by_contra! h
  obtain ⟨j,hj,e⟩ := seen ha hi hq hs (show 0 < d by rw [hd]; positivity) h
  exact fresh j hj (e ▸ dvd_mul_right _ _)

/-- With three preceding multiples of q, the previous label and the
current label are both generated using q. -/
lemma consecutive (ha : IsA337136 a) {q i j t : ℕ} (hq : q.Prime)
    (hi : 4 ≤ i) (hj : 3 ≤ j)
    (hd : ∀ s, 1 ≤ s → s ≤ 3 → q ∣ a (i-s))
    (hs : q ∣ a (j-2)+a (j-1))
    (ei : a i = (t+1)*q) (ej : a j = t*q) : j = i-1 := by
  have hx := pos ha j (by omega)
  have ht : 0 < t := Nat.pos_of_mul_pos_right (ej ▸ hx : 0 < t*q)
  obtain ⟨u,hu,h⟩ := seen ha (show 3 ≤ i by omega) hq (dvd_add (hd 2 (by decide) (by decide))
    (hd 1 (by decide) (by decide))) ht (by rw [ei]; exact Nat.mul_lt_mul_of_pos_right (by omega) hq.pos)
  have he : 3 ≤ u := by
    have := (mem_Ico.mp hu).1
    have hl := (Nat.le_mul_of_pos_left q ht)
    have ub : 3 ≤ t*q := by
      by_contra! tiny
      have := hq.two_le
      have ne := (ha.2.2 j hj).1.2.1 2 (mem_Ico.mpr ⟨by omega,by omega⟩)
      rw [ha.2.1,ej] at ne
      omega
    by_contra! hu'
    interval_cases u
    · rw [ha.1] at h; omega
    · rw [ha.2.1] at h; omega
  have eq := unique ha he hj (h.trans ej.symm)
  have hji := (mem_Ico.mp hu).2
  by_contra hne
  have hj' : j < i-1 := by omega
  have hi' : 3 ≤ i-1 := by omega
  have small := pos ha (i-1) (by omega)
  obtain ⟨v,ev⟩ := hd 1 (by decide) (by decide)
  rw [mul_comm] at ev
  have hv := Nat.pos_of_mul_pos_right (ev ▸ small : 0 < v*q)
  have cl : q ∣ a (i-1-2)+a (i-1-1) :=
    dvd_add (hd 3 (by decide) (by decide)) (hd 2 (by decide) (by decide))
  rcases le_or_gt v t with hle|hgt
  · rcases hle.eq_or_lt with eq'|hlt
    · exact hne (unique ha hj hi' (by rw [ej,ev,eq']))
    obtain ⟨w,hw,ew⟩ := seen ha hj hq hs hv (by rw [ej]; exact Nat.mul_lt_mul_of_pos_right hlt hq.pos)
    exact (ha.2.2 _ hi').1.2.1 w (mem_Ico.mpr ⟨(mem_Ico.mp hw).1,
      (mem_Ico.mp hw).2.trans hj'⟩) (ew.trans ev.symm)
  · rcases (show t+1 ≤ v by omega).eq_or_lt with eq'|hlt
    · exact (ha.2.2 i (by omega)).1.2.1 (i-1) (mem_Ico.mpr ⟨by omega,by omega⟩)
        (by rw [ei,ev,eq'])
    obtain ⟨w,hw,ew⟩ := seen ha hi' hq cl (Nat.succ_pos t)
      (by rw [ev]; exact Nat.mul_lt_mul_of_pos_right hlt hq.pos)
    exact (ha.2.2 i (by omega)).1.2.1 w (mem_Ico.mpr ⟨(mem_Ico.mp hw).1,
      by have := (mem_Ico.mp hw).2; omega⟩) (ew.trans ei.symm)

/-- A long prefix containing q,...,dq can afford only i-d labels outside
this set. Each such position can obstruct three later positions. -/
lemma budget {q i d : ℕ} (hq : q.Prime)
    (allq : ∀ t, 1 ≤ t → t ≤ d → ∃ j ∈ Icc 1 i, a j = t*q) :
    d + ((Icc 1 i).filter (fun j => ¬q ∣ a j)).card ≤ i := by
  let V := (Icc 1 i).filter (fun j => q ∣ a j)
  have sub : (Icc 1 d).image (fun t => t*q) ⊆ V.image a := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,e⟩ := allq t (mem_Icc.mp ht).1 (mem_Icc.mp ht).2
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,by rw [e]; exact dvd_mul_left _ _⟩,e⟩
  have ub := (card_le_card sub).trans card_image_le
  rw [card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_right hq.pos h),
    Nat.card_Icc] at ub
  have part := card_filter_add_card_filter_not (s := Icc 1 i) (fun j => q ∣ a j)
  rw [Nat.card_Icc] at part
  unfold V at ub
  omega

lemma avoid {q i B r : ℕ} (hq : q.Prime) (hr : r.Prime) (hne : q ≠ r)
    (bound : ((Icc 1 i).filter (fun j => ¬q ∣ a j)).card ≤ B) :
    ∃ x ≤ B, ∀ j ∈ Icc 1 i, a j ≠ (x*q+1)*r := by
  by_contra! h
  let V := (Icc 1 i).filter (fun j => ¬q ∣ a j)
  have sub : (range (B+1)).image (fun x => (x*q+1)*r) ⊆ V.image a := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨j,hj,e⟩ := h x (Nat.lt_succ_iff.mp (mem_range.mp hx))
    refine mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,?_⟩,e⟩
    rw [e]
    intro dh
    rcases hq.dvd_mul.mp dh with h' | h'
    · exact hq.ne_one (Nat.eq_one_of_dvd_one ((Nat.dvd_add_right (dvd_mul_left q x)).mp h'))
    · exact hne (((Nat.dvd_prime hr).mp h').resolve_left hq.ne_one)
  have ub := (card_le_card sub).trans card_image_le
  have inj : Function.Injective (fun x => (x*q+1)*r) := by
    intro x y e
    exact Nat.eq_of_mul_eq_mul_right hq.pos
      (Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_right hr.pos e))
  rw [card_image_of_injective _ inj,card_range] at ub
  exact Nat.not_succ_le_self B (ub.trans bound)

/-- If q is a prime above 3, a prefix containing q,2q,...,dq has
length at least d + (d−5)/12. The argument uses disjoint triples of
multipliers, each containing a late application of the rule at a sum
divisible by 3 unless there is an interruption. -/
lemma spaced {q i d B : ℕ} (ha : IsA337136 a) (hq : q.Prime) (hbig : 3 < q)
    (allq : ∀ t, 1 ≤ t → t ≤ d → ∃ j ∈ Icc 1 i, a j = t*q)
    (bound : ((Icc 1 i).filter (fun j => ¬q ∣ a j)).card ≤ B) :
    d < 12*B+6 := by
  by_contra! far
  let V := (Icc 1 i).filter (fun j => ¬q ∣ a j)
  let f := fun j : ℕ => (a j / q - 1)/3
  let T := fun s : ℕ => V.image (fun j => f (j+s))
  let J := Icc (B+1) (4*B+1)
  obtain ⟨x,hx,missing⟩ := avoid hq Nat.prime_three (by omega) bound
  have bad : ∃ b ∈ J, b ∉ T 1 ∪ T 2 ∪ T 3 := by
    by_contra! h
    have ub : J ⊆ T 1 ∪ T 2 ∪ T 3 := fun _ h' => h _ h'
    have hh : ∀ s, (T s).card ≤ B := fun _ => card_image_le.trans bound
    have h₁ := (card_le_card ub).trans (card_union_le _ _)
    have h₂ := card_union_le (T 1) (T 2)
    have := hh 1
    have := hh 2
    have := hh 3
    unfold J at h₁
    rw [Nat.card_Icc] at h₁
    omega
  obtain ⟨b,hb,out⟩ := bad
  have h₁ := (mem_Icc.mp hb).1
  have h₂ := (mem_Icc.mp hb).2
  have clean : ∀ t, 3*b+1 ≤ t → t ≤ 3*b+3 →
      ∃ j, 4 ≤ j ∧ j ≤ i ∧ a j = t*q ∧ ∀ s, 1 ≤ s → s ≤ 3 → q ∣ a (j-s) := by
    intro t lo hi
    obtain ⟨j,hj,e⟩ := allq t (by omega) (by omega)
    obtain ⟨jl,jr⟩ := mem_Icc.mp hj
    have he : f j = b := by
      unfold f
      rw [e,Nat.mul_div_cancel _ hq.pos]; omega
    have ne : ∀ s, 1 ≤ s → s ≤ 3 → b ∉ T s := by
      intro s hs hs'
      simp only [mem_union,not_or] at out
      interval_cases s
      · exact out.1.1
      · exact out.1.2
      · exact out.2
    have large : 3 ≤ j := by
      have := Nat.le_mul_of_pos_left q (show 0 < t by omega)
      by_contra! hj'
      interval_cases j
      · rw [ha.1] at e; omega
      · rw [ha.2.1] at e; omega
    have hd : ∀ s, 1 ≤ s → s ≤ 3 → s < j → q ∣ a (j-s) := by
      intro s hs hs' hj'
      by_contra h
      exact ne s hs hs' (mem_image.mpr ⟨j-s,mem_filter.mpr
        ⟨mem_Icc.mpr ⟨by omega,by omega⟩,h⟩,by rw [Nat.sub_add_cancel hj'.le,he]⟩)
    have hj' : 4 ≤ j := by
      by_contra! h
      have e' := hd 2 (by decide) (by decide) (by omega)
      rw [show j-2=1 by omega,ha.1] at e'
      exact hq.ne_one (Nat.eq_one_of_dvd_one e')
    exact ⟨j,hj',jr,e,fun s hs hs' => hd s hs hs' (by omega)⟩
  obtain ⟨l,hl,_,el,dl⟩ := clean (3*b+1) (by omega) (by omega)
  obtain ⟨m,hm,_,em,dm⟩ := clean (3*b+2) (by omega) (by omega)
  obtain ⟨n,hn,hni,en,dn⟩ := clean (3*b+3) (by omega) (by omega)
  have lm : l = m-1 := consecutive ha hq hm (by omega) dm
    (dvd_add (dl 2 (by decide) (by decide)) (dl 1 (by decide) (by decide))) em el
  have mn : m = n-1 := consecutive ha hq hn (by omega) dn
    (dvd_add (dm 2 (by decide) (by decide)) (dm 1 (by decide) (by decide))) en em
  have sum : 3 ∣ a (n-2)+a (n-1) := by
    rw [show n-2=l by omega,← mn,el,em]
    exact ⟨(2*b+1)*q,by ring⟩
  have lt : (x*q+1)*3 < a n := by
    have h := Nat.mul_le_mul_right q (show x+1 ≤ b by omega)
    rw [en]
    nlinarith
  obtain ⟨u,hu,eu⟩ := seen ha (by omega : 3 ≤ n) Nat.prime_three sum
    (Nat.succ_pos (x*q)) lt
  exact missing u (mem_Icc.mpr ⟨(mem_Ico.mp hu).1,(mem_Ico.mp hu).2.le.trans hni⟩) eu

/-- Early arrival of *some* multiple, with no restriction on its value. -/
def H1 : Prop := ∀ a : ℕ → ℕ, IsA337136 a → ∀ K : ℕ, ∃ k ≥ K, ∃ j ≥ 1,
  2^k ∣ a j ∧ 25*j ≤ 27*2^k

/-- At least a tenth of a sufficiently long prefix avoids divisibility by 3. -/
def H2 : Prop := ∀ a : ℕ → ℕ, IsA337136 a → ∃ M : ℕ, ∀ i ≥ M,
  i ≤ 10 * ((Icc 1 i).filter (fun j => ¬3 ∣ a j)).card

/-- Even without H1, every sufficiently high dyadic level is reached.
Given H2, a level first reached at an odd sum must be late. -/
theorem delay (ha : IsA337136 a) {i k d : ℕ} (hd : d = 2^k) (hl : 150 ≤ d)
    (hi : 3 ≤ i) (hm : d ∣ a i) (fresh : ∀ j ∈ Ico 1 i, ¬d ∣ a j)
    (odd : ¬2 ∣ a (i-2)+a (i-1))
    (few : i ≤ 10 * ((Icc 1 i).filter (fun j => ¬3 ∣ a j)).card) :
    27*d < 25*i := by
  obtain ⟨q,hq,hq',e,hs⟩ := odd_first ha hd hi hm fresh odd
  have allq : ∀ t, 1 ≤ t → t ≤ d → ∃ j ∈ Icc 1 i, a j = t*q := by
    intro t ht ht'
    rcases ht'.eq_or_lt with eq|lt
    · exact ⟨i,mem_Icc.mpr ⟨by omega,le_rfl⟩,by rw [eq,e]⟩
    obtain ⟨j,hj,h⟩ := seen ha hi hq hs ht (by rw [e]; exact Nat.mul_lt_mul_of_pos_right lt hq.pos)
    exact ⟨j,mem_Icc.mpr ⟨(mem_Ico.mp hj).1,(mem_Ico.mp hj).2.le⟩,h⟩
  have ub := budget hq allq
  rcases hq'.eq_or_lt with eq|gt
  · subst q
    omega
  have := spaced ha hq gt allq (le_refl _)
  omega

theorem main : H1 → H2 → OMA.R_oeis_a337136_R2.H1 := by
  intro early rare a ha N
  obtain ⟨M,hm⟩ := rare a ha
  let L := N+M
  obtain ⟨k,hk,j,hj,hdiv,limit⟩ := early a ha ((range L).sup a + 150)
  have hk' : k < 2^k := Nat.lt_two_pow_self
  obtain ⟨i,hi,hdi,fresh⟩ := first ha (2^k) (by omega)
  have jl : i ≤ j := by
    by_contra! h
    exact fresh j (mem_Ico.mpr ⟨hj,h⟩) hdiv
  have large : L ≤ i := by
    by_contra! h
    have ub : a i ≤ (range L).sup a := le_sup (f := a) (mem_range.mpr h)
    have := Nat.le_of_dvd (pos ha i (by omega)) hdi
    omega
  dsimp [L] at large
  refine ⟨i,by omega,hi,?_⟩
  by_contra odd
  have := delay ha (show 2^k = 2^k from rfl) (by omega) hi hdi fresh odd (hm i (by omega))
  omega

end OMA.R_oeis_a337136_R2_H1_R2
