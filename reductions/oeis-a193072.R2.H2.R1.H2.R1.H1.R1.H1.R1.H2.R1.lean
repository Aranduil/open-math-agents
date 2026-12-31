import OMAReductions.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1_H1_R1

-- Reduction oeis-a193072.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1 of step oeis-a193072.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

open Finset

/- Use the descending factors K and two-generation screen of the
parent reduction by @MonMothma1ABY. A screened child belongs to C.
The number a counts descending factors beyond the first.

H1 concerns a chain on which every screened sibling has zero
immediate excess. Stop at a vertex z of positive excess. An extra
allowance is needed only if two children of z could lead to positive
excess. A child of zero excess with no screened continuation cannot.
The first edge has already failed the direct product and log tests. -/
def H1 : Prop :=
  ∀ (m q z : ℕ) (l : List ℕ),
    let h := fun p : ℕ => (p^2+p+1)/3
    let K := fun p => (h p).primeFactors.filter fun q => 3*q ≤ 2*p+1
    let ok := fun p : ℕ => 729 ≤ p ∧ p.Prime ∧ p%3 = 1 ∧ (K p).Nonempty ∧
      ∀ x ∈ insert p (K p ∪ (K p).biUnion K), ∀ t ∈ (h x).primeFactors, 243 ≤ t
    let C : ℕ → Finset ℕ := fun p => (K p).filter ok
    let a : ℕ → ℕ := fun p => (K p).card - 1
    let L : ℕ → ℕ := fun p => Nat.log 9 p - 1
    let J : ℕ → Finset ℕ := fun p => (C p).filter fun q : ℕ => 0 < a q ∨ (C q).Nonempty
    ok m → (m :: q :: l).IsChain
      (fun x y => y ∈ C x ∧ ∀ r ∈ C x, r ≠ y → a r = 0) →
    (m :: q :: l).getLast? = some z → 0 < a z →
    m < (∏ r ∈ K m, r) → L m < a m + L q →
    6*((m :: q :: l).map a).sum +
      (if 2 ≤ (J z).card then 5*(L z - a z) else 0) ≤ 6*L m

/- H2 is a test at one prime m. Compute u and b in increasing
order on the screened primes up to m, counting repeated descendants
along each incoming branch. Only forks with at least two positive children
remain. If the child product is at most m, total child mass two is
already covered by the finite screen and sparse_fork. -/
def H2 : Prop :=
  ∀ (m : ℕ) (u b : ℕ → ℕ),
    let h := fun p : ℕ => (p^2+p+1)/3
    let K := fun p => (h p).primeFactors.filter fun q => 3*q ≤ 2*p+1
    let ok := fun p : ℕ => 729 ≤ p ∧ p.Prime ∧ p%3 = 1 ∧ (K p).Nonempty ∧
      ∀ x ∈ insert p (K p ∪ (K p).biUnion K), ∀ t ∈ (h x).primeFactors, 243 ≤ t
    let C : ℕ → Finset ℕ := fun p => (K p).filter ok
    let a : ℕ → ℕ := fun p => (K p).card - 1
    let L : ℕ → ℕ := fun p => Nat.log 9 p - 1
    ok m →
    (∀ p ≤ m, ok p → u p = a p + ∑ q ∈ C p, u q) →
    (∀ p ≤ m, ok p → b p = a p + (C p).sup b) →
    2 ≤ ((C m).filter fun q => 0 < u q).card →
    (m < (∏ q ∈ K m, q) ∨ 3 ≤ ∑ q ∈ C m, u q) →
    5*a m + 11*(∑ q ∈ C m, u q) ≤ 5*(L m + (C m).sup b)

-- Omit a largest child. If it was in the chosen subset, its
-- contribution is covered by a distinct child outside that subset.
lemma choose_loss {C W : Finset ℕ} {w b : ℕ → ℕ} (hs : W ⊆ C)
    (hw : ∀ q ∈ W, w q ≤ b q)
    (hf : ∀ q ∈ W, ∃ r ∈ C, r ∉ W ∧ w q ≤ b r) :
    (∑ q ∈ W, w q) + C.sup b ≤ ∑ q ∈ C, b q := by
  rcases C.eq_empty_or_nonempty with h|h
  · subst C
    simp [subset_empty.mp hs]
  obtain ⟨q,hq,he⟩ := exists_mem_eq_sup C h b
  rw [he,← sum_erase_add C b hq]
  apply Nat.add_le_add_right
  by_cases hh : q ∈ W
  · obtain ⟨r,hr,hn,hb⟩ := hf q hh
    have hrq : r ∈ C.erase q := mem_erase.mpr ⟨by rintro rfl; contradiction,hr⟩
    rw [← sum_erase_add W w hh,← sum_erase_add _ b hrq]
    refine Nat.add_le_add ?_ hb
    have hsub : W.erase q ⊆ (C.erase q).erase r := by
      intro i hi
      obtain ⟨hneq,hi⟩ := mem_erase.mp hi
      exact mem_erase.mpr ⟨by rintro rfl; contradiction,mem_erase.mpr ⟨hneq,hs hi⟩⟩
    exact (sum_le_sum fun i hi => hw i (mem_erase.mp hi).2).trans (sum_le_sum_of_subset hsub)
  · have hsub : W ⊆ C.erase q := by
      intro i hi
      exact mem_erase.mpr ⟨by rintro rfl; contradiction,hs hi⟩
    exact (sum_le_sum hw).trans (sum_le_sum_of_subset hsub)

lemma distribute {S X : Finset ℕ} {C : ℕ → Finset ℕ}
    (h : ∀ q ∈ X, ∃ p ∈ S, q ∈ C p) (v : ℕ → ℕ) :
    ∑ q ∈ X, v q ≤ ∑ p ∈ S, ∑ q ∈ C p, v q := by
  choose! g hg hh using h
  rw [← sum_fiberwise_of_maps_to hg v]
  refine sum_le_sum fun p _ => sum_le_sum_of_subset ?_
  intro q hq
  obtain ⟨hx,he⟩ := mem_filter.mp hq
  rw [← he]
  exact hh q hx

-- Locally the surplus of 11u - 5b over its child values is
-- 6a + 5 times the sum of child heights other than a maximum.
-- Assign each competing start to one witness and telescope.
lemma ceiling {S W : Finset ℕ} {C : ℕ → Finset ℕ} {a b u w : ℕ → ℕ}
    (hu : ∀ p ∈ S, u p = a p + ∑ q ∈ C p, u q)
    (hb : ∀ p ∈ S, b p = a p + (C p).sup b)
    (hbu : ∀ q, b q ≤ u q)
    (hw : ∀ q ∈ S, w q ≤ b q)
    (hs : W ⊆ S)
    (hwit : ∀ q ∈ W, ∃ p ∈ S, q ∈ C p ∧ ∃ r ∈ C p, r ∉ W ∧ r ∈ S ∧ w q ≤ w r)
    (R : Finset ℕ) (hr : R ⊆ S) (hcov : ∀ q ∈ S \ R, ∃ p ∈ S, q ∈ C p) :
    6 * (∑ p ∈ S, a p) + 5 * (∑ q ∈ W, w q) ≤ ∑ p ∈ R, (11*u p - 5*b p) := by
  let v (q : ℕ) := 11*u q - 5*b q
  have eq (i : ℕ) : v i + 5*b i = 11*u i := by unfold v; have := hbu i; omega
  choose! g hg hk hh using hwit
  let Y (p : ℕ) := W.filter fun i => g i = p
  have loc (p : ℕ) (hp : p ∈ S) :
      6*a p + 5*(∑ q ∈ Y p, w q) + (∑ q ∈ C p, v q) ≤ v p := by
    have hy : Y p ⊆ C p := by
      intro q hq
      obtain ⟨h,he⟩ := mem_filter.mp hq
      rw [← he]
      exact hk q h
    have hwt (q : ℕ) (hq : q ∈ Y p) : ∃ r ∈ C p, r ∉ Y p ∧ w q ≤ b r := by
      obtain ⟨h,he⟩ := mem_filter.mp hq
      obtain ⟨r,hr,hn,hrS,hle⟩ := hh q h
      exact ⟨r,he ▸ hr,fun h => hn (mem_filter.mp h).1,hle.trans (hw _ hrS)⟩
    have hd := choose_loss (w := w) (b := b) hy (fun q hq => hw _ (hs (mem_filter.mp hq).1)) hwt
    have ee := sum_congr (s₁ := C p) rfl (fun q _ => eq q)
    rw [sum_add_distrib,← mul_sum,← mul_sum] at ee
    have := eq p
    have := hu p hp
    have := hb p hp
    omega
  have hsum := sum_le_sum loc
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at hsum
  have he : (∑ p ∈ S, ∑ q ∈ Y p, w q) = ∑ q ∈ W, w q :=
    sum_fiberwise_of_maps_to hg w
  rw [he,← sum_sdiff hr (f := v)] at hsum
  have hd := distribute hcov v
  change _ ≤ ∑ p ∈ R, v p
  omega

-- Distinct sources each contribute an integer logarithm.
-- Only one initial unit is needed in the final bound.
lemma source_budget {R : Finset ℕ} (hr : R.Nonempty) (hb : ∀ p ∈ R, 9 ≤ p) :
    (∑ p ∈ R, (Nat.log 9 p - 1)) ≤ Nat.log 9 (∏ p ∈ R, p) - 1 := by
  have hx : 9 ^ (∑ p ∈ R, Nat.log 9 p) ≤ ∏ p ∈ R, p := by
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod' fun p hp => Nat.pow_log_le_self _ (by have := hb p hp; omega)
  have ht := Nat.le_log_of_pow_le (by decide : 1 < 9) hx
  have ho (p : ℕ) (hp : p ∈ R) : 1 ≤ Nat.log 9 p :=
    (show 1 ≤ Nat.log 9 9 by decide).trans (Nat.log_mono_right (hb p hp))
  rw [sum_tsub_distrib R ho,sum_const,nsmul_eq_mul,mul_one]
  simp only [Nat.cast_id]
  have := card_pos.mpr hr
  omega

-- After multiplying by 12, the slack at equality is (6M - 5U)^2.
lemma quad {M U t : ℕ} (h : 6*M + 11*U ≤ 6*t) :
    8 * (U * (2*M + U)) ≤ 3*t^2 := by
  have hsq := Nat.pow_le_pow_left h 2
  zify at hsq ⊢
  nlinarith [sq_nonneg (6*(M:ℤ)-5*U)]

lemma budget_to_goal {M t : ℕ} {W : Finset ℕ} {w : ℕ → ℕ}
    (h : 6*M + 11*(∑ q ∈ W, w q) ≤ 6*t) :
    8*(∑ q ∈ W, w q * (2*M + ∑ r ∈ W.erase q, w r)) ≤ 3*t^2 := by
  refine le_trans ?_ (quad h)
  rw [sum_mul]
  exact Nat.mul_le_mul_left _ (sum_le_sum fun q _ => Nat.mul_le_mul_left _
    (Nat.add_le_add_left (sum_le_sum_of_subset (erase_subset q W)) _))

-- Each eligible prime has a finite descending tree. The recurrences
-- give total excess u and maximum path excess b, with b at most u.
lemma tree_data (C : ℕ → Finset ℕ) (a : ℕ → ℕ)
    (hlt : ∀ p, ∀ q ∈ C p, q < p) :
    ∃ u b : ℕ → ℕ, (∀ p, u p = a p + ∑ q ∈ C p, u q) ∧
      (∀ p, b p = a p + (C p).sup b) ∧ ∀ p, b p ≤ u p := by
  let u : ℕ → ℕ := fun p => Nat.strongRecOn p fun i ih =>
    a i + ∑ q ∈ (C i).attach, ih q.val (hlt i _ q.property)
  let b : ℕ → ℕ := fun p => Nat.strongRecOn p fun i ih =>
    a i + (C i).attach.sup (fun q => ih q.val (hlt i _ q.property))
  have hu (p : ℕ) : u p = a p + ∑ q ∈ C p, u q := by
    conv_lhs => unfold u; rw [Nat.strongRecOn_eq]
    exact congrArg (a p + ·) (sum_attach (C p) u)
  have hb (p : ℕ) : b p = a p + (C p).sup b := by
    conv_lhs => unfold b; rw [Nat.strongRecOn_eq]
    apply congrArg (a p + ·)
    apply le_antisymm
    · exact Finset.sup_le fun i _ => le_sup (f := b) i.property
    · exact Finset.sup_le fun i hi => le_sup (f := fun q : {x // x ∈ C p} => b q.val)
        (mem_attach _ ⟨i,hi⟩)
  refine ⟨u,b,hu,hb,?_⟩
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    rw [hb,hu]
    apply Nat.add_le_add_left
    exact Finset.sup_le fun i hi => (ih i (hlt p i hi)).trans
      (single_le_sum (f := u) (fun _ _ => Nat.zero_le _) hi)

-- Follow the only positive child up to the first fork or the last
-- positive vertex. Every sibling before the endpoint has zero u.
lemma ray {R : ℕ → ℕ → Prop} {C : ℕ → Finset ℕ} {a u b cap : ℕ → ℕ} {P : ℕ → Prop}
    (hlt : ∀ p, ∀ q ∈ C p, q < p)
    (hP : ∀ p, ∀ q ∈ C p, P q)
    (hR : ∀ p, ∀ q ∈ C p, (∀ r ∈ C p, r ≠ q → u r = 0) → R p q)
    (hu : ∀ p, u p = a p + ∑ q ∈ C p, u q)
    (hb : ∀ p, b p = a p + (C p).sup b)
    (ha : ∀ p, 2 ≤ (C p).card → 0 < a p)
    (hc : ∀ p, 6*a p ≤ cap p)
    (hfork : ∀ p, P p → 2 ≤ ((C p).filter fun q => 0 < u q).card →
      6*a p + 11*(∑ q ∈ C p, u q) ≤ cap p + 5*(C p).sup b)
    (p : ℕ) (hp : P p) (hpos : 0 < u p) :
    ∃ (l : List ℕ) (z : ℕ), (p :: l).IsChain R ∧
      (p :: l).getLast? = some z ∧ 0 < a z ∧
      11*u p + 6*a z ≤ 5*b p + 6*((p :: l).map a).sum + cap z := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    let F := (C p).filter fun q => 0 < u q
    have hz : (∑ q ∈ C p, u q) = ∑ q ∈ F, u q := by
      symm
      apply sum_subset (filter_subset _ _)
      intro q hq hn
      exact Nat.eq_zero_of_not_pos fun h => hn (mem_filter.mpr ⟨hq,h⟩)
    have hh := hu p
    rw [hz] at hh
    have hbp := hb p
    rcases F.eq_empty_or_nonempty with he|he
    · rw [he,sum_empty] at hh
      refine ⟨[],p,by simp,by simp,by omega,?_⟩
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      have := hc p
      omega
    obtain ⟨q,hq⟩ := he
    obtain ⟨hqc,hqu⟩ := mem_filter.mp hq
    by_cases h : 2 ≤ F.card
    · have h1 := hfork p hp h
      rw [hz] at h1
      have hap := ha p (h.trans (card_le_card (filter_subset _ _)))
      refine ⟨[],p,by simp,by simp,hap,?_⟩
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    · have hs : F = {q} := by
        symm
        apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hq)
        rw [card_singleton]
        omega
      rw [hs,sum_singleton] at hh
      obtain ⟨l,z,hch,he,hz',hcost⟩ := ih q (hlt p q hqc) (hP p q hqc) hqu
      have hpq : R p q := by
        apply hR p q hqc
        intro r hr hne
        by_contra! hn
        have hh' : r ∈ F := mem_filter.mpr ⟨hr,Nat.pos_of_ne_zero hn⟩
        rw [hs,mem_singleton] at hh'
        exact hne hh'
      refine ⟨q::l,z,List.isChain_cons_cons.mpr ⟨hpq,hch⟩,?_,hz',?_⟩
      · simpa using he
      · rw [List.map_cons,List.sum_cons]
        have := le_sup (f := b) hqc
        omega

-- Peel off any initial edges that already pay for their arity.
lemma chain_price {R : ℕ → ℕ → Prop} {a L cap : ℕ → ℕ} {P : ℕ → Prop}
    (hP : ∀ p q, R p q → P q)
    (hs : ∀ p, P p → cap p ≤ 6*L p)
    (hcost : ∀ (p q z : ℕ) (l : List ℕ), P p →
      (p :: q :: l).IsChain R →
      (p :: q :: l).getLast? = some z → 0 < a z →
      L p < a p + L q →
      6*((p :: q :: l).map a).sum + cap z ≤ 6*L p + 6*a z)
    (p z : ℕ) (l : List ℕ) (hp : P p)
    (hch : (p :: l).IsChain R)
    (hl : (p :: l).getLast? = some z) (hz : 0 < a z) :
    6*((p :: l).map a).sum + cap z ≤ 6*L p + 6*a z := by
  induction l generalizing p with
  | nil =>
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst z
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    have := hs p hp
    omega
  | cons q l ih =>
    by_cases h : L p < a p + L q
    · exact hcost p q z l hp hch hl hz h
    obtain ⟨hq,hch'⟩ := List.isChain_cons_cons.mp hch
    rw [List.getLast?_cons_cons] at hl
    have := ih q (hP p q hq) hch' hl
    rw [List.map_cons,List.sum_cons]
    omega

-- Bounds from the product of distinct prime factors of h.
lemma arity {K : Finset ℕ} {p : ℕ} (hp : 729 ≤ p)
    (hb : ∀ q ∈ K, 243 ≤ q) (hv : (∏ q ∈ K, q) ∣ (p^2+p+1)/3) :
    K.card - 1 ≤ Nat.log 9 p - 1 := by
  have hh : (p^2+p+1)/3 < p^2 ∧ 0 < (p^2+p+1)/3 := by
    have : p+1 < 2*p^2 := by nlinarith
    omega
  have h : 81^K.card ≤ ∏ q ∈ K, q := by
    rw [← prod_const]
    exact prod_le_prod' fun q hq => (by decide : 81 ≤ 243).trans (hb q hq)
  have hx : 81^K.card < 81^(Nat.log 9 p + 1) := by
    change _ < (9^2 : ℕ)^(Nat.log 9 p + 1)
    rw [← pow_mul,mul_comm,pow_mul]
    exact ((h.trans (Nat.le_of_dvd hh.2 hv)).trans_lt hh.1).trans
      (Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 9) p) (by decide))
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 81)).mp hx
  omega

lemma cheap {K : Finset ℕ} {p q : ℕ} (hb : ∀ r ∈ K, 243 ≤ r)
    (hq : q ∈ K) (hv : (∏ r ∈ K, r) ≤ p) :
    K.card - 1 + (Nat.log 9 q - 1) ≤ Nat.log 9 p - 1 := by
  have hq' := hb q hq
  have ht : 9^(K.card - 1) ≤ ∏ i ∈ K.erase q, i := by
    rw [← card_erase_of_mem hq,← prod_const]
    exact prod_le_prod' fun i hi => le_trans (by decide : 9 ≤ 243) (hb i (mem_erase.mp hi).2)
  have hm : 9^(K.card - 1 + Nat.log 9 q) ≤ p := by
    rw [pow_add]
    exact (Nat.mul_le_mul ht (Nat.pow_log_le_self _ (by omega : q ≠ 0))).trans
      ((prod_erase_mul _ _ hq).le.trans hv)
  have := Nat.le_log_of_pow_le (by decide : 1 < 9) hm
  have := (show 1 ≤ Nat.log 9 243 by decide).trans (Nat.log_mono_right hq')
  omega

-- A finite screen for the first positive contribution. The product used
-- below covers all possible children of a screened vertex below 2187.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma check_children : ∀ i : Fin 608,
    let q := 243 + 2*i.val
    q.gcd (Nat.factorial 81) = 1 →
    ((q^2+q+1)/3).gcd (Nat.factorial 242) = 1 →
    q ∣ 28949600891248128869597771131809886652153723626495857241 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma check_parents : ∀ i : Fin 243,
    let p := 733 + 6*i.val
    p.gcd (Nat.factorial 81) = 1 →
    ((p^2+p+1)/3).gcd (Nat.factorial 242) = 1 →
    ((p^2+p+1)/3).gcd 28949600891248128869597771131809886652153723626495857241 < 243^2 := by
  decide +kernel

lemma rough {n : ℕ} (hn : 243 ≤ n)
    (hs : ∀ t ∈ ((n^2+n+1)/3).primeFactors, 243 ≤ t) :
    ((n^2+n+1)/3).gcd (Nat.factorial 242) = 1 := by
  by_contra h
  obtain ⟨t,ht,hd⟩ := Nat.exists_prime_and_dvd h
  have hlt := ht.dvd_factorial.mp (hd.trans (Nat.gcd_dvd_right _ _))
  have hge := hs t (Nat.mem_primeFactors.mpr
    ⟨ht,hd.trans (Nat.gcd_dvd_left _ _),by omega⟩)
  omega

lemma big_branch {p : ℕ} {K : Finset ℕ}
    (hp : 729 ≤ p) (hpr : p.Prime) (hmod : p%3=1)
    (hh : ∀ t ∈ ((p^2+p+1)/3).primeFactors, 243 ≤ t)
    (hk : ∀ q ∈ K, q ∈ ((p^2+p+1)/3).primeFactors ∧ 3*q ≤ 2*p+1)
    (hs : ∀ q ∈ K, ∀ t ∈ ((q^2+q+1)/3).primeFactors, 243 ≤ t)
    (ha : 0 < K.card - 1) : 2187 ≤ p := by
  by_contra! hlt
  let v : ℕ := 28949600891248128869597771131809886652153723626495857241
  have test (q : ℕ) (hq : q ∈ K) : q ∣ v := by
    obtain ⟨he,hup⟩ := hk q hq
    have hlow := hh q he
    have hq' := Nat.prime_of_mem_primeFactors he
    have hcop := (hq'.coprime_iff_not_dvd.mpr
      (mt hq'.dvd_factorial.mp (by omega : ¬ q ≤ 81))).gcd_eq_one
    have hr := rough hlow (hs q hq)
    have ho := hq'.eq_two_or_odd.resolve_left (by omega)
    obtain ⟨i,hi⟩ : ∃ i : Fin 608, q = 243 + 2*i.val :=
      ⟨⟨(q-243)/2,by omega⟩,by simp only; omega⟩
    rw [hi] at hcop hr ⊢
    exact check_children i hcop hr
  have small : ((p^2+p+1)/3).gcd v < 243^2 := by
    have hcop := (hpr.coprime_iff_not_dvd.mpr
      (mt hpr.dvd_factorial.mp (by omega : ¬ p ≤ 81))).gcd_eq_one
    have hr := rough (by omega : 243 ≤ p) hh
    have ho := hpr.eq_two_or_odd.resolve_left (by omega)
    obtain ⟨i,hi⟩ : ∃ i : Fin 243, p = 733 + 6*i.val :=
      ⟨⟨(p-733)/6,by omega⟩,by simp only; omega⟩
    rw [hi] at hcop hr ⊢
    exact check_parents i hcop hr
  have hd (q : ℕ) (hq : q ∈ K) : q ∣ ((p^2+p+1)/3).gcd v :=
    Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors (hk q hq).1) (test q hq)
  obtain ⟨r,hr,s,hs',hne⟩ := one_lt_card.mp (show 1 < K.card by omega)
  have hcop := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hk r hr).1)
    (Nat.prime_of_mem_primeFactors (hk s hs').1)).mpr hne
  have hm := hcop.mul_dvd_of_dvd_of_dvd (hd _ hr) (hd _ hs')
  have hge : 243^2 ≤ r*s := by
    rw [pow_two]
    exact Nat.mul_le_mul (hh r (hk _ hr).1) (hh s (hk _ hs').1)
  exact small.not_ge (hge.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left v (by omega)) hm))

-- Two positive children contribute at least 2187 squared. Every
-- other child contributes at least 81, which pays two units of log.
lemma sparse_fork {K T : Finset ℕ} {m : ℕ} (h : T ⊆ K) (hc : 2 ≤ T.card)
    (hsmall : ∀ q ∈ K, 243 ≤ q) (hbig : ∀ q ∈ T, 2187 ≤ q)
    (hv : (∏ q ∈ K, q) ≤ m) :
    2*(K.card - 1) + 4 ≤ Nat.log 9 m - 1 := by
  have hsub := card_le_card h
  have hk : 9^(2*(K.card - T.card)) ≤ ∏ q ∈ K \ T, q := by
    rw [pow_mul,← card_sdiff_of_subset h]
    exact pow_card_le_prod _ _ _ fun q hq =>
      (by decide : 9^2 ≤ 243).trans (hsmall _ (mem_sdiff.mp hq).1)
  have ht : 3^(7*T.card) ≤ ∏ q ∈ T, q := by
    rw [pow_mul]
    exact pow_card_le_prod _ _ _ hbig
  have hh : 9^(2*(K.card - 1)+5) ≤ m := by
    refine le_trans ?_ ((Nat.mul_le_mul hk ht).trans ((prod_sdiff h).le.trans hv))
    rw [show (9:ℕ) = 3^2 by decide,← pow_mul,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have := Nat.le_log_of_pow_le (by decide : 1 < 9) hh
  omega

-- Bound 11u - 5b at the source of each tree. Along a single
-- continuation each step costs 6a. The first fork receives
-- 6a + 5(L-a), which is enough by the fork inequality.
lemma price (h1 : H1) (h2 : H2) :
    let h := fun p : ℕ => (p^2+p+1)/3
    let K := fun p => (h p).primeFactors.filter fun q => 3*q ≤ 2*p+1
    let ok := fun p : ℕ => 729 ≤ p ∧ p.Prime ∧ p%3 = 1 ∧ (K p).Nonempty ∧
      ∀ x ∈ insert p (K p ∪ (K p).biUnion K), ∀ t ∈ (h x).primeFactors, 243 ≤ t
    let C : ℕ → Finset ℕ := fun p => (K p).filter ok
    let a := fun p : ℕ => (K p).card - 1
    let L := fun p : ℕ => Nat.log 9 p - 1
    ∃ u b : ℕ → ℕ, (∀ p, u p = a p + ∑ q ∈ C p, u q) ∧
      (∀ p, b p = a p + (C p).sup b) ∧ (∀ p, b p ≤ u p) ∧
      ∀ p, ok p → 11*u p - 5*b p ≤ 6*L p := by
  intro h K ok C a L
  have hc (p : ℕ) (q : ℕ) (hq : q ∈ C p) : ok q := (mem_filter.mp hq).2
  have hlt (p : ℕ) (q : ℕ) (hq : q ∈ C p) : q < p := by
    have := (hc p q hq).1
    have := (mem_filter.mp (mem_filter.mp hq).1).2
    omega
  obtain ⟨u,b,hu,hb,hbu⟩ := tree_data C a hlt
  refine ⟨u,b,hu,hb,hbu,?_⟩
  have low (p : ℕ) (hp : ok p) (q : ℕ) (hq : q ∈ K p) : 243 ≤ q :=
    hp.2.2.2.2 p (mem_insert_self _ _) q (mem_filter.mp hq).1
  have ha (p : ℕ) (hp : ok p) : a p ≤ L p :=
    arity hp.1 (low p hp)
      ((prod_dvd_prod_of_subset _ _ (fun q : ℕ => q)
        (show K p ⊆ (h p).primeFactors from filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd (h p)))
  let J : ℕ → Finset ℕ := fun p => (C p).filter fun q : ℕ => 0 < a q ∨ (C q).Nonempty
  let R := fun x y => y ∈ C x ∧ ∀ r ∈ C x, r ≠ y → a r = 0
  have hR (p : ℕ) (q : ℕ) (hq : q ∈ C p)
      (he : ∀ r ∈ C p, r ≠ q → u r = 0) : R p q := by
    refine ⟨hq,fun r hr hn => ?_⟩
    have := he r hr hn
    have := hu r
    omega
  have hpos (p : ℕ) (hp : ok p) (hu' : 0 < u p) : 2187 ≤ p := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      by_cases h : 0 < a p
      · exact big_branch (K := K p) hp.1 hp.2.1 hp.2.2.1 (hp.2.2.2.2 p (mem_insert_self _ _))
          (fun q hq => mem_filter.mp hq)
          (fun q hq => hp.2.2.2.2 q (mem_insert_of_mem (mem_union_left _ hq))) h
      · by_contra! hsmall
        have he : ∑ q ∈ C p, u q = 0 := by
          apply sum_eq_zero
          intro q hq
          exact Nat.eq_zero_of_not_pos fun h' =>
            (show q < 2187 from (hlt p q hq).trans hsmall).not_ge
              (ih q (hlt p q hq) (hc p q hq) h')
        have := hu p
        omega
  let cap (p : ℕ) := 6*a p + if 2 ≤ (J p).card then 5*(L p - a p) else 0
  have hmax (p : ℕ) (hp : ok p) : cap p ≤ 6*L p := by
    have := ha p hp
    unfold cap
    split <;> omega
  have hsize (p : ℕ) (hs : 2 ≤ (C p).card) : 0 < a p := by
    have h := hs.trans (card_le_card (show C p ⊆ K p from filter_subset _ _))
    unfold a
    omega
  have hf (p : ℕ) (hp : ok p) (hs : 2 ≤ ((C p).filter fun q => 0 < u q).card) :
      6*a p + 11*(∑ q ∈ C p, u q) ≤ cap p + 5*(C p).sup b := by
    let T := (C p).filter fun q => 0 < u q
    have hT : T ⊆ J p := by
      intro q hq
      obtain ⟨hq',hh⟩ := mem_filter.mp hq
      refine mem_filter.mpr ⟨hq',?_⟩
      rcases (C q).eq_empty_or_nonempty with he|he
      · left
        rw [hu q,he,sum_empty] at hh
        omega
      · exact Or.inr he
    have hbig : 2 ≤ (J p).card := hs.trans (card_le_card hT)
    by_cases hor : p < (∏ q ∈ K p, q) ∨ 3 ≤ ∑ q ∈ C p, u q
    swap
    · push Not at hor
      have hsub : T ⊆ K p := (filter_subset _ _).trans (filter_subset _ _)
      have ht : 2*a p + 4 ≤ L p := sparse_fork hsub hs (low p hp)
        (fun q hq => hpos _ (hc _ _ (mem_filter.mp hq).1) (mem_filter.mp hq).2) hor.1
      have := hsize p (hs.trans (card_le_card (filter_subset _ _)))
      unfold cap
      rw [if_pos hbig]
      omega
    have hex : 5*a p + 11*(∑ q ∈ C p, u q) ≤ 5*(L p + (C p).sup b) :=
      h2 p u b hp (fun q _ _ => hu q) (fun q _ _ => hb q) hs hor
    unfold cap
    rw [if_pos hbig]
    omega
  have he (p q z : ℕ) (l : List ℕ) (hp : ok p)
      (hch : (p :: q :: l).IsChain R)
      (hl : (p :: q :: l).getLast? = some z) (hz : 0 < a z)
      (hd : L p < a p + L q) :
      6*((p :: q :: l).map a).sum + cap z ≤ 6*L p + 6*a z := by
    have hv : p < ∏ r ∈ K p, r := by
      by_contra! hle
      exact hd.not_ge (cheap (low p hp)
        (mem_filter.mp (List.isChain_cons_cons.mp hch).1.1).1 hle)
    have hex : 6*((p :: q :: l).map a).sum +
        (if 2 ≤ (J z).card then 5*(L z - a z) else 0) ≤ 6*L p :=
      h1 p q z l hp hch hl hz hv hd
    unfold cap
    omega
  intro p hp
  by_cases hpu : 0 < u p
  · obtain ⟨l,z,hch,hl,hz,hx⟩ :=
      ray hlt hc hR hu hb hsize (cap := cap) (fun i => Nat.le_add_right _ _) hf p hp hpu
    have := chain_price (R := R) (fun i j h => hc i j h.1) hmax he p z l hp hch hl hz
    omega
  · omega

-- The gcd cancels exactly the primes that occur as children.
lemma root_eq {S R : Finset ℕ} {K : ℕ → Finset ℕ}
    (hk : ∀ p q, q ∈ K p → Nat.Prime q)
    (hr : R = S.filter fun q => ∀ p ∈ S, q ∉ K p)
    (V : ℕ → ℕ) (hv : ∀ p, V p = ∏ q ∈ K p, q) (hp : ∀ p ∈ S, Nat.Prime p) :
    (∏ p ∈ S, p) / Nat.gcd (∏ p ∈ S, p) (∏ p ∈ S, V p) = (∏ p ∈ R, p) := by
  subst R
  let R := S.filter fun q => ∀ p ∈ S, q ∉ K p
  have hs : R ⊆ S := filter_subset _ _
  have hcop : (∏ p ∈ R, p).Coprime (∏ p ∈ S, V p) := by
    apply Nat.Coprime.prod_left
    intro q hq
    obtain ⟨hqs,hn⟩ := mem_filter.mp hq
    apply Nat.Coprime.prod_right
    intro p hps
    rw [hv]
    apply Nat.Coprime.prod_right
    intro r hr
    apply (hp _ hqs).coprime_iff_not_dvd.mpr
    intro hd
    have he := (Nat.prime_dvd_prime_iff_eq (hp _ hqs)
      (hk p r hr)).mp hd
    exact hn _ hps (he.symm ▸ hr)
  have hdiv : (∏ p ∈ S \ R, p) ∣ ∏ p ∈ S, V p := by
    apply prod_primes_dvd _ (fun q hq => (hp _ (mem_sdiff.mp hq).1).prime)
    intro q hq
    obtain ⟨hqs,hn⟩ := mem_sdiff.mp hq
    have : ¬ ∀ p ∈ S, q ∉ K p := fun h => hn (mem_filter.mpr ⟨hqs,h⟩)
    push Not at this
    obtain ⟨p,hps,hk⟩ := this
    apply dvd_trans _ (dvd_prod_of_mem V hps)
    rw [hv]
    exact dvd_prod_of_mem (fun r : ℕ => r) hk
  have he : (∏ p ∈ S, p) = (∏ p ∈ R, p) * ∏ p ∈ S \ R, p := by
    rw [mul_comm]
    exact (prod_sdiff hs).symm
  rw [he,Nat.gcd_mul_of_coprime_of_dvd hcop hdiv]
  exact Nat.mul_div_cancel _ (prod_pos fun p h => (hp _ (mem_sdiff.mp h).1).pos)

-- Sum the recurrence over the chosen disjoint paths.
lemma path_sum {K : ℕ → Finset ℕ} {a : ℕ → ℕ}
    {S D : Finset ℕ} {f w : ℕ → ℕ}
    (hd : D ⊆ S) (hi : Set.InjOn f (↑D)) (hf : ∀ p ∈ D, f p ∈ K p ∩ S)
    (hw : ∀ p ∈ S, w p = a p + if p ∈ D then w (f p) else 0) :
    ∑ p ∈ S \ D.image f, w p = ∑ p ∈ S, a p := by
  have hsub : D.image f ⊆ S := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact (mem_inter.mp (hf _ hp)).2
  have hsum := sum_congr rfl hw
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hd,
    ← sum_image hi] at hsum
  exact Nat.add_right_cancel ((sum_sdiff hsub).trans hsum)

lemma sibling {K : ℕ → Finset ℕ} {a : ℕ → ℕ}
    (ha : ∀ p, a p = (K p).card - 1) {S D W : Finset ℕ} {f w : ℕ → ℕ}
    (hd : D ⊆ S) (hf : ∀ p ∈ D, f p ∈ K p ∩ S)
    (hw : ∀ p ∈ S, w p = a p + if p ∈ D then w (f p) else 0)
    (hws : W ⊆ S \ D.image f)
    (hdom : ∀ q ∈ W, ∃ p ∈ D, q ∈ K p ∧ w q ≤ w (f p)) :
    ∀ q ∈ W, w q < S.sup w := by
  intro q hq
  obtain ⟨p,hp,hk,hb⟩ := hdom q hq
  have hn : q ≠ f p := by
    intro he
    exact (mem_sdiff.mp (hws hq)).2 (mem_image.mpr ⟨p,hp,he.symm⟩)
  have hc : 1 < (K p).card := one_lt_card.mpr ⟨q,hk,f p,(mem_inter.mp (hf _ hp)).1,hn⟩
  have he := hw p (hd hp)
  rw [if_pos hp] at he
  rw [ha p] at he
  exact lt_of_lt_of_le (by omega : w q < w p) (le_sup (hd hp))

lemma start_max {K : ℕ → Finset ℕ} {a : ℕ → ℕ}
    (strict : ∀ {p q : ℕ}, q ∈ K p → q < p) {S D : Finset ℕ} {f w : ℕ → ℕ} (hs : S.Nonempty)
    (hd : D ⊆ S) (hf : ∀ p ∈ D, f p ∈ K p ∩ S)
    (hw : ∀ p ∈ S, w p = a p + if p ∈ D then w (f p) else 0) :
    ∃ m ∈ S \ D.image f, w m = S.sup w := by
  let L := S.filter fun p => w p = S.sup w
  obtain ⟨p,hp,he⟩ := exists_mem_eq_sup S hs w
  have hn : L.Nonempty := ⟨p,mem_filter.mpr ⟨hp,he.symm⟩⟩
  let m := L.max' hn
  obtain ⟨hm,hmax⟩ := mem_filter.mp (show m ∈ L from max'_mem _ _)
  refine ⟨m,mem_sdiff.mpr ⟨hm,?_⟩,hmax⟩
  intro h
  obtain ⟨p,hp,he⟩ := mem_image.mp h
  have heq := hw p (hd hp)
  rw [if_pos hp,he,hmax] at heq
  have hb := le_sup (f := w) (hd hp)
  have hl : p ∈ L := mem_filter.mpr ⟨hd hp,by omega⟩
  exact (strict (mem_inter.mp (hf p hp)).1).not_ge (he.symm ▸ (show p ≤ m from le_max' _ _ hl))


lemma path_estimate {K : ℕ → Finset ℕ} {a : ℕ → ℕ}
    {S D W : Finset ℕ} {f w : ℕ → ℕ} (hs : S.Nonempty)
    (strict : ∀ {p q : ℕ}, q ∈ K p → q < p) (ha : ∀ p, a p = (K p).card - 1)
    (hd : D ⊆ S) (hi : Set.InjOn f (↑D)) (hf : ∀ p ∈ D, f p ∈ K p ∩ S)
    (hw : ∀ p ∈ S, w p = a p + if p ∈ D then w (f p) else 0)
    (hws : W ⊆ S \ D.image f)
    (hdom : ∀ q ∈ W, ∃ p ∈ D, q ∈ K p ∧ w q ≤ w (f p)) :
    S.sup w + (∑ q ∈ W, w q) ≤ ∑ p ∈ S, a p := by
  obtain ⟨m,hm,he⟩ := start_max strict hs hd hf hw
  have hn : m ∉ W := fun h => (sibling ha hd hf hw hws hdom m h).ne he
  rw [← path_sum hd hi hf hw,← he,← sum_insert hn]
  exact sum_le_sum_of_subset (insert_subset hm hws)

-- The sum over all path starts pays for M plus the competing
-- weights U. The extra cost 5U is paid using the sibling exchange.
set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 S h K V A G E hpr hsieve hmany _ D f w W hd hi hf hw hws hdom
  let ok := fun p : ℕ => 729 ≤ p ∧ p.Prime ∧ p%3 = 1 ∧ (K p).Nonempty ∧
    ∀ x ∈ insert p (K p ∪ (K p).biUnion K), ∀ t ∈ (h x).primeFactors, 243 ≤ t
  let C : ℕ → Finset ℕ := fun p => (K p).filter ok
  let a (p : ℕ) := (K p).card - 1
  let L (p : ℕ) := Nat.log 9 p - 1
  let R := S.filter fun q => ∀ p ∈ S, q ∉ K p
  have hR : R ⊆ S := filter_subset _ _
  have hgood (p : ℕ) (hp : p ∈ S) : ok p := by
    obtain ⟨hu,hv,hx,hy⟩ := hpr p hp
    exact ⟨hu,hv,hx,hy,hsieve p hp⟩
  have hk (p q : ℕ) (hq : q ∈ K p) := Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
  have strict {p q : ℕ} (hkq : q ∈ K p) : q < p := by
    have := (hk p q hkq).one_lt
    have := (mem_filter.mp hkq).2
    omega
  have hs : S.Nonempty :=
    (card_pos.mp (show 0 < E.card by omega)).mono (filter_subset _ _)
  have hn : R.Nonempty := by
    let m := S.max' hs
    refine ⟨m,mem_filter.mpr ⟨max'_mem _ _,fun p hp hmp => ?_⟩⟩
    exact (strict hmp).not_ge (le_max' S p hp)
  have hprod : A / G = ∏ p ∈ R, p :=
    root_eq hk rfl V (fun p => rfl) (fun p hp => (hpr p hp).2.1)
  have hlog : (∑ p ∈ R, L p) ≤ Nat.log 9 (A / G) - 1 := by
    rw [hprod]
    exact source_budget hn (fun p hp => (by decide : 9 ≤ 729).trans (hpr _ (hR hp)).1)
  obtain ⟨u,b,hu,hb,hbu,hbound⟩ : ∃ u b : ℕ → ℕ,
      (∀ p, u p = a p + ∑ q ∈ C p, u q) ∧
      (∀ p, b p = a p + (C p).sup b) ∧ (∀ p, b p ≤ u p) ∧
      ∀ p, ok p → 11*u p - 5*b p ≤ 6*L p := price h1 h2
  have hcf (p : ℕ) (hp : p ∈ D) : f p ∈ C p := by
    obtain ⟨hk',hs'⟩ := mem_inter.mp (hf p hp)
    exact mem_filter.mpr ⟨hk',hgood _ hs'⟩
  have hwb (p : ℕ) (hp : p ∈ S) : w p ≤ b p := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      rw [hw p hp,hb p]
      apply Nat.add_le_add_left
      split
      · next hp' =>
        obtain ⟨hk',hs'⟩ := mem_inter.mp (hf p hp')
        exact (ih _ (strict hk') hs').trans (le_sup (f := b) (hcf p hp'))
      · exact Nat.zero_le _
  have hwS : W ⊆ S := fun q hq => (mem_sdiff.mp (hws hq)).1
  have hwit (q : ℕ) (hq : q ∈ W) :
      ∃ p ∈ S, q ∈ C p ∧ ∃ r ∈ C p, r ∉ W ∧ r ∈ S ∧ w q ≤ w r := by
    obtain ⟨p,hp,hk',hw'⟩ := hdom q hq
    refine ⟨p,hd hp,mem_filter.mpr ⟨hk',hgood _ (hwS hq)⟩,
      f p,hcf p hp,?_,(mem_inter.mp (hf _ hp)).2,hw'⟩
    exact fun h => (mem_sdiff.mp (hws h)).2 (mem_image.mpr ⟨p,hp,rfl⟩)
  have hcov (q : ℕ) (hq : q ∈ S \ R) : ∃ p ∈ S, q ∈ C p := by
    obtain ⟨hqs,hnq⟩ := mem_sdiff.mp hq
    have : ¬ ∀ p ∈ S, q ∉ K p := fun he => hnq (mem_filter.mpr ⟨hqs,he⟩)
    push Not at this
    obtain ⟨p,hp,hk'⟩ := this
    exact ⟨p,hp,mem_filter.mpr ⟨hk',hgood _ hqs⟩⟩
  have hmass := ceiling (fun p _ => hu p) (fun p _ => hb p) hbu hwb hwS hwit R hR hcov
  have hsum := path_estimate (a := a) hs strict (fun p => rfl) hd hi hf hw hws hdom
  have hb' : (∑ p ∈ R, (11*u p - 5*b p)) ≤ 6*(∑ p ∈ R, L p) := by
    rw [mul_sum]
    exact sum_le_sum fun p hp => hbound p (hgood _ (hR hp))
  apply budget_to_goal
  omega

end OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
