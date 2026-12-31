import OMAStatements.S_oeis_a347278
import Mathlib

-- Reduction oeis-a347278.R2 of A347278, strict upward crossings
-- Credit: @dchaplinsky
/-!
How many strict crossings can be lost when exact ties are deleted?
The two analytic estimates H1 and H2 imply only O((log X)^2) integer
points on the graph of the prediction up to X. The proof uses integer
minors, one common linear dependence per piece, and a count of the
exceptional samples. The third input requires frequent oscillation at
the lesser twins without any condition on intervening ties.

Compare @csjune's R1 on the eventual non-equality approach (team note
3110950). Here no non-equality assumption is made. Wolf's numerical
conjecture (arXiv:1107.2809) concerns a different convention.
-/
open OMA.S_oeis_a347278
open Finset
namespace OMA.R_oeis_a347278_R2


/-- A rank test with an arbitrary finite set of rows. A single functional
annihilates all rows when every full minor vanishes. -/
lemma common_relation {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    (v : α → ι → ℝ)
    (h : ∀ a : ι → α, (Matrix.of fun i j => v (a i) j).det = 0) :
    ∃ f : (ι → ℝ) →ₗ[ℝ] ℝ, f ≠ 0 ∧ ∀ x, f (v x) = 0 := by
  classical
  have hp : Submodule.span ℝ (Set.range v) < ⊤ := by
    refine lt_top_iff_ne_top.mpr ?_
    intro hsp
    obtain ⟨κ, a, ha, hs, hl⟩ := exists_linearIndependent' ℝ v
    let _ : Fintype κ := Fintype.ofInjective a ha
    have hc := finrank_span_eq_card hl
    rw [hs, hsp, finrank_top, Module.finrank_pi] at hc
    let e := Fintype.equivOfCardEq hc
    let M : Matrix ι ι ℝ := Matrix.of fun i j => v (a (e i)) j
    have hm : LinearIndependent ℝ M.row := hl.comp e e.injective
    have hu := M.isUnit_iff_isUnit_det.mp (Matrix.linearIndependent_rows_iff_isUnit.mp hm)
    exact hu.ne_zero (h (a ∘ e))
  obtain ⟨f, hf, hk⟩ := (Submodule.span ℝ (Set.range v)).exists_le_ker_of_lt_top hp
  exact ⟨f, hf, fun x => hk (Submodule.subset_span (Set.mem_range_self x))⟩

lemma integer_det {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (N : Matrix ι ι ℤ)
    (he : ∀ i j, M i j = (N i j : ℝ)) (hs : |M.det| < 1) :
    M.det = 0 := by
  have heq : M = (Int.castRingHom ℝ).mapMatrix N := by
    ext i j
    exact he i j
  have hd : M.det = (N.det : ℝ) := by
    rw [heq, ← RingHom.map_det]
    rfl
  rw [hd] at hs ⊢
  have ht : |N.det| < 1 := by exact_mod_cast hs
  rw [Int.abs_lt_one_iff.mp ht, Int.cast_zero]

/-- Every monomial here has degree below d separately in each variable. -/
lemma integer_monomials {d : ℕ} (x : Fin d × Fin d → ℕ) (F : ℕ → ℝ)
    (h : ∀ i, ∃ y : ℕ, F (x i) = (y : ℝ))
    (hs : |(Matrix.of fun (i j : Fin d × Fin d) =>
      (x i : ℝ)^j.1.val * F (x i)^j.2.val).det| < 1) :
    (Matrix.of fun (i j : Fin d × Fin d) =>
      (x i : ℝ)^j.1.val * F (x i)^j.2.val).det = 0 := by
  choose y hy using h
  refine integer_det _ (Matrix.of fun (i j : Fin d × Fin d) =>
    (x i : ℤ)^j.1.val * (y i : ℤ)^j.2.val) ?_ hs
  intro i j
  simp only [Matrix.of_apply, hy]
  push_cast
  rfl

/-- Analytic determinant estimate. Up to 2^n, partition the abscissae
into pieces. On each, every monomial evaluation determinant has absolute
value below one. Only the sum of the matrix sizes needs to be bounded.
No condition of integrality on the ordinate is imposed here. -/
def H1 : Prop :=
  let F : ℕ → ℝ := fun x => hlConstant * li2 x
  ∃ A : ℕ, ∀ n : ℕ, ∃ (k : ℕ) (d : Fin k → ℕ) (c : ℕ → Fin k),
    (∑ i, d i ^ 2) ≤ A * (n+1)^2 ∧
    ∀ i (x : Fin (d i) × Fin (d i) → ℕ),
      (∀ j, 2 < x j ∧ x j ≤ 2^n ∧ c (x j) = i) →
      |(Matrix.of fun (r j : Fin (d i) × Fin (d i)) =>
        (x r : ℝ)^j.1.val * F (x r)^j.2.val).det| < 1

/-- An intersection bound. A nonzero linear functional on the monomial
coordinates represents a nonzero polynomial of bidegree below (d,d).
There is no constraint on the height of its coefficients. -/
def H2 : Prop :=
  let F : ℕ → ℝ := fun x => hlConstant * li2 x
  ∃ B : ℕ, ∀ (d : ℕ) (f : (Fin d × Fin d → ℝ) →ₗ[ℝ] ℝ), f ≠ 0 →
    ∀ S : Finset ℕ, (∀ x ∈ S, 2 < x ∧
      f (fun j => (x : ℝ)^j.1.val * F x ^ j.2.val) = 0) →
      S.card ≤ B * d^2

/-- Quantitative oscillation of the count minus its prediction at the
lesser twins. The two samples may be arbitrarily far apart and any
number of exact ties may lie between them. The intervals are disjoint. -/
def H3 : Prop :=
  let F : ℕ → ℝ := fun x => hlConstant * li2 x
  ∀ M : ℕ, ∃ (n : ℕ) (I : Finset ℕ) (b : ℕ → ℕ),
    M * (n+1)^2 < I.card ∧
    (∀ i ∈ I, i < b i ∧ 2 < lesserTwin i ∧
      2 < lesserTwin (b i) ∧ lesserTwin (b i) ≤ 2^n ∧
      ((i+1 : ℕ) : ℝ) < F (lesserTwin i) ∧
      F (lesserTwin (b i)) < ((b i+1 : ℕ) : ℝ)) ∧
    ∀ i ∈ I, ∀ j ∈ I, i < j → b i ≤ j

/-- A log-squared estimate for all integer graph points, using no primes. -/
theorem lattice_count (h₁ : H1) (h₂ : H2) :
    ∃ K : ℕ, ∀ n : ℕ, ∀ S : Finset ℕ,
      (∀ x ∈ S, 2 < x ∧ x ≤ 2^n ∧ ∃ y : ℕ, hlConstant * li2 x = (y : ℝ)) →
      S.card ≤ K * (n+1)^2 := by
  classical
  let F : ℕ → ℝ := fun x => hlConstant * li2 x
  obtain ⟨A, hA⟩ := h₁
  obtain ⟨B, hB⟩ := h₂
  refine ⟨B*A, ?_⟩
  intro n S hS
  obtain ⟨k, d, c, hd, hc⟩ := hA n
  have hcS : Set.MapsTo c (↑S : Set ℕ) (↑(univ : Finset (Fin k))) :=
    fun _ _ => mem_univ _
  rw [card_eq_sum_card_fiberwise hcS, mul_assoc]
  refine le_trans ?_ (Nat.mul_le_mul_left B hd)
  rw [mul_sum]
  refine sum_le_sum ?_
  intro i _
  let U := S.filter fun x => c x = i
  have hu (x : U) : 2 < x.val ∧ x.val ≤ 2^n ∧ c x.val = i := by
    obtain ⟨hx, hci⟩ := mem_filter.mp x.property
    exact ⟨(hS _ hx).1, (hS _ hx).2.1, hci⟩
  have hy (x : U) : ∃ y : ℕ, F x.val = (y : ℝ) :=
    (hS x.val (mem_filter.mp x.property).1).2.2
  let v : U → Fin (d i) × Fin (d i) → ℝ := fun x j =>
    (x.val : ℝ)^j.1.val * F x.val ^ j.2.val
  have hdet (a : Fin (d i) × Fin (d i) → U) :
      (Matrix.of fun r j => v (a r) j).det = 0 :=
    integer_monomials (fun r => (a r).val) F (fun r => hy (a r))
      (hc i (fun r => (a r).val) (fun r => hu (a r)))
  obtain ⟨f, hf, hz⟩ := common_relation v hdet
  exact hB (d i) f hf U fun x hx => ⟨(hu ⟨x,hx⟩).1, hz ⟨x,hx⟩⟩

lemma li2_pos {x : ℕ} (h : 2 < x) : 0 < li2 x := by
  have hx : (2:ℝ) < x := by exact_mod_cast h
  have hl (t : ℝ) (ht : t ∈ Set.Icc (2:ℝ) x) : 0 < Real.log t :=
    Real.log_pos (lt_of_lt_of_le (by norm_num) ht.1)
  unfold li2
  refine intervalIntegral.integral_pos hx ?_ ?_ ?_
  · refine continuousOn_const.div (ContinuousOn.pow ?_ 2) ?_
    · exact Real.continuousOn_log.mono
        (fun t ht => show t ≠ 0 from ne_of_gt (lt_of_lt_of_le (by norm_num) ht.1))
    · exact fun t ht => pow_ne_zero 2 (hl t ht).ne'
  · intro t _
    positivity
  · exact ⟨x, ⟨hx.le, le_rfl⟩, one_div_pos.mpr
      (sq_pos_of_pos (hl x ⟨hx.le, le_rfl⟩))⟩

lemma sample_signs {i : ℕ} (hi : 2 < lesserTwin i) :
    (dev i < 0 ↔ ((i+1 : ℕ) : ℝ) < hlConstant * li2 (lesserTwin i)) ∧
    (0 < dev i ↔ hlConstant * li2 (lesserTwin i) < ((i+1 : ℕ) : ℝ)) ∧
    (dev i = 0 ↔ hlConstant * li2 (lesserTwin i) = ((i+1 : ℕ) : ℝ)) := by
  have h := li2_pos hi
  unfold dev
  exact ⟨sub_neg.trans (div_lt_iff₀ h), sub_pos.trans (lt_div_iff₀ h),
    sub_eq_zero.trans ((div_eq_iff h.ne').trans eq_comm)⟩

lemma twin_order {i j : ℕ} (hij : i < j) (hj : 2 < lesserTwin j) :
    lesserTwin i < lesserTwin j := by
  have hn : lesserTwin j ≠ 0 := by omega
  unfold lesserTwin at *
  exact Nat.nth_lt_nth' hij (Nat.lt_card_toFinset_of_nth_ne_zero hn)

lemma twin_interval {a b k : ℕ} (ha : 2 < lesserTwin a) (hb : 2 < lesserTwin b)
    (hak : a ≤ k) (hkb : k ≤ b) :
    2 < lesserTwin k ∧ lesserTwin k ≤ lesserTwin b := by
  have hn : lesserTwin k ≠ 0 := by
    unfold lesserTwin at *
    exact Nat.nth_ne_zero_anti (fun h => Nat.not_prime_zero h.1) hkb (by omega)
  have hlo : lesserTwin a ≤ lesserTwin k := by
    rcases hak.eq_or_lt with rfl | hk
    · exact le_rfl
    · exact (Nat.nth_lt_nth' hk (Nat.lt_card_toFinset_of_nth_ne_zero hn)).le
  refine ⟨ha.trans_le hlo, ?_⟩
  rcases hkb.eq_or_lt with rfl | hk
  · exact le_rfl
  · exact (twin_order hk hb).le

/-- First weak upward step between strictly opposite signs. -/
lemma first_weak (f : ℕ → ℝ) {a b : ℕ} (hab : a < b)
    (ha : f a < 0) (hb : 0 < f b) :
    ∃ r, a ≤ r ∧ r < b ∧ f r < 0 ∧ 0 ≤ f (r+1) := by
  classical
  have hex : ∃ t, a ≤ t ∧ 0 ≤ f t := ⟨b, hab.le, hb.le⟩
  let t := Nat.find hex
  have ht : a ≤ t ∧ 0 ≤ f t := Nat.find_spec hex
  have htb : t ≤ b := Nat.find_min' hex ⟨hab.le, hb.le⟩
  have hne : t ≠ a := by
    intro he
    exact ha.not_ge (he ▸ ht.2)
  have hat : a < t := lt_of_le_of_ne ht.1 (Ne.symm hne)
  refine ⟨t-1, by omega, by omega, ?_, ?_⟩
  · by_contra! h
    have hu : t ≤ t-1 := Nat.find_min' hex ⟨by omega, h⟩
    omega
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ t)]
    exact ht.2

/-- Select different weak steps for disjoint excursions. -/
lemma disjoint_samples (f : ℕ → ℝ) (I : Finset ℕ) (b : ℕ → ℕ)
    (hs : ∀ i ∈ I, i < b i ∧ f i < 0 ∧ 0 < f (b i))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i < j → b i ≤ j) :
    ∃ R : Finset ℕ, R.card = I.card ∧
      ∀ r ∈ R, (f r < 0 ∧ 0 ≤ f (r+1)) ∧ ∃ i ∈ I, i ≤ r ∧ r < b i := by
  classical
  have he (i : ℕ) (hi : i ∈ I) :=
    first_weak f (hs i hi).1 (hs i hi).2.1 (hs i hi).2.2
  choose! g hg using he
  have hinj : Set.InjOn g ↑I := by
    intro i hi j hj heq
    have hgi := hg i hi
    have hgj := hg j hj
    rcases lt_trichotomy i j with hij | hij | hij
    · have h := hd i hi j hj hij
      omega
    · exact hij
    · have h := hd j hj i hi hij
      omega
  refine ⟨I.image g, card_image_iff.mpr hinj, ?_⟩
  intro r hr
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hr
  exact ⟨(hg i hi).2.2, i, hi, (hg i hi).1, (hg i hi).2.1⟩

/-- Weak steps lost to exact equality are bounded by the contact estimate. -/
lemma remove_contacts (n K : ℕ) (R : Finset ℕ)
    (hr : ∀ r ∈ R, dev r < 0 ∧ 0 ≤ dev (r+1) ∧
      2 < lesserTwin (r+1) ∧ lesserTwin (r+1) ≤ 2^n)
    (hK : ∀ S : Finset ℕ,
      (∀ x ∈ S, 2 < x ∧ x ≤ 2^n ∧ ∃ y : ℕ, hlConstant * li2 x = (y : ℝ)) →
      S.card ≤ K * (n+1)^2) :
    ∃ U : Finset ℕ, (∀ r ∈ U, dev r < 0 ∧ 0 < dev (r+1) ∧ lesserTwin (r+1) ≤ 2^n) ∧
      R.card ≤ U.card + K * (n+1)^2 := by
  classical
  let P := fun r => 0 < dev (r+1)
  let Z := R.filter (fun r => ¬ P r)
  let p := fun r => lesserTwin (r+1)
  have hz (r : ℕ) (h : r ∈ Z) : 2 < p r ∧ p r ≤ 2^n ∧ dev (r+1) = 0 := by
    obtain ⟨hrR, hn⟩ := mem_filter.mp h
    obtain ⟨_, hw, hl, hu⟩ := hr r hrR
    exact ⟨hl, hu, le_antisymm (not_lt.mp hn) hw⟩
  have hp : Set.InjOn p ↑Z := by
    intro i hi j hj he
    rcases lt_trichotomy i j with hij | hij | hij
    · exact False.elim ((twin_order (Nat.succ_lt_succ hij) (hz j hj).1).ne he)
    · exact hij
    · exact False.elim ((twin_order (Nat.succ_lt_succ hij) (hz i hi).1).ne he.symm)
  have hZ : (Z.image p).card ≤ K * (n+1)^2 := by
    apply hK
    intro x hx
    obtain ⟨r, hrZ, rfl⟩ := mem_image.mp hx
    obtain ⟨hl, hu, he⟩ := hz r hrZ
    exact ⟨hl, hu, (r+1)+1, (sample_signs hl).2.2.mp he⟩
  rw [card_image_iff.mpr hp] at hZ
  refine ⟨R.filter P, ?_, ?_⟩
  · intro r hrU
    obtain ⟨hrR, hpos⟩ := mem_filter.mp hrU
    exact ⟨(hr r hrR).1, hpos, (hr r hrR).2.2.2⟩
  · exact (card_filter_add_card_filter_not (s := R) P).symm.le.trans
      (Nat.add_le_add_left hZ _)

/-- A quantitative comparison. Arbitrarily large multiples of the
log-square scale still occur when ties are forbidden. -/
theorem strict_count (h₁ : H1) (h₂ : H2) (h₃ : H3) :
    ∀ M : ℕ, ∃ (n : ℕ) (U : Finset ℕ),
      M * (n+1)^2 < U.card ∧
        ∀ r ∈ U, dev r < 0 ∧ 0 < dev (r+1) ∧ lesserTwin (r+1) ≤ 2^n := by
  obtain ⟨K, hK⟩ := lattice_count h₁ h₂
  intro M
  obtain ⟨n, I, b, hsize, hs, hd⟩ := h₃ (M+K)
  have he (i : ℕ) (hi : i ∈ I) : i < b i ∧ dev i < 0 ∧ 0 < dev (b i) := by
    obtain ⟨hlt, ha, hb, _, hneg, hpos⟩ := hs i hi
    exact ⟨hlt, (sample_signs ha).1.mpr hneg, (sample_signs hb).2.1.mpr hpos⟩
  obtain ⟨R, hR, hweak⟩ := disjoint_samples dev I b he hd
  have hr (r : ℕ) (hrR : r ∈ R) : dev r < 0 ∧ 0 ≤ dev (r+1) ∧
      2 < lesserTwin (r+1) ∧ lesserTwin (r+1) ≤ 2^n := by
    obtain ⟨⟨hl, hw⟩, i, hi, hir, hrb⟩ := hweak r hrR
    obtain ⟨_, ha, hb, hu, _⟩ := hs i hi
    obtain ⟨hlo, hup⟩ := twin_interval (k := r+1) ha hb (by omega) hrb
    exact ⟨hl, hw, hlo, hup.trans hu⟩
  obtain ⟨U, hU, hbound⟩ := remove_contacts n K R hr (hK n)
  refine ⟨n, U, ?_, hU⟩
  rw [add_mul] at hsize
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a347278.main := by
  intro h₁ h₂ h₃ hfin
  obtain ⟨n, U, hu, hsub⟩ := strict_count h₁ h₂ h₃ hfin.toFinset.card
  have hle : U.card ≤ hfin.toFinset.card := by
    apply card_le_card
    intro r hr
    exact hfin.mem_toFinset.mpr ⟨(hsub r hr).1, (hsub r hr).2.1⟩
  exact (not_lt_of_ge hle) (lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) hu)

end OMA.R_oeis_a347278_R2

