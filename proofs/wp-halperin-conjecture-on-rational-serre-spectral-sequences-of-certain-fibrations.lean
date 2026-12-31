import OMAStatements.S_wp_halperin_conjecture_on_rational_serre_spectral_sequences_of_certain_fibrations
import Mathlib

noncomputable section

open RingTheory.Sequence MvPolynomial

-- 主证明采用 Guorui Ma, arXiv:2612.21004, §3 的大素数特征方法。
-- 在参数曲线的整闭化上，用冒号理想和平方零扩张处理分歧。
namespace Halperin

set_option maxHeartbeats 800000 in
private theorem dim_bound {R : Type*} [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] [Module.Finite R M] (rs : List R) (h : IsRegular M rs) :
    Module.supportDim R (M ⧸ (Ideal.ofList rs • ⊤ : Submodule R M)) + rs.length ≤
      Module.supportDim R M := by
  induction rs generalizing M with
  | nil =>
    rw [Ideal.ofList_nil, Submodule.bot_smul]
    simpa using (Module.supportDim_eq_of_equiv (Submodule.quotEquivOfEqBot
      (⊥ : Submodule R M) rfl)).le
  | cons x rs ih =>
    obtain ⟨hx, ht⟩ := (isRegular_cons_iff M _ _).mp h
    rw [Module.supportDim_eq_of_equiv
      (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M x rs),
      List.length_cons, Nat.cast_add, Nat.cast_one, ← add_assoc]
    exact (add_le_add_left (ih _ ht) 1).trans
      (Module.supportDim_quotSMulTop_succ_le_of_notMem_minimalPrimes
        (fun _ ↦ hx.notMem_of_mem_minimalPrimes))

set_option maxHeartbeats 800000 in
private theorem quotient_finite {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℚ)
    (h : IsRegular (MvPolynomial (Fin n) ℚ) (List.ofFn f)) :
    Module.Finite ℚ (MvPolynomial (Fin n) ℚ ⧸ Ideal.ofList (List.ofFn f)) := by
  have H := dim_bound _ _ h
  rw [show Ideal.ofList (List.ofFn f) • (⊤ : Ideal (MvPolynomial (Fin n) ℚ)) =
    Ideal.ofList (List.ofFn f) by simp,
    Module.supportDim_quotient_eq_ringKrullDim, Module.supportDim_self_eq_ringKrullDim,
    List.length_ofFn, MvPolynomial.ringKrullDim_of_isNoetherianRing,
    Nat.card_eq_fintype_card, Fintype.card_fin, ringKrullDim_eq_zero_of_field] at H
  rw [Module.finite_iff_krullDimLE_zero, Ring.krullDimLE_iff, Nat.cast_zero]
  generalize ringKrullDim (MvPolynomial (Fin n) ℚ ⧸ Ideal.ofList (List.ofFn f)) = d at H ⊢
  cases d with
  | bot => exact bot_le
  | coe a =>
    norm_cast at H ⊢
    exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top n)).mp H

set_option maxHeartbeats 800000 in
private theorem chain {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℚ))
    (D : Derivation ℚ (MvPolynomial (Fin n) ℚ ⧸ I) (MvPolynomial (Fin n) ℚ ⧸ I))
    (p : MvPolynomial (Fin n) ℚ) :
    D (Ideal.Quotient.mk I p) =
      ∑ i, Ideal.Quotient.mk I (pderiv i p) * D (Ideal.Quotient.mk I (X i)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show Ideal.Quotient.mk I (C a) = algebraMap ℚ _ a from rfl, D.map_algebraMap]
    simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, D.leibniz, hp, smul_eq_mul, pderiv_mul, map_add, add_mul,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    simp [pderiv_X, Pi.single_apply, apply_ite, mul_left_comm, add_comm]
    exact Finset.mul_sum _ _ _

open MvPolynomial

section
variable {ι : Type} {k : Type} [Field k] {w : ι → ℕ}

theorem proj_mul {a : (MvPolynomial ι k)} {d : ℕ} (ha : IsWeightedHomogeneous w a d) (b : (MvPolynomial ι k)) (j : ℕ) :
    weightedHomogeneousComponent w j (a*b) = if d ≤ j then a * weightedHomogeneousComponent w (j-d) b else 0 := by
  letI := MvPolynomial.weightedGradedAlgebra k w
  have e := DirectSum.coe_decompose_mul_of_left_mem (weightedHomogeneousSubmodule k w)
    (a := a) (b := b) j ((mem_weightedHomogeneousSubmodule ..).mpr ha)
  simp only [← weightedDecomposition.decompose'_apply k w]
  exact e

def Gr (w : ι → ℕ) (I : Ideal (MvPolynomial ι k)) := ∀ x ∈ I, ∀ m, weightedHomogeneousComponent w m x ∈ I

theorem gr_bot : Gr w (⊥ : Ideal (MvPolynomial ι k)) := by
  simp [Gr]

def plus {R : Type} [CommRing R] (I : Ideal R) (a : R) := I ⊔ Ideal.span {a}

set_option maxHeartbeats 800000 in
theorem plus_mem {R : Type} [CommRing R] {I : Ideal R} {a x : R} :
    x ∈ plus I a ↔ ∃ b, x - a*b ∈ I := by
  rw [plus, Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hz
    exact ⟨b, by simpa using hy⟩
  · rintro ⟨b,hb⟩
    exact ⟨_,hb,_,Ideal.mem_span_singleton.mpr (dvd_mul_right a b),sub_add_cancel ..⟩

theorem incl {R : Type} [CommRing R] (I : Ideal R) (a : R) : I ≤ plus I a := le_sup_left
theorem in_plus {R : Type} [CommRing R] (I : Ideal R) (a : R) : a ∈ plus I a :=
  (show Ideal.span {a} ≤ plus I a from le_sup_right) (Ideal.subset_span (Set.mem_singleton a))

set_option maxHeartbeats 800000 in
theorem gr_plus {I : Ideal (MvPolynomial ι k)} {a : (MvPolynomial ι k)} {d : ℕ} (hi : Gr w I) (ha : IsWeightedHomogeneous w a d) :
    Gr w (plus I a) := by
  intro x hx j
  obtain ⟨b,hb⟩ := plus_mem.mp hx
  have e := hi _ hb j
  rw [map_sub,proj_mul ha] at e
  split at e
  · exact plus_mem.mpr ⟨_,e⟩
  · rw [sub_zero] at e
    exact incl I a e

theorem var_low {a : (MvPolynomial ι k)} {d : ℕ} (ha : IsWeightedHomogeneous w a d) {i : ι} (h : d < w i) :
    i ∉ a.vars := by
  classical
  intro hi
  obtain ⟨m,hm,hi'⟩ := (mem_vars_iff_mem_support i).mp hi
  exact h.not_ge ((Finsupp.le_weight_of_ne_zero' w (Finsupp.mem_support_iff.mp hi')).trans
    (ha (mem_support_iff.mp hm)).le)

theorem gr_all {I : Ideal (MvPolynomial ι k)} {x : (MvPolynomial ι k)} (h : ∀ m, weightedHomogeneousComponent w m x ∈ I) : x ∈ I := by
  rw [← sum_weightedHomogeneousComponent w x, finsum_eq_sum _ (weightedHomogeneousComponent_finsupp x)]
  exact I.sum_mem fun j _ => h j

def Reg {R : Type} [CommRing R] (I : Ideal R) (a : R) := ∀ x, a*x ∈ I → x ∈ I

set_option maxHeartbeats 800000 in
theorem swap_reg {I : Ideal (MvPolynomial ι k)} {a b : (MvPolynomial ι k)} {d e : ℕ} (hi : Gr w I)
    (ha : IsWeightedHomogeneous w a d) (hd : 0 < d) (hb : IsWeightedHomogeneous w b e)
    (h1 : Reg I a) (h2 : Reg (plus I a) b) : Reg I b ∧ Reg (plus I b) a := by
  constructor
  · intro x hx
    apply gr_all (w := w)
    intro m
    have ht : ∀ j, ∀ v : (MvPolynomial ι k), IsWeightedHomogeneous w v j → b*v ∈ I → v ∈ I := by
      intro j
      induction j using Nat.strong_induction_on with
      | h j ih =>
        intro v hv hvb
        obtain ⟨y,hy⟩ := plus_mem.mp (h2 _ (incl I a hvb))
        have hj := hi _ hy j
        rw [map_sub,hv.weightedHomogeneousComponent_same,proj_mul ha] at hj
        split at hj
        · rename_i hl
          apply (I.sub_mem_iff_left _).mp hj
          apply I.mul_mem_left
          apply ih (j-d) (by omega) _ (weightedHomogeneousComponent_isWeightedHomogeneous ..)
          apply h1
          convert I.sub_mem hvb (I.mul_mem_left b hj) using 1
          ring
        · simpa using hj
    apply ht _ _ (weightedHomogeneousComponent_isWeightedHomogeneous ..)
    have he := hi _ hx (e+m)
    simpa [proj_mul hb] using he
  · intro x hx
    obtain ⟨y,hy⟩ := plus_mem.mp hx
    obtain ⟨z,hz⟩ := plus_mem.mp (h2 y (plus_mem.mpr ⟨x, by simpa [neg_sub] using I.neg_mem hy⟩))
    refine plus_mem.mpr ⟨z,h1 _ ?_⟩
    convert I.add_mem hy (I.mul_mem_left b hz) using 1
    ring

end

section RegList
variable {R : Type} [CommRing R]
def Seq (I : Ideal R) : List R → Prop
  | [] => True
  | x::xs => Reg I x ∧ Seq (plus I x) xs

def addAll (I : Ideal R) (xs : List R) := I ⊔ Ideal.ofList xs

@[simp] theorem add_nil (I : Ideal R) : addAll I [] = I := by simp [addAll]

theorem add_cons (I : Ideal R) (x : R) (l : List R) :
    addAll I (x::l) = addAll (plus I x) l := by
  simp [addAll,plus,Ideal.ofList_cons,sup_assoc]

theorem plus_swap (I : Ideal R) (a b : R) : plus (plus I a) b = plus (plus I b) a := by
  simp [plus,sup_right_comm]

theorem plus_add (I : Ideal R) (a : R) (l : List R) :
    plus (addAll I l) a = addAll (plus I a) l := by
  simp [plus,addAll,sup_right_comm]

theorem seq_append (I : Ideal R) (l m : List R) :
    Seq I (l++m) ↔ Seq I l ∧ Seq (addAll I l) m := by
  induction l generalizing I with
  | nil => simp [Seq]
  | cons a l ih => simp [Seq,ih,add_cons,and_assoc]

set_option maxHeartbeats 800000 in
theorem seq_of_reg {l : List R} (hl : IsRegular R l) : Seq ⊥ l := by
  suffices ∀ (a b : List R), l = a ++ b → Seq (Ideal.ofList a) b by
    simpa using this [] l rfl
  intro a b
  induction b generalizing a with
  | nil => simp [Seq]
  | cons x b ih =>
    intro e
    constructor
    · subst l
      have ht := hl.regular_mod_prev a.length (by simp)
      rw [List.take_left, List.getElem_append_right (by omega)] at ht
      simp only [Nat.sub_self, List.getElem_cons_zero] at ht
      rw [show Ideal.ofList a • (⊤ : Ideal R) = Ideal.ofList a by simp] at ht
      intro y hy
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      apply ht
      dsimp only
      rw [smul_zero,Algebra.smul_def]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hy
    · simpa [plus,Ideal.ofList_append,Ideal.ofList_singleton] using
        ih (a ++ [x]) (by simp [e])

theorem reg_pow {I : Ideal R} {a : R} (h : Reg I a) (n : ℕ) : Reg I (a^n) := by
  induction n with
  | zero => simp [Reg]
  | succ n ih =>
    intro x hx
    rw [pow_succ',mul_assoc] at hx
    exact ih x (h _ hx)

set_option maxHeartbeats 800000 in
theorem thicken {I : Ideal R} {a b : R} (ha : Reg I a) (hb : Reg (plus I a) b)
    (n : ℕ) : Reg (plus I (a^n)) b := by
  induction n with
  | zero => simp [Reg,plus]
  | succ n ih =>
    intro x hx
    obtain ⟨y,hy⟩ := plus_mem.mp hx
    rw [pow_succ',mul_assoc] at hy
    obtain ⟨z,hz⟩ := plus_mem.mp (hb x (plus_mem.mpr ⟨_,hy⟩))
    have h' : b*z-a^n*y ∈ I := by
      apply ha
      convert I.sub_mem hy (I.mul_mem_left b hz) using 1
      ring
    obtain ⟨t,ht⟩ := plus_mem.mp (ih z (plus_mem.mpr ⟨y,h'⟩))
    refine plus_mem.mpr ⟨t,?_⟩
    convert I.add_mem hz (I.mul_mem_left a ht) using 1
    ring

end RegList

section Sorting
variable {ι k : Type} [Field k] {w : ι → ℕ}
def Pos (w : ι → ℕ) (a : (MvPolynomial ι k)) := ∃ d : ℕ, 0 < d ∧ a.IsWeightedHomogeneous w d

set_option maxHeartbeats 800000 in
theorem perm_seq {I : Ideal (MvPolynomial ι k)} {a b : List (MvPolynomial ι k)} (h : a.Perm b) (hg : Gr w I)
    (hp : ∀ x ∈ a, Pos w x) (hr : Seq I a) : Seq I b := by
  induction h generalizing I with
  | nil => exact hr
  | cons x h ih =>
    obtain ⟨d,hd,hh⟩ := hp x (by simp)
    exact ⟨hr.1, ih (gr_plus hg hh) (fun y hy => hp _ (List.mem_cons_of_mem _ hy)) hr.2⟩
  | swap x y l =>
    obtain ⟨d,hd,hh⟩ := hp y (by simp)
    obtain ⟨e,_,he⟩ := hp x (by simp)
    obtain ⟨h1,h2⟩ := swap_reg hg hh hd he hr.1 hr.2.1
    refine ⟨h1,h2,?_⟩
    rw [plus_swap]
    exact hr.2.2
  | trans h _ ih jh => exact jh hg (fun x hx => hp x (h.mem_iff.mpr hx)) (ih hg hp hr)

set_option maxHeartbeats 800000 in
theorem power_seq {I : Ideal (MvPolynomial ι k)} {l : List (MvPolynomial ι k)} {a : (MvPolynomial ι k)}
    (hg : Gr w I) (hp : ∀ x ∈ a::l, Pos w x) (hr : Seq I (a::l)) (q : ℕ) :
    Seq (plus I (a^q)) l := by
  induction l generalizing I with
  | nil => trivial
  | cons b l ih =>
    refine ⟨thicken hr.1 hr.2.1 q,?_⟩
    obtain ⟨d,_,hh⟩ := hp b (by simp)
    rw [plus_swap]
    exact ih (gr_plus hg hh) (fun x hx => hp x (by simp at hx ⊢; tauto))
      (perm_seq (List.Perm.swap b a l) hg hp hr).2

set_option maxHeartbeats 800000 in
theorem powers_seq {I : Ideal (MvPolynomial ι k)} {l : List (MvPolynomial ι k)}
    (hg : Gr w I) (hp : ∀ x ∈ l, Pos w x) (hr : Seq I l) {q : ℕ} (hq : 0 < q) :
    Seq I (l.map (· ^ q)) := by
  induction l generalizing I with
  | nil => trivial
  | cons a l ih =>
    obtain ⟨d,hd,hh⟩ := hp a (by simp)
    exact ⟨reg_pow hr.1 q, ih (gr_plus hg (hh.pow q))
      (fun x hx => hp x (List.mem_cons_of_mem _ hx)) (power_seq hg hp hr q)⟩
end Sorting

section Rad
variable {ι k : Type} [Field k]

def Absent (I : Ideal (MvPolynomial ι k)) (i : ι) :=
  ∀ {B : Type} [CommRing B] (f g : (MvPolynomial ι k) →+* B), f.comp C = g.comp C →
    (∀ j, j ≠ i → f (X j) = g (X j)) → (∀ x ∈ I, g x = 0) → ∀ x ∈ I, f x = 0

theorem absent_plus {I : Ideal (MvPolynomial ι k)} {i : ι} (h : Absent I i) {a : (MvPolynomial ι k)} (ha : i ∉ a.vars) :
    Absent (plus I a) i := by
  intro B _ f g hC hX hg x hx
  obtain ⟨y,hy⟩ := plus_mem.mp hx
  have ht := h f g hC hX (fun z hz => hg z (incl _ _ hz)) _ hy
  have he : f a = g a :=
    hom_congr_vars hC (fun j hj _ => hX j (by rintro rfl; contradiction)) rfl
  simpa [he,hg a (in_plus I a)] using ht

set_option maxHeartbeats 800000 in
theorem absent_rad {I : Ideal (MvPolynomial ι k)} {i : ι} (h : Absent I i) {a : (MvPolynomial ι k)} (ha : a ∈ I.radical) :
    pderiv i a ∈ I.radical := by
  classical
  let π := Ideal.Quotient.mk I
  let g := Polynomial.C.comp π
  let f : (MvPolynomial ι k) →+* Polynomial ((MvPolynomial ι k) ⧸ I) :=
    eval₂Hom (g.comp C) (fun j => g (X j) + if j = i then Polynomial.X else 0)
  have hc (x : k) : f (C x) = Polynomial.C (π (C x)) := by simp [f,g]
  have hx (j : ι) : f (X j) = g (X j) + if j = i then Polynomial.X else 0 := by simp [f]
  have he : ∀ x ∈ I, f x = 0 := by
    refine h (B := Polynomial ((MvPolynomial ι k) ⧸ I)) f g (RingHom.ext hc) (fun j hj => by simp [hx,hj]) ?_
    intro x hm
    simp [g,show π x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hm]
  have hf (x : (MvPolynomial ι k)) : (f x).coeff 0 = π x ∧ (f x).coeff 1 = π (pderiv i x) := by
    induction x using MvPolynomial.induction_on with
    | C x => simp [hc]
    | add x y h₁ h₂ => simp [h₁,h₂]
    | mul_X x j h₁ =>
      by_cases hj : j = i
      · subst j
        simp [hx,g,mul_add,h₁,Polynomial.coeff_mul_X,add_comm,mul_comm]
      · simp [hx,g,hj,h₁,pderiv_X_of_ne hj,mul_comm]
  obtain ⟨n,hn⟩ := ha
  have hn' : IsNilpotent (f a) := ⟨n,by rw [← map_pow]; exact he _ hn⟩
  obtain ⟨m,hm⟩ := Polynomial.isNilpotent_iff.mp hn' 1
  rw [(hf a).2, ← map_pow] at hm
  exact ⟨m,Ideal.Quotient.eq_zero_iff_mem.mp hm⟩

theorem nil_limit [Finite ι] (I : Ideal (MvPolynomial ι k)) :
    ∃ n : ℕ, ∀ q ≥ n, ∀ x ∈ I.radical, x ^ q ∈ I := by
  obtain ⟨n,hn⟩ := I.exists_radical_pow_le_of_fg (IsNoetherian.noetherian I.radical)
  exact ⟨n, fun q hq x hx => hn ((Ideal.pow_le_pow_right hq) (Ideal.pow_mem_pow hx q))⟩

end Rad

section Deg
variable {ι k : Type} [Field k] {w : ι → ℕ}

def Drop (w : ι → ℕ) (r d : ℕ) (x : (MvPolynomial ι k)) :=
  x = 0 ∨ r ≤ d ∧ IsWeightedHomogeneous w x (d-r)

theorem drop_proj {x : (MvPolynomial ι k)} {d r : ℕ} (h : Drop w r d x) : weightedHomogeneousComponent w (d-r) x = x := by
  rcases h with h|⟨_,h⟩
  · simp [h]
  exact h.weightedHomogeneousComponent_same

set_option maxHeartbeats 800000 in
theorem drop_div {x a : (MvPolynomial ι k)} {d r e : ℕ} {I : Ideal (MvPolynomial ι k)} (hg : Gr w I)
    (hx : Drop w r d x) (ha : IsWeightedHomogeneous w a e) (hm : x ∈ plus I a) :
    ∃ y, Drop w (r+e) d y ∧ x-a*y ∈ I := by
  obtain ⟨y,hy⟩ := plus_mem.mp hm
  have h := hg _ hy (d-r)
  rw [map_sub,drop_proj hx,proj_mul ha] at h
  by_cases hz : x = 0
  · exact ⟨0,Or.inl rfl,by simp [hz]⟩
  have hr := (hx.resolve_left hz).1
  split at h
  · refine ⟨_,Or.inr ⟨by omega,?_⟩,h⟩
    rw [← Nat.sub_sub]
    exact weightedHomogeneousComponent_isWeightedHomogeneous ..
  · exact ⟨0,Or.inl rfl,by simpa using h⟩

def pair [Fintype ι] (q : ℕ) (u : ι → (MvPolynomial ι k)) (a : (MvPolynomial ι k)) := ∑ i, (pderiv i a)^q * u i

set_option maxHeartbeats 800000 in
theorem drop_pair [Fintype ι] {u : ι → (MvPolynomial ι k)} {q r : ℕ} (hu : ∀ i, Drop w r (q*w i) (u i))
    {a : (MvPolynomial ι k)} {d : ℕ} (ha : IsWeightedHomogeneous w a d) : Drop w r (q*d) (pair q u a) := by
  have h (i : ι) : Drop w r (q*d) ((pderiv i a)^q * u i) := by
    by_cases hi : w i ≤ d
    · rcases hu i with h|⟨hr,h⟩
      · exact Or.inl (by rw [h,mul_zero])
      have hd := Nat.mul_le_mul_left q hi
      refine Or.inr ⟨by omega,?_⟩
      have h' := ((ha.pderiv (i := i) (Nat.sub_add_cancel hi)).pow q).mul h
      rw [smul_eq_mul,Nat.mul_sub] at h'
      rw [show q*d - q*w i + (q*w i - r) = q*d-r by omega] at h'
      exact h'
    · rcases q with _ | q
      · simpa using hu i
      · left
        simp [pderiv_eq_zero_of_notMem_vars (var_low ha (lt_of_not_ge hi))]
  by_cases hr : r ≤ q*d
  · refine Or.inr ⟨hr,IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_⟩
    rcases h i with h|⟨_,h⟩
    · rw [h]; exact isWeightedHomogeneous_zero ..
    exact h
  · exact Or.inl (Finset.sum_eq_zero fun i _ => (h i).resolve_right (fun h => hr h.1))

end Deg

section desc
variable {ι k : Type} [Field k] {w : ι → ℕ}
variable {I : Ideal (MvPolynomial ι k)} {l : List (MvPolynomial ι k)} {a : MvPolynomial ι k} {q d : ℕ}

theorem gr_add (hg : Gr w I) (hp : ∀ x ∈ l, Pos w x) : Gr w (addAll I l) := by
  induction l generalizing I with
  | nil => simpa
  | cons a l ih =>
    rw [add_cons]
    obtain ⟨_,_,ha⟩ := hp a (by simp)
    exact ih (gr_plus hg ha) fun x hx => hp x (List.mem_cons_of_mem _ hx)

set_option maxHeartbeats 800000 in
theorem low_proj {j : ℕ} {x : (MvPolynomial ι k)} (hg : Gr w I) (hp : ∀ z ∈ l, ∃ e, j < e ∧ IsWeightedHomogeneous w z e)
    (hx : x ∈ addAll I l) : weightedHomogeneousComponent w j x ∈ I := by
  induction l generalizing I with
  | nil => apply hg x (by simpa using hx)
  | cons a l ih =>
    rw [add_cons] at hx
    obtain ⟨e,he,ha⟩ := hp a (by simp)
    obtain ⟨y,hy⟩ := plus_mem.mp (ih (gr_plus hg ha)
      (fun z hz => hp _ (List.mem_cons_of_mem _ hz)) hx)
    have h := hg _ hy j
    rw [map_sub, (weightedHomogeneousComponent_isWeightedHomogeneous ..).weightedHomogeneousComponent_same,
      proj_mul ha, if_neg he.not_ge,sub_zero] at h
    exact h

set_option maxHeartbeats 800000 in
theorem low_drop {r j : ℕ} {x : (MvPolynomial ι k)} (hg : Gr w I) (hp : ∀ z ∈ l, ∃ e, j ≤ e ∧ IsWeightedHomogeneous w z e)
    (hr : 0 < r) (hx : Drop w r j x) (hm : x ∈ addAll I l) : x ∈ I := by
  rcases hx with h|⟨h,hx⟩
  · simp [h]
  have h' : ∀ z ∈ l, ∃ e, j-r < e ∧ IsWeightedHomogeneous w z e := by
    intro z hz
    obtain ⟨e,he,he'⟩ := hp _ hz
    exact ⟨e,by omega,he'⟩
  simpa [hx.weightedHomogeneousComponent_same] using low_proj hg h' hm

set_option maxHeartbeats 800000 in
theorem reg_tail (hg : Gr w I) (hp : ∀ x ∈ a::l, Pos w x)
    (hs : Seq I (a::l)) (hq : 0 < q) : Reg (addAll I (l.map (· ^ q))) a := by
  have h := powers_seq hg (l := l ++ [a])
    (fun x hx => hp x (by simpa [or_comm] using hx))
    (perm_seq (show (a::l).Perm (l++[a]) by rw [← List.singleton_append]; exact List.perm_append_comm) hg hp hs) hq
  rw [List.map_append,List.map_singleton,seq_append] at h
  have h' : Reg (addAll I (l.map (· ^ q))) (a^q) := h.2.1
  intro x hx
  apply h'
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  rw [pow_succ,mul_assoc]
  exact Ideal.mul_mem_left _ _ hx

theorem reg_cancel {R : Type} [CommRing R] {K : Ideal R} {b x : R} {n : ℕ}
    (hb : Reg K b) (hn : n < q) (hx : b^n*x ∈ plus K (b^q)) : x ∈ plus K b := by
  obtain ⟨y,hy⟩ := plus_mem.mp hx
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hn
  rw [hm, Nat.succ_eq_add_one, add_assoc,pow_add,pow_add,pow_one,mul_assoc,mul_assoc,
    ← mul_sub] at hy
  exact plus_mem.mpr ⟨_,reg_pow hb n _ hy⟩

variable [Fintype ι] {v u : ι → MvPolynomial ι k}
theorem pair_sub {K : Ideal (MvPolynomial ι k)} {c : (MvPolynomial ι k)}
    (h : ∀ i, (pderiv i a)^q * (v i - c*u i) ∈ K) :
    pair q v a - c * pair q u a ∈ K := by
  rw [pair,pair,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply K.sum_mem
  intro i _
  convert h i using 1
  ring

set_option maxHeartbeats 800000 in
theorem extract {K : Ideal (MvPolynomial ι k)} (hq : 0 < q) (hg : Gr w K) (ha : IsWeightedHomogeneous w a d)
    {r : ℕ} (hv : ∀ i, Drop w r (q*w i) (v i))
    (hn : ∃ i, v i ∉ plus K (a^q)) :
    ∃ n < q, ∃ u : ι → (MvPolynomial ι k), (∀ i, Drop w (r+n*d) (q*w i) (u i)) ∧
      (∀ i, v i - a^n*u i ∈ K) ∧ ∃ i, u i ∉ plus K a := by
  classical
  let P := fun n : ℕ => ∀ i, v i ∈ plus K (a^n)
  have h₀ : P 0 := by simp [P,plus]
  let n := Nat.findGreatest P q
  have h : P n := Nat.findGreatest_spec (Nat.zero_le q) h₀
  have hl : n < q := by
    refine lt_of_le_of_ne (Nat.findGreatest_le _) ?_
    intro e
    obtain ⟨i,hi⟩ := hn
    exact hi ((show P q by rwa [← e]) i)
  have hd : IsWeightedHomogeneous w (a^n) (n*d) := by simpa [smul_eq_mul] using ha.pow n
  choose u hu hu' using fun i => drop_div hg (hv i) hd (h i)
  refine ⟨n,hl,u,hu,hu',?_⟩
  by_contra! he
  apply Nat.findGreatest_is_greatest (show Nat.findGreatest P q < n+1 from Nat.lt_succ_self _) hl
  intro i
  obtain ⟨y,hy⟩ := plus_mem.mp (he i)
  refine plus_mem.mpr ⟨y,?_⟩
  convert K.add_mem (hu' i) (K.mul_mem_left (a^n) hy) using 1
  ring

end desc

section induction
variable {ι k : Type} [Field k] [Fintype ι] {w : ι → ℕ}
variable {I : Ideal (MvPolynomial ι k)} {a : MvPolynomial ι k} {l : List (MvPolynomial ι k)} {q d : ℕ}

def Tangent (I : Ideal (MvPolynomial ι k)) (a : (MvPolynomial ι k)) (q : ℕ) :=
  ∀ u : ι → (MvPolynomial ι k), pair q u a ∈ I → (∀ b ∈ I.radical, pair q u b ∈ I) →
    ∀ b ∈ (plus I a).radical, pair q u b ∈ plus I a

def State (w : ι → ℕ) (I : Ideal (MvPolynomial ι k)) (l : List (MvPolynomial ι k)) (q : ℕ) :=
  ∃ (r : ℕ) (v : ι → (MvPolynomial ι k)), 0 < r ∧ (∀ i, Drop w r (q*w i) (v i)) ∧
    (∃ i, v i ∉ addAll I (l.map (· ^ q))) ∧
    (∀ x ∈ l, pair q v x ∈ addAll I (l.map (· ^ q))) ∧
    ∀ b ∈ I.radical, pair q v b ∈ I

set_option maxHeartbeats 800000 in
theorem advance (hq : 0 < q) (hg : Gr w I) (hd : 0 < d) (ha : IsWeightedHomogeneous w a d)
    (hp : ∀ z ∈ l, ∃ e, d ≤ e ∧ IsWeightedHomogeneous w z e)
    (hl : ∀ i, d < w i → Absent I i) (hs : Seq I (a::l))
    (hnil : ∀ x ∈ I.radical, x ^ q ∈ I) (ht : Tangent I a q)
    (hv : State w I (a::l) q) : State w (plus I a) l q := by
  have hpos : ∀ x ∈ a::l, Pos w x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨d,hd,ha⟩
    obtain ⟨e,he,h⟩ := hp x hx
    exact ⟨e,hd.trans_le he,h⟩
  let L := l.map (· ^ q)
  let K := addAll I L
  have hi : I ≤ K := le_sup_left
  have hp' : ∀ z ∈ L, ∃ e, q*d ≤ e ∧ IsWeightedHomogeneous w z e := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
    obtain ⟨e,he,h⟩ := hp b hb
    exact ⟨q*e,Nat.mul_le_mul_left _ he,by simpa [smul_eq_mul] using h.pow q⟩
  have hk : Gr w K := by
    apply gr_add hg
    intro z hz
    obtain ⟨e,he,h⟩ := hp' z hz
    exact ⟨e,(Nat.mul_pos hq hd).trans_le he,h⟩
  obtain ⟨r,v,hr,hv,hne,he,hb⟩ := hv
  rw [List.map_cons,add_cons,← plus_add] at hne
  simp only [List.map_cons,add_cons,← plus_add] at he
  obtain ⟨n,hn,u,hu,hu',hne'⟩ := extract hq hk ha hv hne
  have hreg := reg_tail hg hpos hs hq
  refine ⟨r+n*d,u,by omega,hu,by rwa [← plus_add],?_,?_⟩
  · intro x hx
    rw [← plus_add]
    apply reg_cancel hreg hn
    have he' := he x (List.mem_cons_of_mem _ hx)
    exact ((plus K (a^q)).sub_mem_iff_right he').mp (incl K _ (pair_sub
      (fun i => K.mul_mem_left _ (hu' i))))
  have hl' (i : ι) (hwi : w i ≤ d) : v i - a^n*u i ∈ I := by
    refine low_drop hg (r := r) (j := q*w i)
      (fun z hz => ?_) hr ?_ (hu' i)
    · obtain ⟨e,he,h⟩ := hp' z hz
      exact ⟨e,(Nat.mul_le_mul_left q hwi).trans he,h⟩
    · have hv' := hv i
      rcases hu i with h|⟨h,h'⟩
      · simpa [h]
      have hd' : IsWeightedHomogeneous w (a^n * u i) (q*w i - r) := by
        have H := (ha.pow n).mul h'
        rw [smul_eq_mul] at H
        rw [show n*d + (q*w i - (r+n*d)) = q*w i - r by omega] at H
        exact H
      refine Or.inr ⟨by omega,IsWeightedHomogeneous.sub ?_ hd'⟩
      rcases hv' with h0|h0
      · rw [h0]; exact isWeightedHomogeneous_zero ..
      exact h0.2
  have hA : pair q v a ∈ I := by
    apply low_drop hg (l := a^q::L) _ hr (drop_pair hv ha)
    · rw [add_cons,← plus_add]
      exact he a (by simp)
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact ⟨q*d,le_rfl,by simpa [smul_eq_mul] using ha.pow q⟩
    exact hp' _ hz
  apply ht u
  · apply reg_pow hs.1 n
    apply (I.sub_mem_iff_right hA).mp
    apply pair_sub
    intro i
    rcases le_or_gt (w i) d with hw|hw
    · exact I.mul_mem_left _ (hl' i hw)
    simp [pderiv_eq_zero_of_notMem_vars (var_low ha hw),zero_pow hq.ne']
  · intro b hm
    apply reg_pow hs.1 n
    apply (I.sub_mem_iff_right (hb b hm)).mp
    apply pair_sub
    intro i
    rcases le_or_gt (w i) d with hw|hw
    · exact I.mul_mem_left _ (hl' i hw)
    exact I.mul_mem_right _ (hnil _ (absent_rad (hl i hw) hm))

end induction

section kill
variable {ι k : Type} [Field k] [Fintype ι] {w : ι → ℕ}

theorem perm_add {R : Type} [CommRing R] (I : Ideal R) {l m : List R} (h : l.Perm m) :
    addAll I l = addAll I m := by
  unfold addAll Ideal.ofList
  congr 2
  exact Set.ext fun _ => h.mem_iff

theorem perm_state (I : Ideal (MvPolynomial ι k)) {l m : List (MvPolynomial ι k)} (h : l.Perm m) {q : ℕ} :
    State w I l q → State w I m q := by
  unfold State
  rw [← perm_add I (h.map (· ^ q))]
  simp only [h.mem_iff]
  exact id

open Filter
set_option maxHeartbeats 800000 in
theorem kill {p : ℕ} (hp : 1 < p)
    (bounded : Ideal (MvPolynomial ι k) → Prop)
    (branch : ∀ (I : Ideal (MvPolynomial ι k)) (a : (MvPolynomial ι k)) (l : List (MvPolynomial ι k)),
      Gr w I → (∀ x ∈ a::l, Pos w x) → Seq I (a::l) → bounded (addAll I (a::l)) →
      ∀ᶠ j in atTop, Tangent I a (p^j))
    (ends : ∀ I, bounded I → ∀ i : ι, X i ∈ I.radical)
    (l : List (MvPolynomial ι k)) (I : Ideal (MvPolynomial ι k)) (m : ℕ) (hg : Gr w I)
    (hs : Seq I l) (hx : bounded (addAll I l))
    (hd : ∀ x ∈ l, ∃ d : ℕ, m ≤ d ∧ 0 < d ∧ IsWeightedHomogeneous w x d)
    (ha : ∀ i, m < w i → Absent I i) :
    ∀ᶠ j in atTop, ¬ State w I l (p^j) := by
  classical
  generalize hlen : l.length = n
  induction n using Nat.strong_induction_on generalizing l I m with
  | h n ih =>
    by_cases hz : l = []
    · subst l
      rw [add_nil] at hx
      filter_upwards with j
      rintro ⟨r,v,hr,hv,⟨i,hi⟩,_,ht⟩
      have H := ht _ (ends _ hx i)
      apply hi
      simpa [pair,pderiv_X,Pi.single_apply, ite_pow,zero_pow (pow_ne_zero j (by omega : p ≠ 0)),
        ite_mul] using H
    have hmin : ∃ d : ℕ, ∃ a ∈ l, m ≤ d ∧ 0 < d ∧ IsWeightedHomogeneous w a d := by
      obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ hz
      obtain ⟨d,h⟩ := hd a ha
      exact ⟨d,a,ha,h⟩
    obtain ⟨a,ha',hm,hd',he⟩ := Nat.find_spec hmin
    let d := Nat.find hmin
    let t := l.erase a
    have perm : l.Perm (a::t) := List.perm_cons_erase ha'
    have hp' : ∀ x ∈ l, Pos w x := fun x hx =>
      let ⟨e,_,h⟩ := hd x hx
      ⟨e,h⟩
    have hs' := perm_seq perm hg hp' hs
    rw [perm_add _ perm] at hx
    have hb := branch I a t hg (fun x h => hp' x (perm.mem_iff.mpr h)) hs' hx
    rw [add_cons] at hx
    have htail : ∀ x ∈ t, ∃ e : ℕ, d ≤ e ∧ 0 < e ∧ IsWeightedHomogeneous w x e := by
      intro x h
      have h' := perm.mem_iff.mpr (List.mem_cons_of_mem _ h)
      obtain ⟨e,he⟩ := hd x h'
      exact ⟨e,Nat.find_min' hmin ⟨x,h',he⟩,he.2⟩
    have hlt : t.length < l.length := by have hl := perm.length_eq; simp at hl; omega
    have hl : ∀ i, d < w i → Absent I i := fun i hi => ha i (lt_of_le_of_lt hm hi)
    have H := ih t.length (by omega) t (plus I a) d (gr_plus hg he) hs'.2 hx htail
      (fun i hi => absent_plus (hl i hi) (var_low he hi)) rfl
    obtain ⟨n,hn⟩ := nil_limit I
    filter_upwards [hb,H,(tendsto_pow_atTop_atTop_of_one_lt hp).eventually (eventually_ge_atTop n)]
      with j hj hj' hnj
    intro h
    exact hj' (advance (pow_pos (by omega : 0 < p) j) hg hd' he
      (fun x hx => let ⟨e,he,_,h⟩ := htail x hx; ⟨e,he,h⟩)
      hl hs' (hn _ hnj) hj (perm_state I perm h))

end kill

section expansion
variable {ι k : Type} [Field k]

set_option maxHeartbeats 800000 in
theorem retract_exists {q : ℕ} (hq : 0 < q) (x : (MvPolynomial ι k)) :
    ∃ y : (MvPolynomial ι k), ∀ m, coeff m y = coeff (q • m) x := by
  classical
  induction x using MvPolynomial.induction_on' with
  | monomial m a =>
    by_cases h : ∃ n, m = q • n
    · obtain ⟨n,rfl⟩ := h
      exact ⟨monomial n a,fun j => by simp [coeff_monomial,nsmul_right_inj hq.ne']⟩
    · push Not at h
      exact ⟨0,fun j => by simp [coeff_monomial,h]⟩
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b,fun j => by simp [ha,hb]⟩

set_option maxHeartbeats 800000 in
theorem retract_mem {q : ℕ} (hq : 0 < q) (l : List (MvPolynomial ι k)) (x y : (MvPolynomial ι k))
    (hy : ∀ m, coeff m y = coeff (q • m) x)
    (hx : x ∈ Ideal.ofList (l.map (expand q))) : y ∈ Ideal.ofList l := by
  classical
  induction l generalizing x y with
  | nil =>
    simp at hx
    have h : y = 0 := by ext; simp [hy,hx]
    simp [h]
  | cons a l ih =>
    rw [List.map_cons,Ideal.ofList_cons,sup_comm] at hx
    rw [Ideal.ofList_cons,sup_comm]
    obtain ⟨z,hz⟩ := plus_mem.mp hx
    obtain ⟨t,ht⟩ := retract_exists hq z
    apply plus_mem.mpr
    refine ⟨t,ih _ _ ?_ hz⟩
    intro m
    rw [coeff_sub,coeff_sub,hy]
    congr 1
    clear hz hx
    induction a using MvPolynomial.induction_on' with
    | add a b ha hb => simp only [map_add,add_mul,coeff_add,ha,hb]
    | monomial s r =>
      have e : q • s ≤ q • m ↔ s ≤ m := by
        simp only [Finsupp.le_def,Finsupp.smul_apply,smul_eq_mul,Nat.mul_le_mul_left_iff hq]
      have e' : q • m - q • s = q • (m-s) := by
        ext j
        simp [smul_eq_mul,Nat.mul_sub]
      simp only [expand_monomial,coeff_monomial_mul',ht,e,e']

theorem expand_zmod {p : ℕ} [Fact p.Prime] (j : ℕ) (x : MvPolynomial ι (ZMod p)) :
    expand (p^j) x = x^(p^j) := by
  have h : iterateFrobenius (ZMod p) p j = RingHom.id _ := by ext; simp [iterateFrobenius_def]
  simpa only [h,MvPolynomial.map_id] using map_iterateFrobenius_expand p x j

end expansion

section positive
open Filter
variable {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 800000 in
theorem positive {w : ι → ℕ} (bounded : Ideal (MvPolynomial ι (ZMod p)) → Prop)
    (branch : ∀ (I : Ideal (MvPolynomial ι (ZMod p))) (a : (MvPolynomial ι (ZMod p))) (l : List (MvPolynomial ι (ZMod p))),
      Gr w I → (∀ x ∈ a::l, Pos w x) → Seq I (a::l) → bounded (addAll I (a::l)) →
      ∀ᶠ j in atTop, Tangent I a (p^j))
    (ends : ∀ I, bounded I → ∀ i : ι, X i ∈ I.radical)
    (l : List (MvPolynomial ι (ZMod p))) (hs : Seq ⊥ l) (hx : bounded (Ideal.ofList l))
    (hd : ∀ x ∈ l, Pos w x)
    (s : ℕ) (hs' : 0 < s) (y : ι → (MvPolynomial ι (ZMod p))) (hy : ∀ i, Drop w s (w i) (y i))
    (hj : ∀ x ∈ l, pair 1 y x ∈ Ideal.ofList l) : ∀ i, y i ∈ Ideal.ofList l := by
  classical
  have hp := (Fact.out : p.Prime)
  have he := kill hp.one_lt bounded branch ends l ⊥ 0 gr_bot hs (by simpa [addAll] using hx)
    (fun x h => let ⟨d,h⟩ := hd x h; ⟨d,Nat.zero_le _,h⟩)
    (by intro i _ B _ f g _ _ _ x hx; simp_all only [Ideal.mem_bot]; simp)
  obtain ⟨j,hj'⟩ := he.exists
  let q := p^j
  have hq : 0 < q := pow_pos hp.pos _
  have E : (fun x : (MvPolynomial ι (ZMod p)) => x^q) = expand q := funext fun x => (expand_zmod j x).symm
  intro i
  by_contra hi
  apply hj'
  refine ⟨q*s,fun i => y i^q,Nat.mul_pos hq hs',?_,⟨i,?_⟩,?_,?_⟩
  · intro t
    rcases hy t with h|⟨h,H⟩
    · exact Or.inl (by simp [h,zero_pow hq.ne'])
    refine Or.inr ⟨Nat.mul_le_mul_left _ h,?_⟩
    simpa [smul_eq_mul,Nat.mul_sub,q] using H.pow q
  · change y i ^ q ∉ addAll ⊥ (l.map (· ^ q))
    rw [addAll,bot_sup_eq,E,← expand_zmod j]
    exact fun h => hi (retract_mem hq l _ (y i) (fun m => (coeff_expand_smul _ hq.ne' _ _).symm) h)
  · intro a ha
    have h := Ideal.mem_map_of_mem (expand q).toRingHom (hj a ha)
    rw [Ideal.map_ofList] at h
    change pair q (fun i => y i ^ q) a ∈ addAll ⊥ (l.map (· ^ q))
    rw [addAll,bot_sup_eq,E]
    change expand q (pair 1 y a) ∈ Ideal.ofList (l.map (expand q)) at h
    unfold pair at *
    simpa only [map_sum,map_mul,pow_one,expand_zmod,q] using h
  · intro b hb
    have h : b = 0 := by
      obtain ⟨n,hn⟩ := hb
      exact eq_zero_of_pow_eq_zero (Ideal.mem_bot.mp hn)
    simp [h,pair,zero_pow (show p ^ j ≠ 0 from hq.ne')]

end positive

section Specialize
open scoped nonZeroDivisors
open Filter
variable {ι : Type}

def ratMap : (MvPolynomial ι ℤ) →+* (MvPolynomial ι ℚ) := MvPolynomial.map (algebraMap ℤ ℚ)
def modMap (p : ℕ) : (MvPolynomial ι ℤ) →+* (MvPolynomial ι (ZMod p)) := MvPolynomial.map (Int.castRingHom _)

set_option maxHeartbeats 800000 in
theorem clear_one (I : Ideal (MvPolynomial ι ℤ)) (x : (MvPolynomial ι ℤ)) (hx : ratMap x ∈ I.map ratMap) :
    ∃ m : ℕ, 0 < m ∧ (m : (MvPolynomial ι ℤ))*x ∈ I := by
  letI : Algebra (MvPolynomial ι ℤ) (MvPolynomial ι ℚ) := MvPolynomial.algebraMvPolynomial
  obtain ⟨_,⟨z,hz,rfl⟩,h⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (ℤ⁰.map (C (σ := ι))) (MvPolynomial ι ℚ) I x).mp hx
  refine ⟨z.natAbs,Int.natAbs_pos.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hz),?_⟩
  obtain ⟨r,hr⟩ := (Int.dvd_natAbs_self : z ∣ (z.natAbs : ℤ))
  have e : (z.natAbs : (MvPolynomial ι ℤ)) = C z * C r := by
    simpa using congrArg (C : ℤ →+* (MvPolynomial ι ℤ)) hr
  rw [e,mul_right_comm]
  exact I.mul_mem_right _ h

set_option maxHeartbeats 800000 in
theorem clear_all [Finite ι] (I : Ideal (MvPolynomial ι ℤ)) :
    ∃ m : ℕ, 0 < m ∧ ∀ x : (MvPolynomial ι ℤ), ratMap x ∈ I.map ratMap → (m : (MvPolynomial ι ℤ))*x ∈ I := by
  suffices ∀ (J : Ideal (MvPolynomial ι ℤ)), J.FG → J ≤ (I.map ratMap).comap ratMap →
    ∃ m : ℕ, 0 < m ∧ ∀ x ∈ J, (m : (MvPolynomial ι ℤ))*x ∈ I from
    this _ (IsNoetherian.noetherian _) le_rfl
  intro J hj h
  induction J,hj using Submodule.fg_induction with
  | singleton x =>
    obtain ⟨m,hm,he⟩ := clear_one I x (h (Ideal.subset_span (Set.mem_singleton x)))
    refine ⟨m,hm,?_⟩
    intro y hy
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hy
    rw [← mul_assoc]
    exact I.mul_mem_right _ he
  | sup J K _ _ ih jh =>
    obtain ⟨m,hm,he⟩ := ih (le_sup_left.trans h)
    obtain ⟨n,hn,hf⟩ := jh (le_sup_right.trans h)
    refine ⟨m*n,Nat.mul_pos hm hn,?_⟩
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    rw [Nat.cast_mul,mul_add,mul_right_comm,mul_assoc (m : (MvPolynomial ι ℤ)) (n : (MvPolynomial ι ℤ))]
    exact I.add_mem (I.mul_mem_right _ (he a ha)) (I.mul_mem_left _ (hf b hb))

theorem mod_surj (p : ℕ) : Function.Surjective (modMap (ι := ι) p) :=
  MvPolynomial.map_surjective _ ZMod.intCast_surjective

set_option maxHeartbeats 800000 in
theorem mod_mem {I : Ideal (MvPolynomial ι ℤ)} {x : (MvPolynomial ι ℤ)} {p : ℕ} :
    modMap p x ∈ I.map (modMap p) ↔ x ∈ plus I (p : (MvPolynomial ι ℤ)) := by
  rw [← Ideal.mem_comap,Ideal.comap_map_of_surjective _ (mod_surj p)]
  have h : Ideal.comap (modMap (ι := ι) p) ⊥ = Ideal.span {(p : (MvPolynomial ι ℤ))} := by
    ext y
    rw [Ideal.mem_comap,Ideal.mem_bot,Ideal.mem_span_singleton]
    simpa [modMap] using (C_dvd_iff_map_hom_eq_zero (Int.castRingHom (ZMod p)) (p : ℤ)
      (fun z => ZMod.intCast_zmod_eq_zero_iff_dvd z p) y).symm
  rw [h]; rfl

set_option maxHeartbeats 800000 in
theorem mod_sat [Finite ι] (I : Ideal (MvPolynomial ι ℤ)) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
     Reg I (p : (MvPolynomial ι ℤ)) ∧ ∀ x : (MvPolynomial ι ℤ), ratMap x ∈ I.map ratMap → modMap p x ∈ I.map (modMap p) := by
  obtain ⟨m,hm,he⟩ := clear_all I
  filter_upwards [eventually_gt_atTop m] with p hp hp'
  have hc : IsCoprime (p : (MvPolynomial ι ℤ)) (m : (MvPolynomial ι ℤ)) := (hp'.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hm hp)).cast
  obtain ⟨a,b,hab⟩ := hc
  constructor
  · intro x hx
    have h : ratMap x ∈ I.map ratMap := by
      have hx' := Ideal.mem_map_of_mem ratMap hx
      rw [map_mul,map_natCast] at hx'
      have hpu : IsUnit (p : (MvPolynomial ι ℚ)) := by
        simpa using (isUnit_iff_ne_zero.mpr (show (p : ℚ) ≠ 0 by exact_mod_cast hp'.ne_zero)).map
          (C : ℚ →+* (MvPolynomial ι ℚ))
      exact (Ideal.unit_mul_mem_iff_mem _ hpu).mp hx'
    convert I.add_mem (I.mul_mem_left a hx) (I.mul_mem_left b (he _ h)) using 1
    rw [← mul_assoc,← mul_assoc,← add_mul,hab,one_mul]
  · intro x hx
    apply mod_mem.mpr
    apply plus_mem.mpr
    refine ⟨a*x,?_⟩
    convert I.mul_mem_left b (he x hx) using 1
    linear_combination -x * hab

set_option maxHeartbeats 800000 in
theorem mod_reg [Finite ι] {I : Ideal (MvPolynomial ι ℤ)} {a : (MvPolynomial ι ℤ)} (h : Reg (I.map ratMap) (ratMap a)) :
    ∀ᶠ p : ℕ in atTop, p.Prime → Reg (I.map (modMap p)) (modMap p a) := by
  filter_upwards [mod_sat I,mod_sat (plus I a)] with p hI hA hp x hx
  obtain ⟨y,rfl⟩ := mod_surj p x
  rw [← map_mul,mod_mem] at hx
  obtain ⟨z,hz⟩ := plus_mem.mp hx
  obtain ⟨b,hb⟩ := plus_mem.mp ((hA hp).1 z (plus_mem.mpr ⟨y,by simpa [neg_sub] using I.neg_mem hz⟩))
  have ht : a * (y - p*b) ∈ I := by
    convert I.add_mem hz (I.mul_mem_left (p : (MvPolynomial ι ℤ)) hb) using 1
    ring
  have hc := Ideal.mem_map_of_mem ratMap ht
  rw [map_mul] at hc
  have hv := (hI hp).2 _ (h _ hc)
  simpa [modMap] using hv

end Specialize

section spTwo
open Filter
variable {ι : Type} [Finite ι]

set_option maxHeartbeats 800000 in
theorem mod_seq {I : Ideal (MvPolynomial ι ℤ)} {l : List (MvPolynomial ι ℤ)}
    (h : Seq (I.map ratMap) (l.map ratMap)) :
    ∀ᶠ p : ℕ in atTop, p.Prime → Seq (I.map (modMap p)) (l.map (modMap p)) := by
  induction l generalizing I with
  | nil => simp [Seq]
  | cons x l ih =>
    rw [List.map_cons,Seq] at h
    have h' : Seq ((plus I x).map ratMap) (l.map ratMap) := by
      simpa [plus,Ideal.map_sup,Ideal.map_span] using h.2
    filter_upwards [mod_reg h.1,ih h'] with p hp hp' he
    refine ⟨hp he,?_⟩
    simpa [plus,Ideal.map_sup,Ideal.map_span] using hp' he

set_option maxHeartbeats 800000 in
theorem mod_reflect {I : Ideal (MvPolynomial ι ℤ)} {x : (MvPolynomial ι ℤ)} {w : ι → ℕ} {d : ℕ}
    (hw : ∀ i, 0 < w i) (hg : Gr w (I.map ratMap)) (hx : IsWeightedHomogeneous w (ratMap x) d) :
    ∀ᶠ p : ℕ in atTop, p.Prime → modMap p x ∈ I.map (modMap p) → ratMap x ∈ I.map ratMap := by
  filter_upwards [mod_sat (plus I x)] with p hr hp h
  obtain ⟨y,hy⟩ := plus_mem.mp (mod_mem.mp h)
  have h' : (p : (MvPolynomial ι ℤ))*y ∈ plus I x :=
    plus_mem.mpr ⟨1,by simpa [neg_sub] using I.neg_mem hy⟩
  obtain ⟨z,hz⟩ := plus_mem.mp ((hr hp).1 y h')
  have hm : x * (1-(p : (MvPolynomial ι ℤ))*z) ∈ I := by
    convert I.add_mem hy (I.mul_mem_left (p : (MvPolynomial ι ℤ)) hz) using 1
    ring
  have H := hg _ (Ideal.mem_map_of_mem ratMap hm) d
  rw [map_mul,proj_mul hx,if_pos le_rfl,Nat.sub_self,
    weightedHomogeneousComponent_zero _ (fun i => (hw i).ne'),mul_comm] at H
  apply (Ideal.unit_mul_mem_iff_mem _ (IsUnit.map C (isUnit_iff_ne_zero.mpr ?_))).mp H
  rw [← constantCoeff_eq, map_sub,map_one,map_mul,map_natCast,map_sub,map_one,map_mul,map_natCast]
  have hz' : constantCoeff (ratMap z) = ((constantCoeff z : ℤ) : ℚ) := by
    simp [constantCoeff_eq,ratMap]
  rw [hz', sub_ne_zero]
  intro e
  have h0 : (1 : ℤ) = p * constantCoeff z := by exact_mod_cast e
  exact hp.not_dvd_one (by exact_mod_cast (show (p : ℤ) ∣ 1 from ⟨_,h0⟩))

theorem mod_wh {w : ι → ℕ} {x : (MvPolynomial ι ℤ)} {d : ℕ} (h : IsWeightedHomogeneous w (ratMap x) d)
    {p : ℕ} [Fact p.Prime] : IsWeightedHomogeneous w (modMap p x) d := by
  intro m hm
  apply h
  simp [ratMap,coeff_map]
  intro e
  apply hm
  simp [modMap,coeff_map,e]

theorem pair_map [Fintype ι] {k K : Type} [CommRing k] [CommRing K] (f : k →+* K)
    (a : MvPolynomial ι k) (y : ι → MvPolynomial ι k) :
    MvPolynomial.map f (∑ i, pderiv i a * y i) =
      ∑ i, pderiv i (MvPolynomial.map f a) * MvPolynomial.map f (y i) := by
  simp only [map_sum,map_mul,pderiv_map]

end spTwo

section spThree
open Filter
open scoped nonZeroDivisors
variable {ι : Type} [Fintype ι]

set_option maxHeartbeats 800000 in
theorem lift_many (f : ι → (MvPolynomial ι ℚ)) : ∃ (y : ι → (MvPolynomial ι ℤ)) (c : ℚ), c ≠ 0 ∧ ∀ i, ratMap (y i) = C c * f i := by
  letI : Algebra (MvPolynomial ι ℤ) (MvPolynomial ι ℚ) := MvPolynomial.algebraMvPolynomial
  obtain ⟨⟨_,n,hn,rfl⟩,hy⟩ := IsLocalization.exist_integer_multiples_of_finite
    (ℤ⁰.map (C (σ := ι))) f
  simp only [IsLocalization.IsInteger,Algebra.smul_def] at hy
  have hh : ∀ i, ∃ y : (MvPolynomial ι ℤ), ratMap y = ratMap (C n) * f i := hy
  choose y he using hh
  exact ⟨y,n,by exact_mod_cast (mem_nonZeroDivisors_iff_ne_zero.mp hn),fun i =>
    by simpa [ratMap] using he i⟩

set_option maxHeartbeats 800000 in
theorem units_seq {R : Type} [CommRing R] {c : R} (hc : IsUnit c)
    (I : Ideal R) (l : List R) :
    addAll I (l.map (c * ·)) = addAll I l ∧ (Seq I l → Seq I (l.map (c * ·))) := by
  induction l generalizing I with
  | nil => simp
  | cons x l ih =>
    have h : plus I (c*x) = plus I x := by
      unfold plus
      rw [Ideal.span_singleton_mul_left_unit hc]
    simp only [List.map_cons, add_cons, Seq, h]
    refine ⟨(ih _).1, fun ⟨hx,hl⟩ => ⟨?_, (ih _).2 hl⟩⟩
    intro y hy
    rw [mul_assoc,I.unit_mul_mem_iff_mem hc] at hy
    exact hx _ hy

set_option maxHeartbeats 800000 in
theorem vars_nil {w : ι → ℕ} (hw : ∀ i, 0 < w i) {I : Ideal (MvPolynomial ι ℚ)} (hg : Gr w I)
    [Module.Finite ℚ ((MvPolynomial ι ℚ) ⧸ I)] (i : ι) : X i ∈ I.radical := by
  let π := Ideal.Quotient.mk I
  have : IsArtinianRing ((MvPolynomial ι ℚ) ⧸ I) := IsArtinianRing.of_finite ℚ _
  obtain ⟨n,y,hy⟩ := IsArtinian.exists_pow_succ_smul_dvd (π (X i)) (1 : (MvPolynomial ι ℚ) ⧸ I)
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
  have he : X i ^ n - X i ^ n.succ * z ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub,map_mul,map_pow,map_pow,sub_eq_zero]
    simpa [π] using hy.symm
  refine ⟨n,?_⟩
  have h := hg _ he (n • w i)
  rw [map_sub, ((isWeightedHomogeneous_X ℚ w i).pow n).weightedHomogeneousComponent_same,
    proj_mul ((isWeightedHomogeneous_X ℚ w i).pow n.succ), if_neg,sub_zero] at h
  · exact h
  · rw [succ_nsmul]
    have := hw i
    omega

def Bdd {k : Type} [Field k] (N : ℕ) (I : Ideal (MvPolynomial ι k)) :=
  ∀ i : ι, X i ^ N ∈ I

def MainBranch (σ : Type) [Fintype σ] (w : σ → ℕ) (N : ℕ) :=
  ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∀ (I : Ideal (MvPolynomial σ (ZMod p))) (a : MvPolynomial σ (ZMod p)) (l : List (MvPolynomial σ (ZMod p))),
    Gr w I → (∀ x ∈ a::l, Pos w x) → Seq I (a::l) → Bdd N (addAll I (a::l)) →
    ∀ᶠ j in atTop, Tangent I a (p^j)

end spThree
section FinSpecial
open Filter
variable {n : ℕ}
set_option maxHeartbeats 800000 in
theorem specialize {w : (Fin n) → ℕ} (hw : ∀ i, 0 < w i) (hb : ∀ N, 0 < N → MainBranch (Fin n) w N)
    (f : (Fin n) → (MvPolynomial (Fin n) ℤ)) (s : ℕ) (y : (Fin n) → (MvPolynomial (Fin n) ℤ))
    (hs : 0 < s) (hp : ∀ i, Pos w (ratMap (f i)))
    (hr : Seq ⊥ (List.ofFn (fun i => ratMap (f i))))
    (hy : ∀ i, Drop w s (w i) (ratMap (y i)))
    (I : Ideal (MvPolynomial (Fin n) ℚ)) (hi : I = Ideal.ofList (List.ofFn (fun i => ratMap (f i))))
    (hf : Module.Finite ℚ ((MvPolynomial (Fin n) ℚ) ⧸ I))
    (hj : ∀ i, (∑ t, pderiv t (ratMap (f i)) * ratMap (y t)) ∈ I) :
    ∀ i, ratMap (y i) ∈ I := by
  classical
  let l := List.ofFn f
  let J := Ideal.ofList l
  have hJ : I = J.map ratMap := by simp [J,l,hi,Ideal.map_ofList,Function.comp_def]
  have hg : Gr w I := by
    rw [hi,← bot_sup_eq (Ideal.ofList _)]
    apply gr_add gr_bot
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact hp _
  obtain ⟨N,hN⟩ := nil_limit I
  have hX : ∀ i, X i ^ (N+1) ∈ I := fun i => hN _ (by omega) _ (vars_nil hw hg i)
  have hseq : Seq ((⊥ : Ideal (MvPolynomial (Fin n) ℤ)).map ratMap) (l.map ratMap) := by
    simpa [l,Function.comp_def] using hr
  intro i
  have hy' : IsWeightedHomogeneous w (ratMap (y i)) (w i-s) := by
    rcases hy i with h|h
    · rw [h]; exact isWeightedHomogeneous_zero ..
    exact h.2
  rw [hJ] at hg hX hj ⊢
  have hfilter := (mod_sat J).and ((mod_seq hseq).and
    ((mod_reflect hw hg hy').and (hb (N+1) (by omega))))
  obtain ⟨m,hm⟩ := eventually_atTop.1 hfilter
  obtain ⟨p,hm',hp'⟩ := Nat.exists_infinite_primes m
  let : Fact p.Prime := ⟨hp'⟩
  obtain ⟨h1,h2,h3,h4⟩ := hm p hm'
  apply h3 hp'
  have h1' := (h1 hp').2
  have h2' : Seq ⊥ (l.map (modMap p)) := by simpa using h2 hp'
  have hx : Bdd (N+1) (Ideal.ofList (l.map (modMap p))) := by
    rw [← Ideal.map_ofList]
    intro t
    have he := h1' (X t ^ (N+1)) (by simpa [ratMap] using hX t)
    simpa [modMap,J] using he
  have he : ∀ a ∈ l.map (modMap p), Pos w a := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    obtain ⟨t,rfl⟩ := List.mem_ofFn.mp hb
    obtain ⟨d,hd,h⟩ := hp t
    exact ⟨d,hd,mod_wh h⟩
  have hyv : ∀ t, Drop w s (w t) (modMap p (y t)) := by
    intro t
    rcases hy t with h|⟨h,h'⟩
    · have hz := (map_eq_zero_iff _ (MvPolynomial.map_injective (algebraMap ℤ ℚ)
        (by intro a b; simp))).mp h
      left; rw [hz,map_zero]
    exact Or.inr ⟨h,mod_wh h'⟩
  have hmj : ∀ a ∈ l.map (modMap p), pair 1 (fun t => modMap p (y t)) a ∈
      Ideal.ofList (l.map (modMap p)) := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    obtain ⟨t,rfl⟩ := List.mem_ofFn.mp hb
    rw [← Ideal.map_ofList]
    have hu := h1' (∑ j, pderiv j (f t) * y j) (by
      rw [ratMap,pair_map]; exact hj t)
    simpa only [pair,pow_one,modMap,pair_map] using hu
  have h := positive (Bdd (N+1) : Ideal (MvPolynomial (Fin n) (ZMod p)) → Prop) h4 (fun I h i => ⟨_,h i⟩)
    _ h2' hx he s hs _ hyv hmj i
  simpa only [J,Ideal.map_ofList] using h

end FinSpecial

section finish
variable {n : ℕ}

set_option maxHeartbeats 800000 in
theorem rational {w : (Fin n) → ℕ} (hw : ∀ i, 0 < w i) (hb : ∀ N, 0 < N → MainBranch (Fin n) w N)
    (f : (Fin n) → (MvPolynomial (Fin n) ℚ)) (s : ℕ) (y : (Fin n) → (MvPolynomial (Fin n) ℚ)) (hs : 0 < s) (hp : ∀ i, Pos w (f i))
    (hr : Seq ⊥ (List.ofFn f)) (hy : ∀ i, Drop w s (w i) (y i))
    (I : Ideal (MvPolynomial (Fin n) ℚ)) (hi : I = Ideal.ofList (List.ofFn f)) (hf : Module.Finite ℚ ((MvPolynomial (Fin n) ℚ) ⧸ I))
    (hj : ∀ i, (∑ t, pderiv t (f i) * y t) ∈ I) :
    ∀ i, y i ∈ I := by
  obtain ⟨g,c,hc,hg⟩ := lift_many f
  obtain ⟨z,b,hb',hz⟩ := lift_many y
  have hc' := (isUnit_iff_ne_zero.mpr hc).map (C : ℚ →+* (MvPolynomial (Fin n) ℚ))
  have e : List.ofFn (fun i => ratMap (g i)) = (List.ofFn f).map (C c * ·) := by
    simp [List.map_ofFn,hg,Function.comp_def]
  have hu := units_seq hc' ⊥ (List.ofFn f)
  have he : I = Ideal.ofList (List.ofFn (fun i => ratMap (g i))) := by
    rw [e,hi]
    simpa [addAll] using hu.1.symm
  have ht : ∀ i, ratMap (z i) ∈ I := by
    apply specialize hw hb g s z hs _ _ _ I he hf
    · intro i
      simp only [hg,hz,pderiv_C_mul]
      convert I.mul_mem_left (C c * C b) (hj i) using 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    · intro i
      obtain ⟨d,hd,h⟩ := hp i
      rw [hg]
      exact ⟨d,hd,h.C_mul _⟩
    · rw [e]
      exact hu.2 hr
    · intro i
      rw [hz]
      rcases hy i with h|⟨h,H⟩
      · simp [Drop,h]
      exact Or.inr ⟨h,H.C_mul _⟩
  intro i
  have ht' := ht i
  rw [hz] at ht'
  exact (I.unit_mul_mem_iff_mem ((isUnit_iff_ne_zero.mpr hb').map C)).mp ht'

set_option maxHeartbeats 800000 in
theorem finish (hbranch : ∀ (n : ℕ) (w : Fin n → ℕ), (∀ i, 0 < w i) →
    ∀ N, 0 < N → MainBranch (Fin n) w N) :
    type_of% @OMA.S_wp_halperin_conjecture_on_rational_serre_spectral_sequences_of_certain_fibrations.main := by
  intro n w f hw hp rs hr I A π s hs D hD
  have hy : ∀ i, ∃ q, Drop w s (w i) q ∧ D (π (X i)) = π q := by
    intro i
    have h := hD _ _ (isWeightedHomogeneous_X ℚ w i)
    rcases lt_or_ge (w i) s with h'|h'
    · exact ⟨0,Or.inl rfl,by rw [map_zero]; exact h.1 h'⟩
    obtain ⟨q,hq,eq⟩ := h.2 h'
    exact ⟨q,Or.inr ⟨h',hq⟩,eq⟩
  choose y hy he using hy
  have hj : ∀ j, (∑ i, pderiv i (f j) * y i) ∈ I := by
    intro j
    have hj0 : π (f j) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (show f j ∈ List.ofFn f from List.mem_ofFn.mpr ⟨j,rfl⟩))
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π _ = 0
    simp only [map_sum, map_mul, ← he]
    exact (chain I D (f j)).symm.trans ((congrArg D hj0).trans D.map_zero)
  have hwp (i) := (hw i).1
  have hz := rational hwp (hbranch n w hwp) f s y hs hp (seq_of_reg hr) hy I rfl
    (quotient_finite f hr) hj
  apply Derivation.ext
  intro a
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [chain]
  have h0 (i : Fin n) : D (π (X i)) = 0 :=
    (he i).trans (Ideal.Quotient.eq_zero_iff_mem.mpr (hz i))
  exact Finset.sum_eq_zero fun i _ ↦ by rw [h0, mul_zero]

end finish

section parameters
variable {ι k : Type} [Field k] {w : ι → ℕ}

set_option maxHeartbeats 800000 in
theorem reg_of_mod {I : Ideal (MvPolynomial ι k)} {a x : (MvPolynomial ι k)} {d : ℕ} (hg : Gr w I)
    (hd : 0 < d) (ha : a.IsWeightedHomogeneous w d)
    (hr : Reg I a) (hx : Reg (plus I a) x) : Reg I x := by
  intro y hy
  apply gr_all (w := w)
  intro m
  induction m using Nat.strong_induction_on generalizing y with
  | h m ih =>
    obtain ⟨z,hz⟩ := plus_mem.mp (hx y (incl _ _ hy))
    have he := hg _ hz m
    rw [map_sub,proj_mul ha] at he
    split at he
    · apply (I.sub_mem_iff_left _).mp he
      apply I.mul_mem_left
      apply ih (m-d) (by omega)
      apply hr
      convert I.sub_mem hy (I.mul_mem_left x hz) using 1
      ring
    · simpa using he

def base (k : Type) [Field k] (l : List (MvPolynomial ι k)) := Algebra.adjoin k {x | x ∈ l}

set_option maxHeartbeats 800000 in
theorem base_reg {I : Ideal (MvPolynomial ι k)} {l : List (MvPolynomial ι k)} (hg : Gr w I)
    (hp : ∀ a ∈ l, Pos w a) (hs : Seq I l) :
    ∀ b ∈ base k l, b ≠ 0 → Reg I b := by
  classical
  induction l generalizing I with
  | nil =>
    intro b hb hn
    simp [base,Algebra.mem_bot] at hb
    obtain ⟨c,rfl⟩ := hb
    have hc : c ≠ 0 := by intro h; simp [h] at hn
    exact fun x hx => (I.unit_mul_mem_iff_mem
      ((isUnit_iff_ne_zero.mpr hc).map (algebraMap k (MvPolynomial ι k)))).mp hx
  | cons a l ih =>
    obtain ⟨d,hd,ha⟩ := hp a (by simp)
    have ht := ih (gr_plus hg ha) (fun x hx => hp x (List.mem_cons_of_mem _ hx)) hs.2
    intro b hb hn
    let A := base k l
    have h : b ∈ Algebra.adjoin A ({a} : Set (MvPolynomial ι k)) := by
      refine (show base k (a::l) ≤ (Algebra.adjoin A ({a} : Set (MvPolynomial ι k))).restrictScalars k from ?_) hb
      apply Algebra.adjoin_le
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact Algebra.subset_adjoin (Set.mem_singleton _)
      · exact (Algebra.adjoin A ({a} : Set (MvPolynomial ι k))).algebraMap_mem
          (⟨x,Algebra.subset_adjoin (show x ∈ {z | z ∈ l} from hx)⟩ : A)
    rw [Algebra.adjoin_singleton_eq_range_aeval] at h
    obtain ⟨f,rfl⟩ := h
    obtain ⟨g,hg',hh⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd f
      (by intro e; simp [e] at hn) 0
    simp only [map_zero,sub_zero] at hg' hh
    have hc : (g.coeff 0 : (MvPolynomial ι k)) ≠ 0 :=
      fun e => hh (Polynomial.X_dvd_iff.mpr (Subtype.ext e))
    have hgr : Reg (plus I a) (Polynomial.aeval a g) := by
      intro x hx
      apply ht _ (g.coeff 0).property hc x
      obtain ⟨u,hu⟩ := (Polynomial.X_dvd_sub_C (p := g))
      have he := congrArg (Polynomial.aeval a) hu
      simp only [map_sub (Polynomial.aeval a : Polynomial A →ₐ[A] (MvPolynomial ι k)),Polynomial.aeval_C,
        map_mul,Polynomial.aeval_X] at he
      have hm := (plus I a).mul_mem_right x
        ((plus I a).mul_mem_right (Polynomial.aeval a u) (in_plus I a))
      rw [← he,sub_mul] at hm
      exact ((plus I a).sub_mem_iff_right hx).mp hm
    change Reg I (Polynomial.aeval a f)
    rw [hg',map_mul,map_pow,Polynomial.aeval_X]
    intro x hx
    rw [mul_assoc] at hx
    exact reg_of_mod hg hd ha hs.1 hgr _ (reg_pow hs.1 _ _ hx)
end parameters

section spanning
variable {ι k : Type} [Field k] [Fintype ι] {w : ι → ℕ}

def box (N : ℕ) (j : ι → Fin N) : (MvPolynomial ι k) :=
  monomial (Finsupp.equivFunOnFinite.symm (fun i => (j i).val)) 1

set_option maxHeartbeats 800000 in
theorem generate {I : Ideal (MvPolynomial ι k)} {l : List (MvPolynomial ι k)} {N : ℕ} (hg : Gr w I)
    (hp : ∀ a ∈ l, Pos w a) (hx : Bdd N (addAll I l))
    (P : (MvPolynomial ι k) → Prop) (hI : ∀ x ∈ I, P x)
    (hadd : ∀ x y, P x → P y → P (x+y)) (hC : ∀ c x, P x → P (C c * x))
    (hm : ∀ a ∈ l, ∀ x, P x → P (a*x)) (hbox : ∀ j : ι → Fin N, P (box N j)) :
    ∀ x, P x := by
  classical
  have hz := hI 0 I.zero_mem
  have h : ∀ d : ℕ, ∀ x : (MvPolynomial ι k), IsWeightedHomogeneous w x d → P x := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      have hred (l' : List (MvPolynomial ι k)) (hl : ∀ a ∈ l', a ∈ l) :
          ∀ x ∈ addAll I l', P (weightedHomogeneousComponent w d x) := by
        induction l' with
        | nil =>
          intro x hx'
          rw [add_nil] at hx'
          exact hI _ (hg _ hx' d)
        | cons a l' jh =>
          intro x hx'
          rw [add_cons,← plus_add] at hx'
          obtain ⟨y,hy⟩ := plus_mem.mp hx'
          have h₁ := jh (fun z hz => hl z (List.mem_cons_of_mem _ hz)) _ hy
          have ha := hl a List.mem_cons_self
          obtain ⟨e,he,ha'⟩ := hp a ha
          have h₂ : P (weightedHomogeneousComponent w d (a*y)) := by
            rw [proj_mul ha']
            split
            · exact hm a ha _ (ih (d-e) (by omega) _ (weightedHomogeneousComponent_isWeightedHomogeneous ..))
            · exact hz
          simpa only [← map_add,sub_add_cancel] using hadd _ _ h₁ h₂
      intro x hwh
      induction hwh using IsWeightedHomogeneous.induction_on with
      | zero => exact hz
      | add a b ha hb h₁ h₂ => exact hadd _ _ h₁ h₂
      | monomial m c hd =>
        by_cases hsmall : ∀ i, m i < N
        · let j := fun i => (⟨m i,hsmall i⟩ : Fin N)
          have he : Finsupp.equivFunOnFinite.symm (fun i => (j i).val) = m :=
            Finsupp.ext fun _ => rfl
          simpa [box,he,C_mul_monomial] using hC c _ (hbox j)
        push Not at hsmall
        obtain ⟨i,hi⟩ := hsmall
        have hdvd : (X i : (MvPolynomial ι k))^N ∣ monomial m c := by
          rw [X_pow_eq_monomial,monomial_dvd_monomial]
          exact ⟨Or.inr (Finsupp.single_le_iff.mpr hi),one_dvd _⟩
        have hy := hred l (fun _ h => h) _ (Ideal.mem_of_dvd _ hdvd (hx i))
        rwa [(isWeightedHomogeneous_monomial w m c hd).weightedHomogeneousComponent_same] at hy
  intro x
  induction x using MvPolynomial.induction_on' with
  | monomial m c => exact h _ _ (isWeightedHomogeneous_monomial w m c rfl)
  | add a b ha hb => exact hadd _ _ ha hb
end spanning
section jets
abbrev Jet (T : Type) := TrivSqZeroExt T T
variable {R T : Type} [CommRing R] [CommRing T]

theorem jmul (D : R →+* Jet T) (x y : R) :
    (D (x*y)).snd = (D x).fst*(D y).snd + (D y).fst*(D x).snd := by
  rw [map_mul,TrivSqZeroExt.snd_mul,op_smul_eq_smul,smul_eq_mul,smul_eq_mul]

set_option maxHeartbeats 800000 in
theorem jet_loc {p j : ℕ} [Fact p.Prime] [CharP T p]
    (M : Submonoid R) [Algebra R T] [IsLocalization M T]
    (D : R →+* Jet T) (h : ∀ x, (D x).fst = algebraMap R T x ^ p^j) :
    ∃ E : T →+* Jet T, (∀ x, E (algebraMap R T x) = D x) ∧
      ∀ x, (E x).fst = x^p^j := by
  have hu : ∀ x : M, IsUnit (D x) := by
    intro x
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst,h]
    exact (IsLocalization.map_units T x).pow _
  let E : T →+* Jet T := IsLocalization.lift hu
  have he : ∀ x, E (algebraMap R T x) = D x := IsLocalization.lift_eq hu
  refine ⟨E,he,?_⟩
  have eq : (TrivSqZeroExt.fstHom T T T).toRingHom.comp E = iterateFrobenius T p j := by
    apply IsLocalization.ringHom_ext M
    apply RingHom.ext
    intro x
    change (E (algebraMap R T x)).fst = _
    rw [he,h]
    rfl
  exact fun x => DFunLike.congr_fun eq x

theorem jet_factor {I : Ideal R} {D : R →+* Jet T}
    (hz : ∀ x ∈ I, (D x).fst = 0) (hd : ∀ x ∈ I, (D x).snd = 0) :
    ∃ E : R ⧸ I →+* Jet T, ∀ x, E (Ideal.Quotient.mk I x) = D x := by
  have h : ∀ x ∈ I, D x = 0 := fun x hx => TrivSqZeroExt.ext (hz x hx) (hd x hx)
  exact ⟨Ideal.Quotient.lift I D h,fun _ => rfl⟩

variable {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 800000 in
theorem poly_jet [CharP T p] (j : ℕ) (u : ι → (MvPolynomial ι (ZMod p))) (π : (MvPolynomial ι (ZMod p)) →+* T) :
    ∃ D : (MvPolynomial ι (ZMod p)) →+* Jet T, (∀ x, (D x).fst = π x ^ p^j) ∧
      ∀ x, (D x).snd = π (pair (p^j) u x) := by
  let F := iterateFrobenius T p j
  let g : ZMod p →+* Jet T := (TrivSqZeroExt.inlHom T T).comp ((F.comp π).comp C)
  let v : ι → Jet T := fun i => (F (π (X i)),π (u i))
  let D : (MvPolynomial ι (ZMod p)) →+* Jet T := eval₂Hom g v
  have dC (i : ZMod p) : D (C i) = g i := by simp [D]
  have dX (i : ι) : D (X i) = v i := by simp [D]
  have hD (x : (MvPolynomial ι (ZMod p))) : (D x).fst = F (π x) := by
    have e : (TrivSqZeroExt.fstHom T T T).toRingHom.comp D = F.comp π := by
      ext i
      all_goals simp [dC,dX,g,v] <;> rfl
    exact DFunLike.congr_fun e x
  refine ⟨D,hD,?_⟩
  have H (x : (MvPolynomial ι (ZMod p))) : (D x).snd = ∑ i, F (π (pderiv i x)) * π (u i) := by
    classical
    induction x using MvPolynomial.induction_on with
    | C c => simp [D,g]
    | add a b ha hb => simp only [map_add,TrivSqZeroExt.snd_add,ha,hb,add_mul,Finset.sum_add_distrib]
    | mul_X a i ha =>
      rw [jmul,hD,hD,ha]
      have he : (D (X i)).snd = π (u i) := by rw [dX]; rfl
      rw [he]
      simp only [pderiv_mul, map_add, map_mul, add_mul,Finset.sum_add_distrib,mul_assoc,
        ← Finset.mul_sum]
      simp [pderiv_X,Pi.single_apply,apply_ite,mul_left_comm,add_comm,Finset.mul_sum]
  intro x
  rw [H,pair,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul,map_pow]; rfl
end jets

section bridge
open Filter
open scoped nonZeroDivisors
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

def LemmaD (p : ℕ) [Fact p.Prime] :=
  ∀ (K R : Type) [Field K] [CharP K p] [CommRing R] [CharP R p]
    [Algebra (Polynomial K) R] (t : R), algebraMap (Polynomial K) R Polynomial.X = t →
    t ∈ R⁰ → ∀ {β : Type} [Fintype β], Fintype.card β < p → ∀ b : β → R,
    Submodule.span (Polynomial K) (Set.range b) = ⊤ →
    ∀ᶠ j in atTop, ∀ E : R →+* Jet R, (∀ x, (E x).fst = x ^ p^j) →
      (∀ x, IsNilpotent x → (E x).snd = 0) → (E t).snd = 0 →
      ∀ x, (∃ n : ℕ, t ∣ x^n) → t ∣ (E x).snd

theorem quotient_reg {R : Type} [CommRing R] {I : Ideal R} {a : R}
    (h : Reg I a) : Ideal.Quotient.mk I a ∈ (R ⧸ I)⁰ := by
  rw [mem_nonZeroDivisors_iff_left]
  intro z hz
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← map_mul,Ideal.Quotient.eq_zero_iff_mem] at hz
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (h _ hz)

set_option maxHeartbeats 800000 in
theorem loc_nil {j : ℕ} {B R : Type} [CommRing B] [CommRing R] (M : Submonoid B)
    [Algebra B R] [IsLocalization M R] (hinj : Function.Injective (algebraMap B R))
    (E : R →+* Jet R) (f : ∀ x, (E x).fst = x^(p^j))
    (h : ∀ x : B, IsNilpotent x → (E (algebraMap B R x)).snd = 0)
    (hz : ∀ x : B, IsNilpotent x → x^(p^j) = 0) :
    ∀ x : R, IsNilpotent x → (E x).snd = 0 := by
  intro x hx
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj M x
  change x * algebraMap B R b = algebraMap B R a at he
  have hn : IsNilpotent a := by
    obtain ⟨n,hn⟩ := hx
    exact ⟨n,hinj (by rw [map_pow,← he,mul_pow,hn,zero_mul,map_zero])⟩
  have hu := (IsLocalization.map_units R b).pow (p^j)
  have h0 : x ^ p^j = 0 := by
    apply hu.mul_left_eq_zero.mp
    rw [← mul_pow,he,← map_pow,hz _ hn,map_zero]
  have H := h a hn
  rw [← he,jmul,f,f,h0,zero_mul,zero_add] at H
  exact hu.mul_right_eq_zero.mp H

theorem extend_frac {B F R : Type} [CommRing B] [IsDomain B] [Field F] [Algebra B F]
    [IsFractionRing B F] [CommRing R] (g : B →+* R)
    (h : ∀ x : B⁰, IsUnit (g x)) : ∃ i : F →+* R, ∀ z, i (algebraMap B F z) = g z :=
  ⟨IsLocalization.lift h, IsLocalization.lift_eq h⟩

set_option maxHeartbeats 2300000 in
theorem branch_of_D [DecidableEq ι] (H : LemmaD p) {N : ℕ} (hN : Fintype.card (ι → Fin N) < p)
    {w : ι → ℕ} (I : Ideal (MvPolynomial ι (ZMod p))) (a : (MvPolynomial ι (ZMod p))) (l : List (MvPolynomial ι (ZMod p)))
    (hg : Gr w I) (hp : ∀ x ∈ a::l, Pos w x) (hs : Seq I (a::l))
    (hx : Bdd N (addAll I (a::l))) :
    ∀ᶠ j in atTop, Tangent I a (p^j) := by
  classical
  by_cases hi : I = ⊤
  · simp [Tangent,hi,plus]
  let B := (MvPolynomial ι (ZMod p)) ⧸ I
  let π := Ideal.Quotient.mk I
  let A := base (ZMod p) l
  let g : A →+* B := π.comp A.val.toRingHom
  let M : Submonoid B := A⁰.map g
  suffices ∀ (R : Type) [CommRing R] [Algebra B R] [IsLocalization M R]
      (F : Type) [Field F] [Algebra A F] [IsFractionRing A F],
      ∀ᶠ j in atTop, Tangent I a (p^j) from this (Localization M) (FractionRing A)
  intro R _ _ _ F _ _ _
  let ρ := algebraMap B R
  let φ := ρ.comp π
  let t := φ a
  obtain ⟨d,_,ha⟩ := hp a (by simp)
  have htail (x : (MvPolynomial ι (ZMod p))) (h : x ∈ l) := hp x (List.mem_cons_of_mem _ h)
  have hreg := base_reg (gr_plus hg ha) htail hs.2
  have hreg' := base_reg hg htail
    ((seq_append I l [a]).mp (perm_seq (show (a::l).Perm (l++[a]) by
      rw [← List.singleton_append]; exact List.perm_append_comm) hg hp hs)).1
  have hm : M ≤ B⁰ := by
    rintro _ ⟨u,hu,rfl⟩
    exact quotient_reg (hreg' _ u.2 (fun e => mem_nonZeroDivisors_iff_ne_zero.mp hu (Subtype.ext e)))
  have hinj : Function.Injective ρ := IsLocalization.injective R hm
  let : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr hi
  let : Nontrivial R := hinj.nontrivial
  have htr : t ∈ R⁰ := IsLocalization.nonZeroDivisors_le_comap M R (quotient_reg hs.1)
  have hu : ∀ x : A⁰, IsUnit ((ρ.comp g) x) :=
    fun x => IsLocalization.map_units R ⟨g x,Submonoid.mem_map_of_mem g x.2⟩
  obtain ⟨ιF,hιF⟩ := extend_frac (B := ↥A) (R := R) (F := F) (ρ.comp g) hu
  let : Algebra F R := ιF.toAlgebra
  have hF (z : A) : algebraMap F R (algebraMap A F z) = φ z :=
    hιF z
  let : CharP R p := charP_of_injective_ringHom (φ.comp (C : ZMod p →+* (MvPolynomial ι (ZMod p)))).injective p
  let : CharP F p := charP_of_injective_ringHom
    ((algebraMap A F).comp (algebraMap (ZMod p) A)).injective p
  let : Algebra (Polynomial F) R := (Polynomial.aeval (R := F) t).toRingHom.toAlgebra
  have ht : algebraMap (Polynomial F) R Polynomial.X = t := Polynomial.aeval_X _
  let b : (ι → Fin N) → R := fun i => φ (box N i)
  let L := Submodule.span (Polynomial F) (Set.range b)
  have hl (z : F) (x : R) (h : x ∈ L) : algebraMap F R z * x ∈ L := by
    have h' := L.smul_mem (Polynomial.C z) h
    rw [Algebra.smul_def] at h'
    change Polynomial.aeval t (Polynomial.C z) * x ∈ L at h'
    rwa [Polynomial.aeval_C] at h'
  have hl' (x : (MvPolynomial ι (ZMod p))) (h : x ∈ A) (y : R) (hy : y ∈ L) : φ x * y ∈ L := by
    change φ (⟨x,h⟩ : A).val * y ∈ L
    rw [← hF ⟨x,h⟩]
    exact hl _ _ hy
  have hspan (x : (MvPolynomial ι (ZMod p))) : φ x ∈ L := by
    refine generate hg hp hx (fun x => φ x ∈ L) ?_ ?_ ?_ ?_ ?_ x
    · intro z hz
      have he : π z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz
      change ρ (π z) ∈ L
      rw [he,map_zero]; exact L.zero_mem
    · intro x y h h'
      rw [map_add]; exact L.add_mem h h'
    · intro c y hy
      rw [map_mul]
      exact hl' _ (A.algebraMap_mem c) _ hy
    · intro z hz y hy
      rw [map_mul]
      rcases List.mem_cons.mp hz with rfl | hz
      · have h := L.smul_mem (Polynomial.X : Polynomial F) hy
        rwa [Algebra.smul_def,ht] at h
      · exact hl' _ (Algebra.subset_adjoin hz) _ hy
    · exact fun i => Submodule.subset_span (Set.mem_range_self i)
  have hL : L = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨⟨x,⟨_,y,hy,rfl⟩⟩,he⟩ := IsLocalization.surj M z
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    change z * φ y = φ x at he
    rw [← hF] at he
    have hne := (map_ne_zero_iff (algebraMap A F) (IsFractionRing.injective A F)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp hy)
    have h := hl (algebraMap A F y)⁻¹ _ (hspan x)
    rwa [← he,mul_comm z,← mul_assoc,← map_mul,inv_mul_cancel₀ hne,map_one,one_mul] at h
  have hb := H F R t ht htr hN b hL
  have hcontract (x : (MvPolynomial ι (ZMod p))) (h : t ∣ φ x) : x ∈ plus I a := by
    obtain ⟨y,hey⟩ := h
    obtain ⟨⟨z,⟨_,u,hu,rfl⟩⟩,he⟩ := IsLocalization.surj M y
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective z
    change y * φ u = φ z at he
    apply hreg u u.2 (fun e => mem_nonZeroDivisors_iff_ne_zero.mp hu (Subtype.ext e))
    refine plus_mem.mpr ⟨z,Ideal.Quotient.eq_zero_iff_mem.mp (hinj ?_)⟩
    rw [map_zero]
    change φ (u.val*x-a*z) = 0
    rw [map_sub,map_mul,map_mul,hey,mul_comm (φ u.val),mul_assoc,he]
    exact sub_self _
  obtain ⟨m,hlim⟩ := nil_limit I
  have pp := (Fact.out : p.Prime)
  filter_upwards [hb,(tendsto_pow_atTop_atTop_of_one_lt pp.one_lt).eventually
    (eventually_ge_atTop m)] with j hj hlim'
  intro v hv hd x hx
  obtain ⟨D,hD,hdD⟩ := poly_jet j v φ
  have hφ (z : (MvPolynomial ι (ZMod p))) (hz : z ∈ I) : φ z = 0 := by
    change ρ (π z) = 0
    rw [show π z = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hz,map_zero]
  obtain ⟨dB,hdB⟩ := jet_factor (I := I) (D := D)
    (fun z hz => by rw [hD,hφ _ hz,zero_pow (pow_ne_zero _ pp.ne_zero)])
    (fun z hz => by rw [hdD,hφ _ (hd _ (Ideal.le_radical hz))])
  have hfB : ∀ z, (dB z).fst = ρ z ^ p^j := by
    intro z
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [hdB,hD]; rfl
  obtain ⟨E,hE,hf⟩ := jet_loc M dB hfB
  have hnil : ∀ z : R, IsNilpotent z → (E z).snd = 0 := by
    apply loc_nil M hinj E hf
    · intro z hz
      obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨n,hn⟩ := hz
      rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem] at hn
      rw [hE,hdB,hdD,hφ _ (hd _ ⟨n,hn⟩)]
    · intro z hz
      obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨n,hn⟩ := hz
      rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem] at hn ⊢
      exact hlim _ hlim' z ⟨n,hn⟩
  have he (z : (MvPolynomial ι (ZMod p))) : (E (φ z)).snd = φ (pair (p^j) v z) := by
    change (E (algebraMap B R (Ideal.Quotient.mk I z))).snd = _
    rw [hE,hdB,hdD]
  apply hcontract
  rw [← he]
  apply hj E hf hnil ((he a).trans (hφ _ hv))
  obtain ⟨n,hn⟩ := hx
  obtain ⟨z,hz⟩ := plus_mem.mp hn
  have h := hφ _ hz
  rw [map_sub,map_mul,map_pow,sub_eq_zero] at h
  exact ⟨n,_,h⟩

end bridge

section tame
open scoped nonZeroDivisors
variable {K N : Type} [Field K] [CommRing N] [Algebra (Polynomial K) N]

theorem over_X (P : Ideal N) [hP : P.IsPrime]
    (ht : algebraMap (Polynomial K) N Polynomial.X ∈ P) :
    P.comap (algebraMap (Polynomial K) N) = Ideal.span {Polynomial.X} := by
  have hm : (Ideal.span {(Polynomial.X : (Polynomial K))}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
  exact (hm.eq_of_le (hP.comap _).ne_top ((Ideal.span_singleton_le_iff_mem _).mpr ht)).symm

set_option maxHeartbeats 800000 in
theorem minimal_above [Module.Finite (Polynomial K) N] (P : Ideal N) [hP : P.IsPrime]
    (ht : algebraMap (Polynomial K) N Polynomial.X ∈ P) (I : Ideal N) (hi : I ≤ P)
    (hx : algebraMap (Polynomial K) N Polynomial.X ∈ I.radical) : P ∈ I.minimalPrimes := by
  refine ⟨⟨hP,hi⟩,?_⟩
  rintro Q ⟨hQ,h⟩ h'
  have hx' : algebraMap (Polynomial K) N Polynomial.X ∈ Q :=
    (show I.radical ≤ Q from hQ.isRadical.radical_le_iff.mpr h) hx
  have hm : Q.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap
    (R := (Polynomial K)) Q (by rw [over_X Q hx']; exact PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X)
  exact (hm.eq_of_le hP.ne_top h').ge

set_option maxHeartbeats 800000 in
theorem colon_witness {B : Type} [CommRing B] [IsNoetherianRing B] {P I : Ideal B}
    (hp : P ∈ I.minimalPrimes) :
    ∃ z : B, z ∉ I ∧ ∀ x, x*z ∈ I ↔ x ∈ P := by
  have he : I.colon ({1} : Set B) = I := by
    ext x
    rw [Submodule.mem_colon_singleton,smul_eq_mul,mul_one]
  have h : P ∈ (I.colon ({1} : Set B)).minimalPrimes := he.symm ▸ hp
  obtain ⟨z,hz⟩ := Submodule.exists_eq_colon_of_mem_minimalPrimes h
  have e (x : B) : x*z ∈ I ↔ x ∈ P := by
    rw [hz,Submodule.mem_colon_singleton,smul_eq_mul]
  exact ⟨z,fun h => hp.isPrime.one_notMem ((e 1).mp (by simpa)),e⟩

set_option maxHeartbeats 800000 in
theorem div_at_prime {P : Ideal N} [hP : P.IsPrime] {π : N} (hπ : π ∈ P)
    {t : N} (ht : algebraMap (Polynomial K) N Polynomial.X = t) (ht' : t ∈ P)
    {f : Polynomial (Polynomial K)} {n : ℕ} (hf : algebraMap (Polynomial K) N (f.coeff n) ∉ P) :
    ∃ e ≤ n, ∃ u ∉ P, t ∣ Polynomial.aeval π f - π^e * u := by
  have hc (g : Polynomial (Polynomial K)) (h : algebraMap (Polynomial K) N (g.coeff 0) ∉ P) :
      Polynomial.aeval π g ∉ P := by
    intro he
    apply h
    have ee := congrArg (Polynomial.aeval π) (Polynomial.X_mul_divX_add g)
    rw [map_add,map_mul,Polynomial.aeval_X,Polynomial.aeval_C] at ee
    rw [← ee] at he
    exact (P.add_mem_iff_right (P.mul_mem_right _ hπ)).mp he
  induction n generalizing f with
  | zero => exact ⟨0,le_rfl,_,hc f hf,by simp⟩
  | succ n ih =>
    by_cases hh : algebraMap (Polynomial K) N (f.coeff 0) ∈ P
    · obtain ⟨e,he,u,hu,h⟩ := ih (f := f.divX) (by simpa)
      have hd : f.coeff 0 ∈ P.comap (algebraMap (Polynomial K) N) := hh
      rw [over_X P (ht.symm ▸ ht' : algebraMap (Polynomial K) N Polynomial.X ∈ P), Ideal.mem_span_singleton] at hd
      have hd' := map_dvd (algebraMap (Polynomial K) N) hd
      rw [ht] at hd'
      refine ⟨e+1,by omega,u,hu,?_⟩
      have ee := congrArg (Polynomial.aeval π) (Polynomial.X_mul_divX_add f)
      rw [map_add,map_mul,Polynomial.aeval_X,Polynomial.aeval_C] at ee
      rw [← ee,pow_succ',mul_assoc,add_sub_right_comm,← mul_sub]
      exact dvd_add (dvd_mul_of_dvd_right h _) hd'
    · exact ⟨0,Nat.zero_le _,_,hc f hh,by simp⟩

def ClosedAt {B : Type} [CommRing B] (t : B) :=
  ∀ c : B, (∀ n : ℕ, t^n ∣ c^(n+1)) → t ∣ c

set_option maxHeartbeats 800000 in
theorem tame [Module.Finite (Polynomial K) N] [Module.Free (Polynomial K) N] {p : ℕ}
    (hsize : Module.finrank (Polynomial K) N < p) {P : Ideal N} [hP : P.IsPrime]
    {t : N} (ht : algebraMap (Polynomial K) N Polynomial.X = t) (ht' : t ∈ P)
    (hreg : t ∈ N⁰) (hcl : ClosedAt t) :
    ∃ π ∈ P, (∀ x ∈ P, ∃ u ∉ P, π ∣ x*u) ∧
      ∃ e, 0 < e ∧ e < p ∧ ∃ u ∉ P, ∃ v ∉ P, t*u = π^e*v := by
  classical
  let : IsNoetherianRing N := IsNoetherianRing.of_finite (Polynomial K) N
  have ht0 : algebraMap (Polynomial K) N Polynomial.X ∈ P := ht.symm ▸ ht'
  have hmin := minimal_above P ht0 (Ideal.span {t})
    ((Ideal.span_singleton_le_iff_mem _).mpr ht') (Ideal.le_radical (ht.symm ▸ Ideal.mem_span_singleton_self t))
  obtain ⟨c,hc,h⟩ := colon_witness hmin
  simp only [Ideal.mem_span_singleton] at hc h
  have hπ : ∃ π ∈ P, ∃ u ∉ P, π*c = t*u := by
    by_contra! hn
    apply hc
    apply hcl
    intro n
    suffices ∃ z ∈ P, c^n*t = t^n*z by
      obtain ⟨z,hz,he⟩ := this
      obtain ⟨y,hy⟩ := (h z).mpr hz
      refine ⟨y,?_⟩
      apply (isRegular_iff_mem_nonZeroDivisors.mpr hreg).1
      calc
        t * c^(n+1) = (c^n*t)*c := by ring
        _ = t*(t^n*y) := by rw [he,mul_assoc,hy]; ring
    induction n with
    | zero => exact ⟨t,ht',by simp⟩
    | succ n ih =>
      obtain ⟨z,hz,he⟩ := ih
      obtain ⟨u,hu⟩ := (h z).mpr hz
      refine ⟨u,?_,?_⟩
      · by_contra hnu
        exact hn z hz u hnu hu
      · rw [pow_succ',mul_assoc,he,pow_succ,mul_assoc,← hu]; ring
  obtain ⟨π,hπ,u,hu,he⟩ := hπ
  refine ⟨π,hπ,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy⟩ := (h x).mpr hx
    refine ⟨u,hu,y,?_⟩
    apply (isRegular_iff_mem_nonZeroDivisors.mpr hreg).1
    calc
      t * (x*u) = x*(t*u) := by ring
      _ = π*(x*c) := by rw [← he]; ring
      _ = t*(π*y) := by rw [hy]; ring
  let f := minpoly (Polynomial K) π
  have hf : algebraMap (Polynomial K) N (f.coeff f.natDegree) ∉ P := by
    rw [Polynomial.coeff_natDegree,show f.leadingCoeff = 1 from
      minpoly.monic (IsIntegral.of_finite (Polynomial K) π),map_one]
    exact hP.one_notMem
  obtain ⟨e,he',v,hv,hv'⟩ := div_at_prime hπ ht ht' hf
  rw [show Polynomial.aeval π f = 0 from minpoly.aeval (Polynomial K) π,zero_sub,dvd_neg] at hv'
  have hsome : ∃ i : ℕ, ∃ w ∉ P, t ∣ π^i*w := ⟨e,v,hv,hv'⟩
  let i := Nat.find hsome
  obtain ⟨w,hw,z,hz⟩ := Nat.find_spec hsome
  change π^i*w = t*z at hz
  have hi : 0 < i := by
    by_contra! hi
    apply hw
    have H : π^i*w ∈ P := by rw [show π^i*w = t*z from hz]; exact P.mul_mem_right z ht'
    simpa [show i = 0 by omega] using H
  have hip : i < p := (Nat.find_min' hsome ⟨v,hv,hv'⟩).trans_lt
    (he'.trans_lt ((minpoly.natDegree_le π).trans_lt hsize))
  refine ⟨i,hi,hip,z,?_,w,hw,hz.symm⟩
  intro hzp
  obtain ⟨y,hy⟩ := (h z).mpr hzp
  apply Nat.find_min hsome (show i-1 < i by omega)
  refine ⟨w*u,hP.mul_notMem hw hu,y,?_⟩
  apply (isRegular_iff_mem_nonZeroDivisors.mpr hreg).1
  calc
    t * (π^(i-1)*(w*u)) = (π^(i-1)*w)*(t*u) := by ring
    _ = (π^(i-1+1)*w)*c := by rw [← he]; ring
    _ = t*(t*y) := by rw [Nat.sub_add_cancel hi,hz,mul_assoc,hy]
end tame

section diff
variable {K N T : Type} [Field K] [CommRing N] [CommRing T] [Algebra (Polynomial K) N]
variable {p : ℕ} [CharP K p] {P : Ideal N} [hP : P.IsPrime]

theorem small_cast (K : Type) [Field K] [CharP K p] [Algebra (Polynomial K) N]
    {e : ℕ} (he : 0 < e) (hep : e < p) : (e : N) ∉ P := by
  have h : (e : K) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_of_pos_of_lt he hep
  have hu := (isUnit_iff_ne_zero.mpr h).map ((algebraMap (Polynomial K) N).comp Polynomial.C)
  rw [map_natCast] at hu
  exact fun hx => hP.ne_top (P.eq_top_of_isUnit_mem hx hu)

set_option maxHeartbeats 800000 in
theorem simple_mod {x : N} {f : Polynomial (Polynomial K)} {n : ℕ}
    (hn : n < p) (hd : f.natDegree ≤ n) (hc : algebraMap (Polynomial K) N (f.coeff n) ∉ P)
    (hf : Polynomial.aeval x f ∈ P) :
    ∃ g : Polynomial (Polynomial K), Polynomial.aeval x g ∈ P ∧ Polynomial.aeval x g.derivative ∉ P := by
  induction n generalizing f with
  | zero =>
    have e := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)
    apply False.elim
    apply hc
    rwa [e,Polynomial.aeval_C] at hf
  | succ n ih =>
    by_cases h : Polynomial.aeval x f.derivative ∈ P
    · apply ih (Nat.lt_of_succ_lt hn) ((Polynomial.natDegree_derivative_le _).trans
        (Nat.sub_le_sub_right hd 1)) _ h
      rw [Polynomial.coeff_derivative,← Nat.cast_succ,map_mul,map_natCast]
      exact hP.mul_notMem hc (small_cast K (Nat.succ_pos _) hn)
    exact ⟨f,hf,h⟩

def Stable (φ : N →+* T) (C : AddSubgroup T) :=
  ∀ (x : N) (y : T), y ∈ C → φ x*y ∈ C

variable {φ : N →+* T} {d : N →+ T} {C : AddSubgroup T}
    (hs : Stable φ C)
    (hd : ∀ x y, d (x*y) = φ x*d y + φ y*d x)
    {α : T} (hα : ∀ x ∈ P, ∀ y, α * φ x * d y ∈ C)

include hs hd in
theorem diff_poly (ha : ∀ a : (Polynomial K), α*d (algebraMap (Polynomial K) N a) ∈ C)
    (x : N) (f : Polynomial (Polynomial K)) :
    α*(d (Polynomial.aeval x f) - φ (Polynomial.aeval x f.derivative)*d x) ∈ C := by
  induction f using Polynomial.induction_on with
  | C a => simpa using ha a
  | add f g hf hg =>
    simp only [map_add]
    convert C.add_mem hf hg using 1
    ring
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,Polynomial.derivative_mul,Polynomial.derivative_X]
    simp only [map_add,map_mul,Polynomial.aeval_X,mul_one]
    rw [hd]
    convert hs x _ ih using 1
    simp only [map_mul]
    ring

include hs hα in
theorem undo_scale [hM : P.IsMaximal] {u x : N} (hu : u ∉ P)
    (h : α * φ u * d x ∈ C) : α * d x ∈ C := by
  obtain ⟨y,i,hi,e⟩ := hM.exists_inv hu
  have H := C.add_mem (hs y _ h) (hα i hi x)
  convert H using 1
  calc
    α * d x = α * φ (y*u+i) * d x := by rw [e,map_one,mul_one]
    _ = _ := by rw [map_add,map_mul]; ring

include hd in
theorem diff_power (x : N) (e : ℕ) : d (x^e) = (e : T)*φ x^e.pred*d x := by
  have h1 : d 1 = 0 := by
    have h := hd 1 1
    rw [one_mul,map_one φ,one_mul] at h
    exact (add_left_cancel (show d 1 + d 1 = d 1 + 0 by rw [add_zero]; exact h.symm))
  induction e with
  | zero => simp [h1]
  | succ e ih =>
    rw [pow_succ,hd,ih,map_pow,Nat.pred_succ,Nat.cast_succ]
    cases e with
    | zero => simp
    | succ n => rw [Nat.pred_succ,pow_succ]; ring


open scoped nonZeroDivisors
variable [Module.Finite (Polynomial K) N] [Module.Free (Polynomial K) N] (hsize : Module.finrank (Polynomial K) N < p)
  {t : N} (ht : algebraMap (Polynomial K) N Polynomial.X = t) (ht' : t ∈ P) (hreg : t ∈ N⁰)
  (hcl : ClosedAt t) (hu : IsUnit (φ t)) (htd : d t = 0)

include hs hd hα hsize ht ht' hreg hcl hu htd in
set_option maxHeartbeats 800000 in
theorem diff_prime [P.IsMaximal] (x : N) (hx : x ∈ P) : α*d x ∈ C := by
  obtain ⟨π,hπ,hdiv,e,he,hep,u,hu',v,hv,h⟩ := tame hsize ht ht' hreg hcl
  have hφ := congrArg φ h
  rw [map_mul,map_mul,map_pow] at hφ
  have hδ := congrArg d h
  rw [hd,hd,htd,mul_zero,add_zero,diff_power hd,map_pow] at hδ
  have hπ' : α*d π ∈ C := by
    apply undo_scale hs hα (hP.mul_notMem (small_cast K he hep) (hP.mul_notMem hu' hv))
    have eq : α * φ ((e:N)*(u*v)) * d π =
        α * φ (π*v) * d u - α * φ (π*u) * d v := by
      apply hu.mul_right_inj.mp
      simp only [map_mul,map_natCast]
      have hpow : φ π ^ e.pred * φ π = φ π ^ e := by
        rw [← pow_succ]
        exact congrArg (fun n : ℕ => φ π ^ n) (Nat.succ_pred_eq_of_pos he)
      calc
        _ = α*φ v*(e:T)*(φ t*φ u)*d π := by ring
        _ = α*φ v*(e:T)*(φ π^e*φ v)*d π := by rw [hφ]
        _ = α*φ π*φ v*(φ t*d u) - α*φ π*(φ t*φ u)*d v := by
          rw [hδ,hφ]
          linear_combination -α * φ v ^ 2 * (e:T) * d π * hpow
        _ = _ := by ring
    rw [eq]
    exact C.sub_mem (hα _ (P.mul_mem_right v hπ) u) (hα _ (P.mul_mem_right u hπ) v)
  obtain ⟨w,hw,z,hz⟩ := hdiv x hx
  apply undo_scale hs hα hw
  have hh := congrArg d hz
  rw [hd,hd] at hh
  convert C.sub_mem (C.add_mem (hα π hπ z) (hs z _ hπ')) (hα x hx w) using 1
  linear_combination α * hh

include hs hd hα hsize ht ht' hreg hcl hu htd in
set_option maxHeartbeats 800000 in
theorem diff_all [P.IsMaximal] (ha : ∀ a : (Polynomial K), α*d (algebraMap (Polynomial K) N a) ∈ C)
    (x : N) : α*d x ∈ C := by
  let f := minpoly (Polynomial K) x
  have h : algebraMap (Polynomial K) N (f.coeff f.natDegree) ∉ P := by
    rw [Polynomial.coeff_natDegree,show f.leadingCoeff = 1 from
      minpoly.monic (IsIntegral.of_finite (Polynomial K) x),map_one]
    exact hP.one_notMem
  obtain ⟨g,hg,hg'⟩ := simple_mod (x := x) ((minpoly.natDegree_le x).trans_lt hsize)
    le_rfl h (by rw [show Polynomial.aeval x f = 0 from minpoly.aeval (Polynomial K) x]; exact P.zero_mem)
  apply undo_scale hs hα hg'
  have hh := diff_prime hs hd hα hsize ht ht' hreg hcl hu htd _ hg
  convert C.sub_mem hh (diff_poly hs hd ha x g) using 1
  ring
end diff


section ideal_diff
open scoped nonZeroDivisors
variable {K N T : Type} [Field K] [CommRing N] [CommRing T] [Algebra (Polynomial K) N]
variable {p : ℕ} [CharP K p] [Module.Finite (Polynomial K) N] [Module.Free (Polynomial K) N]
  {φ : N →+* T} {d : N →+ T} {C B : AddSubgroup T}

def testIdeal {β : Type} (v : β → T) (hs : Stable φ C) : Ideal N where
  carrier := {z | ∀ i, φ z * v i ∈ C}
  add_mem' := by
    intro a b ha hb i
    rw [map_add,add_mul]; exact C.add_mem (ha i) (hb i)
  zero_mem' := by intro i; simp
  smul_mem' := by
    intro a b hb i
    rw [smul_eq_mul,map_mul,mul_assoc]
    exact hs a _ (hb i)

set_option maxHeartbeats 800000 in
theorem main_diff (hs : Stable φ C) (hb : Stable φ B)
    (hd : ∀ x y, d (x*y) = φ x*d y + φ y*d x)
    (hsize : Module.finrank (Polynomial K) N < p)
    {t : N} (ht : algebraMap (Polynomial K) N Polynomial.X = t) (hreg : t ∈ N⁰)
    (hcl : ClosedAt t) (hu : IsUnit (φ t)) (htd : d t = 0)
    (ha : ∀ a : (Polynomial K), d (algebraMap (Polynomial K) N a) ∈ C)
    (hclear : ∃ v : ℕ, ∀ y : N, φ (t^v)*d y ∈ C)
    (hsm : ∀ r ∈ (Ideal.span {t}).radical, ∀ y ∈ C, φ r * y ∈ B)
    (x : N) (hx : x ∈ (Ideal.span {t}).radical) : d x ∈ B := by
  classical
  let : IsNoetherianRing N := IsNoetherianRing.of_finite (Polynomial K) N
  subst t
  let t := algebraMap (Polynomial K) N Polynomial.X
  let J := testIdeal d hs
  have hJ : J = ⊤ := by
    by_contra hne
    obtain ⟨P,hP,h⟩ := J.exists_le_maximal hne
    have hr : t ∈ J.radical := hclear
    have hm : t ∈ P := (show J.radical ≤ P from
      hP.isPrime.isRadical.radical_le_iff.mpr h) hr
    obtain ⟨z,hz,hz'⟩ := colon_witness (minimal_above P hm J h hr)
    have hα : ∀ x ∈ P, ∀ y, φ z * φ x * d y ∈ C := by
      intro x hx y
      rw [← map_mul,mul_comm z]
      exact (show x*z ∈ J from (hz' x).mpr hx) y
    exact hz (diff_all hs hd hα hsize rfl hm hreg hcl hu htd (fun a => hs z _ (ha a)))
  have hall : ∀ y, d y ∈ C := by
    have hj : ∀ y, φ 1 * d y ∈ C := (show (1 : N) ∈ J by rw [hJ]; trivial)
    simpa using hj
  let I := (Ideal.span {t}).radical
  let L := testIdeal (fun _ : Unit => d x) hb
  have hi : I ≤ L := fun r hr _ => hsm r hr _ (hall x)
  have hl : L = ⊤ := by
    by_contra hn
    obtain ⟨P,hP,h⟩ := L.exists_le_maximal hn
    have ht' : t ∈ I := Ideal.le_radical (Ideal.mem_span_singleton_self _)
    have hm := h (hi ht')
    obtain ⟨z,hz,hz'⟩ := colon_witness (minimal_above P hm I (hi.trans h) (Ideal.le_radical ht'))
    have hα : ∀ a ∈ P, ∀ y, φ z * φ a * d y ∈ B := by
      intro a ha y
      rw [← map_mul,mul_comm z]
      exact hsm _ ((hz' a).mpr ha) _ (hall y)
    have hx' : x ∈ P := h (hi hx)
    have hzL : z ∈ L := fun _ => diff_prime hb hd hα hsize rfl hm hreg hcl hu htd x hx'
    apply hz
    have hz2 := (hz' z).mpr (h hzL)
    exact (Ideal.radical_isRadical (Ideal.span {t})) (show z ∈ I.radical from ⟨2,by rwa [sq]⟩)
  have h1 : φ 1 * d x ∈ B := (show (1:N) ∈ L by rw [hl]; trivial) ()
  simpa using h1
end ideal_diff


section norm
open scoped nonZeroDivisors
variable {A F U : Type} [CommRing A] [IsDomain A] [Field F] [Algebra A F]
  [IsFractionRing A F] [CommRing U] [Algebra F U] [Algebra A U] [IsScalarTower A F U]

set_option maxHeartbeats 800000 in
theorem sep_small {p : ℕ} [CharP F p] {L : Type} [Field L] [Algebra F L]
    [Module.Finite F L] (h : Module.finrank F L < p) : Algebra.IsSeparable F L := by
  constructor
  intro x
  rcases Polynomial.separable_or p (minpoly.irreducible (IsIntegral.of_finite F x)) with
    hs | ⟨_,g,hg,he⟩
  · exact hs
  have hn := (minpoly.natDegree_le x).trans_lt h
  rw [← he,Polynomial.natDegree_expand] at hn
  exact False.elim (hn.not_ge (Nat.le_mul_of_pos_left _ hg.natDegree_pos))

set_option maxHeartbeats 800000 in
theorem norm_finite (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [IsNoetherianRing A] [Algebra A F] [IsFractionRing A F]
    [Algebra A U] [IsScalarTower A F U] [IsReduced U]
    [Module.Finite F U] {p : ℕ} [CharP F p] (h : Module.finrank F U < p) :
    Module.Finite A (integralClosure A U) := by
  classical
  let : IsArtinianRing U := isArtinian_of_tower F inferInstance
  let L := fun i : MaximalSpectrum U => U ⧸ i.asIdeal
  let B := fun i : MaximalSpectrum U => integralClosure A (L i)
  have hB (i : MaximalSpectrum U) : IsNoetherian A (B i) := by
    let : Field (L i) := Ideal.Quotient.field _
    have hl : Module.finrank F (L i) ≤ Module.finrank F U :=
      LinearMap.finrank_le_finrank_of_surjective (f := (Ideal.Quotient.mkₐ F i.asIdeal).toLinearMap)
        (Ideal.Quotient.mkₐ_surjective F _)
    let := sep_small (hl.trans_lt h)
    exact IsIntegralClosure.isNoetherian A F (L i) (B i)
  let f : (integralClosure A U) →ₗ[A] ∀ i, B i :=
    LinearMap.pi fun i => (Ideal.Quotient.mkₐ A i.asIdeal).mapIntegralClosure.toLinearMap
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply (IsArtinianRing.equivPi U).injective
    funext i
    exact congrArg (fun z : B i => z.val) (congrFun hxy i)
  let := isNoetherian_of_injective f hf
  infer_instance

theorem unit_base (F : Type) [Field F] [Algebra A F] [IsFractionRing A F]
    [Algebra F U] [IsScalarTower A F U] {t : A} (h : t ≠ 0) :
    IsUnit (algebraMap A U t) := by
  rw [IsScalarTower.algebraMap_apply A F U]
  exact (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective A F)).mpr h)).map _

theorem norm_free (F : Type) [Field F] [Algebra A F] [IsFractionRing A F]
    [Algebra F U] [IsScalarTower A F U] : Module.IsTorsionFree A U := by
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  intro a x h
  by_cases ha : a = 0
  · exact Or.inl ha
  rw [Algebra.smul_def] at h
  exact Or.inr ((unit_base F ha).mul_right_eq_zero.mp h)

set_option maxHeartbeats 800000 in
theorem norm_rank (A : Type) [CommRing A] [IsDomain A] [Algebra A F] [IsFractionRing A F]
    [Algebra A U] [IsScalarTower A F U] [Module.Finite F U]
    [Module.Finite A (integralClosure A U)] [Module.Free A (integralClosure A U)] :
    Module.finrank A (integralClosure A U) ≤ Module.finrank F U := by
  let b := Module.Free.chooseBasis A (integralClosure A U)
  rw [Module.finrank_eq_card_basis b]
  have h := b.linearIndependent.map' (integralClosure A U).val.toLinearMap
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  exact ((LinearIndependent.iff_fractionRing A F).mp h).fintype_card_le_finrank


set_option maxHeartbeats 800000 in
theorem norm_closed [IsNoetherianRing A] [Module.Finite A (integralClosure A U)]
    (t : integralClosure A U) (hu : IsUnit (t : U)) : ClosedAt t := by
  let N := integralClosure A U
  intro c hc
  obtain ⟨y,hy⟩ := (hu.dvd : (t : U) ∣ (c : U))
  have hpow (n : ℕ) : (t : U)*y^n ∈ N := by
    cases n with
    | zero => rw [pow_zero,mul_one]; exact t.property
    | succ n =>
      obtain ⟨z,hz⟩ := hc n
      have h : (c : U)^(n+1) = (t : U)^n*(z : U) := congrArg Subtype.val hz
      rw [hy,mul_pow,pow_succ (t:U),mul_assoc] at h
      rw [(hu.pow _).mul_right_inj.mp h]
      exact z.property
  let B := Algebra.adjoin A ({y} : Set U)
  have hm (x : B) : (t:U)*x.val ∈ N := by
    have hx : x.val ∈ (Algebra.adjoin A ({y} : Set U)).toSubmodule := x.property
    rw [Algebra.adjoin_eq_span,← Submonoid.powers_eq_closure] at hx
    generalize x.val = w at hx ⊢
    induction hx using Submodule.span_induction with
    | mem z h => obtain ⟨n,rfl⟩ := h; exact hpow n
    | zero => simp
    | add z w _ _ hz hw => rw [mul_add]; exact N.add_mem hz hw
    | smul a z _ hz => rw [mul_smul_comm]; exact N.smul_mem hz _
  let f : B →ₗ[A] N :=
    { toFun := fun x => ⟨_,hm x⟩
      map_add' := fun x y => Subtype.ext (mul_add (t:U) x.val y.val)
      map_smul' := fun a x => Subtype.ext (mul_smul_comm a (t:U) x.val) }
  have hf : Function.Injective f := fun x y h =>
    Subtype.ext (hu.mul_right_inj.mp (congrArg Subtype.val h))
  let := isNoetherian_of_injective f hf
  have hfg : B.toSubmodule.FG := Module.Finite.iff_fg.mp (inferInstance : Module.Finite A B)
  have hy' : y ∈ N := IsIntegral.of_mem_of_fg B hfg _ (Algebra.subset_adjoin rfl)
  exact ⟨⟨y,hy'⟩,Subtype.ext hy⟩
end norm


section safe
open scoped nonZeroDivisors
open Filter
variable {K R T : Type} [Field K] [CommRing R] [CommRing T]
variable [Algebra (Polynomial K) R] [Algebra R T] [Algebra (Polynomial K) T] [IsScalarTower (Polynomial K) R T]

theorem split_denom {a : (Polynomial K)} (ha : a ∈ (Polynomial K)⁰) :
    ∃ n : ℕ, ∃ g : (Polynomial K), IsCoprime Polynomial.X g ∧ a = Polynomial.X^n*g := by
  obtain ⟨g,hg,hh⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd a
    (mem_nonZeroDivisors_iff_ne_zero.mp ha) 0
  simp only [map_zero,sub_zero] at hg hh
  exact ⟨_,g,(Polynomial.irreducible_X.isCoprime_or_dvd _).resolve_right hh,hg⟩

def safe (K R T : Type) [Field K] [CommRing R] [CommRing T]
    [Algebra (Polynomial K) R] [Algebra R T] : AddSubgroup T where
  carrier := {x | ∃ g : Polynomial K, IsCoprime Polynomial.X g ∧
    ∃ y : R, algebraMap R T (algebraMap (Polynomial K) R g) * x = algebraMap R T y}
  zero_mem' := ⟨1,isCoprime_one_right,0,by simp⟩
  add_mem' := by
    rintro x y ⟨a,ha,u,hu⟩ ⟨b,hb,v,hv⟩
    let m := algebraMap (Polynomial K) R
    let r := algebraMap R T
    refine ⟨a*b,ha.mul_right hb,m b*u + m a*v,?_⟩
    change r (m (a*b)) * (x+y) = r _
    change r (m a) * x = r u at hu
    change r (m b) * y = r v at hv
    rw [map_add,map_mul,map_mul,map_mul,map_mul,← hu,← hv]
    ring
  neg_mem' := by
    rintro x ⟨a,ha,u,hu⟩
    exact ⟨a,ha,-u,by rw [mul_neg,hu,map_neg]⟩

theorem safe_in (K : Type) [Field K] [Algebra (Polynomial K) R] (r : R) :
    (algebraMap R T) r ∈ safe K R T := ⟨1,isCoprime_one_right,r,by simp⟩

theorem safe_mul {x y : T} (hx : x ∈ safe K R T) (hy : y ∈ safe K R T) :
    x*y ∈ safe K R T := by
  obtain ⟨a,ha,u,hu⟩ := hx
  obtain ⟨b,hb,v,hv⟩ := hy
  refine ⟨a*b,ha.mul_right hb,u*v,?_⟩
  rw [map_mul,map_mul,map_mul,← hu,← hv]
  ring

variable [IsLocalization (Algebra.algebraMapSubmonoid R (Polynomial K)⁰) T]

set_option maxHeartbeats 800000 in
theorem safe_eventually (x : T) :
    ∀ᶠ n : ℕ in atTop, ((algebraMap R T) ((algebraMap (Polynomial K) R) Polynomial.X))^n*x ∈ safe K R T := by
  obtain ⟨⟨y,⟨_,a,ha,rfl⟩⟩,he⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid R (Polynomial K)⁰) x
  change x * (algebraMap R T) ((algebraMap (Polynomial K) R) a) = (algebraMap R T) y at he
  obtain ⟨m,g,hg,rfl⟩ := split_denom ha
  rw [map_mul,map_pow,map_mul,map_pow] at he
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨g,hg,((algebraMap (Polynomial K) R) Polynomial.X)^i*y,?_⟩
  rw [map_mul,map_pow,← he,pow_add]
  ring

set_option maxHeartbeats 800000 in
theorem safe_contract {x : R} (hreg : (algebraMap (Polynomial K) R) Polynomial.X ∈ R⁰)
    {y : T} (hy : y ∈ safe K R T) (hx : (algebraMap R T) x = (algebraMap R T) ((algebraMap (Polynomial K) R) Polynomial.X)*y) :
    (algebraMap (Polynomial K) R) Polynomial.X ∣ x := by
  obtain ⟨g,hg,v,hv⟩ := hy
  have he : (algebraMap R T) ((algebraMap (Polynomial K) R) g*x) = (algebraMap R T) ((algebraMap (Polynomial K) R) Polynomial.X*v) := by
    rw [map_mul,map_mul,hx,← hv,mul_left_comm]
  obtain ⟨⟨_,a,ha,rfl⟩,e⟩ := (IsLocalization.eq_iff_exists (Algebra.algebraMapSubmonoid R (Polynomial K)⁰) T).mp he
  change (algebraMap (Polynomial K) R) a * ((algebraMap (Polynomial K) R) g*x) = (algebraMap (Polynomial K) R) a * ((algebraMap (Polynomial K) R) Polynomial.X*v) at e
  obtain ⟨n,b,hb,rfl⟩ := split_denom ha
  rw [map_mul,map_pow,mul_assoc,mul_assoc] at e
  have hh := (isRegular_iff_mem_nonZeroDivisors.mpr (pow_mem hreg n)).1 e
  apply ((hb.mul_right hg).map (algebraMap (Polynomial K) R)).dvd_of_dvd_mul_left
  rw [map_mul,mul_assoc,hh]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
end safe


section Lattice
open Filter
open scoped nonZeroDivisors
variable {A N T : Type} [CommRing A] [CommRing N] [CommRing T]
variable [Algebra A N] [Module.Finite A N] [Module.Free A N]

set_option maxHeartbeats 800000 in
theorem clear_basis (A : Type) [CommRing A] [Algebra A N] [Module.Finite A N]
    [Module.Free A N] {s : T} {S : AddSubgroup T}
    (h : ∀ x : T, ∀ᶠ n : ℕ in atTop, s^n*x ∈ S) (f : N →+ T)
    (hm : ∀ n : ℕ, ∀ a : A, ∀ x : N, s^n*f x ∈ S → s^n*f (a • x) ∈ S) :
    ∃ n : ℕ, ∀ x, s^n*f x ∈ S := by
  let b := Module.Free.chooseBasis A N
  obtain ⟨n,hn⟩ := (eventually_all.mpr (fun i => h (f (b i)))).exists
  refine ⟨n,?_⟩
  intro x
  have hx : x ∈ Submodule.span A (Set.range b) := by rw [b.span_eq]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨i,rfl⟩ := hy; exact hn i
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,mul_add]; exact S.add_mem hx hy
  | smul a x _ hx => exact hm n a x hx

def hull (σ : N →+* T) (a : T) (S : AddSubgroup T) : AddSubgroup T where
  carrier := {x | ∀ y, a*σ y*x ∈ S}
  zero_mem' := by intro y; simp
  add_mem' := by
    intro x y hx hy z
    rw [mul_add]; exact S.add_mem (hx z) (hy z)
  neg_mem' := by
    intro x hx z
    rw [mul_neg]; exact S.neg_mem (hx z)

theorem hull_stable {φ σ : N →+* T} (hφ : ∀ x : N, ∃ y, φ x = σ y) (a : T)
    (S : AddSubgroup T) : Stable φ (hull σ a S) := by
  intro x y hy z
  obtain ⟨w,hw⟩ := hφ x
  rw [hw,← mul_assoc,mul_assoc a,← map_mul]
  exact hy (z*w)

set_option maxHeartbeats 800000 in
theorem lattice_diff {K : Type} [Field K] [Algebra (Polynomial K) N]
    [Module.Finite (Polynomial K) N] [Module.Free (Polynomial K) N]
    {p : ℕ} [CharP K p] [Fact p.Prime] (hsize : Module.finrank (Polynomial K) N < p)
    {t : N} (ht : algebraMap (Polynomial K) N Polynomial.X = t)
    (hreg : t ∈ N⁰) (hcl : ClosedAt t)
    {s : T} (hu : IsUnit s) (S : AddSubgroup T) (hs : s ∈ S)
    (hm : ∀ x ∈ S, ∀ y ∈ S, x*y ∈ S)
    (hc : ∀ x : T, ∀ᶠ n : ℕ in atTop, s^n*x ∈ S)
    (σ : N →+* T) (ha : ∀ a : Polynomial K, σ (algebraMap (Polynomial K) N a) ∈ S)
    {b : ℕ} (hb : 0 < b) (htσ : σ t = s^b) :
    ∀ᶠ i : ℕ in atTop, ∀ (φ : N →+* T), (∀ x, φ x = σ (x^(p^i))) →
      ∀ d : N →+ T, (∀ x y, d (x*y) = φ x*d y + φ y*d x) → d t = 0 →
        (∀ a : Polynomial K, d (algebraMap (Polynomial K) N a) ∈ S) →
        ∀ x ∈ (Ideal.span {t}).radical, ∃ y ∈ S, s*y = d x := by
  classical
  let : IsNoetherianRing N := IsNoetherianRing.of_finite (Polynomial K) N
  obtain ⟨c,hc'⟩ := clear_basis (Polynomial K) hc σ.toAddMonoidHom (by
    intro n a x h
    change s^n * σ (a • x) ∈ S
    rw [Algebra.smul_def,map_mul,mul_left_comm]
    exact hm _ (ha a) _ h)
  let C := hull σ (s^c) S
  have hSC : S ≤ C := fun x hx y => hm _ (hc' y) x hx
  let L := S.map (AddMonoidHom.mulLeft s)
  let B := hull σ 1 L
  let I := Ideal.span {t}
  obtain ⟨n,hn⟩ := I.exists_radical_pow_le_of_fg (IsNoetherian.noetherian I.radical)
  have pp := (Fact.out : p.Prime)
  have htend := tendsto_pow_atTop_atTop_of_one_lt pp.one_lt
  obtain ⟨r,hr⟩ := (htend.eventually (eventually_ge_atTop n)).exists
  obtain ⟨m,hm'⟩ := (htend.eventually (eventually_gt_atTop c)).exists
  filter_upwards [eventually_ge_atTop (r+m)] with i hi
  intro φ hφ d hd hdt hdA x hx
  have hf : ∀ a, ∃ z, φ a = σ z := fun a => ⟨_,hφ a⟩
  have hC : Stable φ C := hull_stable hf _ _
  have hB : Stable φ B := hull_stable hf _ _
  have hφt : φ t = s^(b*p^i) := by rw [hφ,map_pow,htσ,pow_mul]
  have hclear : ∃ v : ℕ, ∀ y : N, φ (t^v)*d y ∈ C := by
    have hce (y : T) : ∀ᶠ k : ℕ in atTop, (φ t)^k*y ∈ C := by
      have ht' : Tendsto (fun k : ℕ => b*p^i*k) atTop atTop :=
        tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k (Nat.mul_pos hb (pow_pos pp.pos i))) tendsto_id
      filter_upwards [ht'.eventually (hc y)] with k hk
      rw [hφt,← pow_mul]
      exact hSC hk
    obtain ⟨v,hv⟩ := clear_basis (Polynomial K) hce d (by
      intro k a y hy
      rw [Algebra.smul_def,hd,mul_add,mul_left_comm,mul_left_comm _ (φ y)]
      exact C.add_mem (hC _ _ hy) (hC _ _ (by rw [← map_pow]; exact hC _ _ (hSC (hdA a)))))
    exact ⟨v,fun y => by rw [map_pow]; exact hv y⟩
  have hsm : ∀ z ∈ I.radical, ∀ y ∈ C, φ z*y ∈ B := by
    intro z hz y hy u
    obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp
      (show z^(p^r) ∈ I from hn ((Ideal.pow_le_pow_right hr) (Ideal.pow_mem_pow hz _)))
    have hle : c < b*p^(i-r) := lt_of_lt_of_le
      (lt_of_lt_of_le (show c < p^m from hm') (Nat.pow_le_pow_right pp.pos (by omega)))
      (Nat.le_mul_of_pos_left _ hb)
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hle
    have eq : φ z = s^(c+1+k)*σ (w^(p^(i-r))) := by
      rw [hφ,show i = r+(i-r) from (Nat.add_sub_of_le (by omega)).symm,pow_add,pow_mul,hw,mul_pow,
        map_mul,map_pow,htσ,← pow_mul]
      rw [Nat.add_sub_cancel_left,show b*p^(i-r) = c+1+k from hk]
    let v := w^(p^(i-r))
    refine ⟨s^k*(s^c*σ (u*v)*y),?_,?_⟩
    · have hpw (l : ℕ) : s^l ∈ S := by
        induction l with
        | zero => simpa using ha 1
        | succ l ih => rw [pow_succ]; exact hm _ ih _ hs
      exact hm _ (hpw k) _ (hy (u*v))
    · change s*(s^k*(s^c*σ (u*v)*y)) = 1*σ u*(φ z*y)
      rw [eq,map_mul,pow_add,pow_succ]
      dsimp [v]; ring
  have h := main_diff hC hB hd hsize ht hreg hcl (by rw [hφt]; exact hu.pow _)
    hdt (fun a => hSC (hdA a)) hclear hsm x hx
  have hh : 1*σ 1*d x ∈ L := h 1
  rw [map_one,one_mul,one_mul] at hh
  exact hh
end Lattice


section extend
variable {R T : Type} [CommRing R] [CommRing T]
def jet_map (g : R →+* T) : Jet R →+* Jet T where
  toFun x := (g x.fst,g x.snd)
  map_zero' := TrivSqZeroExt.ext (map_zero g) (map_zero g)
  map_one' := TrivSqZeroExt.ext (map_one g) (map_zero g)
  map_add' x y := TrivSqZeroExt.ext (map_add g _ _) (map_add g _ _)
  map_mul' x y := by
    apply TrivSqZeroExt.ext (map_mul g _ _)
    let a : Jet T := (g x.fst,g x.snd)
    let b : Jet T := (g y.fst,g y.snd)
    change g (x*y).snd = (a*b).snd
    rw [TrivSqZeroExt.snd_mul,TrivSqZeroExt.snd_mul]
    simp only [op_smul_eq_smul,smul_eq_mul,map_add,map_mul]
    rfl

variable {p : ℕ} [Fact p.Prime] [CharP T p] (M : Submonoid R) [Algebra R T]
    [IsLocalization M T]
include M in
set_option maxHeartbeats 800000 in
theorem extend_jet {j : ℕ} (hz : ∀ x : T, IsNilpotent x → x^p^j = 0)
    (E : R →+* Jet R) (hf : ∀ x, (E x).fst = x^p^j)
    (hn : ∀ x, IsNilpotent x → (E x).snd = 0) :
    ∃ D : (T ⧸ nilradical T) →+* Jet T, (∀ x, (D ((Ideal.Quotient.mk (nilradical T)) x)).fst = x^p^j) ∧
      ∀ r, (D ((Ideal.Quotient.mk (nilradical T)) ((algebraMap R T) r))).snd = (algebraMap R T) (E r).snd := by
  have hh : ∀ x, ((jet_map (algebraMap R T)).comp E x).fst = (algebraMap R T) x ^ p^j := by
    intro x
    change (algebraMap R T) (E x).fst = _
    rw [hf,map_pow]
  obtain ⟨G,hG,hG'⟩ := jet_loc M _ hh
  have hE (r : R) : (G ((algebraMap R T) r)).snd = (algebraMap R T) (E r).snd := by rw [hG]; rfl
  have hn' (x : T) (hx : x ∈ nilradical T) : (G x).snd = 0 := by
    have hx0 := hz _ (mem_nilradical.mp hx)
    obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj M x
    change x * (algebraMap R T) b = (algebraMap R T) a at he
    have ha : (algebraMap R T) (a^p^j) = 0 := by rw [map_pow,← he,mul_pow,hx0,zero_mul]
    obtain ⟨c,hc⟩ := (IsLocalization.map_eq_zero_iff M T _).mp ha
    have hc' : IsNilpotent (a*c.val) := by
      refine ⟨p^j,?_⟩
      have hp : 0 < p^j := pow_pos (Fact.out : p.Prime).pos _
      obtain ⟨n,he'⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
      rw [he',mul_pow,pow_succ' c.val,← mul_assoc,mul_comm _ c.val,← he',hc,zero_mul]
    have hh : (G ((algebraMap R T) (a*c.val))).snd = 0 := by rw [hE,hn _ hc',map_zero]
    rw [map_mul,← he,mul_assoc,jmul,hG',hG',hx0,zero_mul,zero_add] at hh
    exact (((IsLocalization.map_units T b).mul (IsLocalization.map_units T c)).pow _).mul_right_eq_zero.mp hh
  obtain ⟨D,hD⟩ := jet_factor (D := G) (fun x hx => (hG' _).trans (hz _ (mem_nilradical.mp hx))) hn'
  exact ⟨D,fun x => by rw [hD,hG'],fun r => by rw [hD,hE]⟩
end extend


section locFin
open scoped nonZeroDivisors
variable {A R F T : Type} [CommRing A] [IsDomain A] [CommRing R] [Algebra A R]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [CommRing T] [Algebra A T] [Algebra R T] [IsScalarTower A R T]
    [Algebra F T] [IsScalarTower A F T]
    [IsLocalization (Algebra.algebraMapSubmonoid R A⁰) T]

theorem gen_fin {β : Type} [Fintype β] {b : β → R}
    (hb : Submodule.span A (Set.range b) = ⊤) : Module.Finite A R :=
  ⟨by rw [← hb]; exact Submodule.fg_span (Set.finite_range b)⟩

set_option maxHeartbeats 800000 in
theorem loc_fin {β : Type} [Fintype β] {b : β → R}
    (hb : Submodule.span A (Set.range b) = ⊤) :
    Module.Finite F T ∧ Module.finrank F T ≤ Fintype.card β := by
  let L := Submodule.span F (Set.range ((algebraMap R T) ∘ b))
  have hc (a : A) : (algebraMap R T) (algebraMap A R a) = algebraMap F T (algebraMap A F a) := by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A F T]
  have hi (x : R) : (algebraMap R T) x ∈ L := by
    have hx : x ∈ Submodule.span A (Set.range b) := by rw [hb]; trivial
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      exact Submodule.subset_span ⟨i,rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact L.add_mem hx hy
    | smul a x _ hx =>
      rw [Algebra.smul_def,map_mul,hc,← Algebra.smul_def]
      exact L.smul_mem _ hx
  have hL : L = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨⟨y,⟨_,a,ha,rfl⟩⟩,e⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid R A⁰) x
    change x * (algebraMap R T) (algebraMap A R a) = (algebraMap R T) y at e
    have hne := (map_ne_zero_iff (algebraMap A F) (IsFractionRing.injective A F)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp ha)
    have h := L.smul_mem (algebraMap A F a)⁻¹ (hi y)
    rwa [Algebra.smul_def,← e,hc,mul_comm x,← mul_assoc,← map_mul,inv_mul_cancel₀ hne,
      map_one,one_mul] at h
  refine ⟨gen_fin hL,?_⟩
  have h : Module.finrank F L ≤ Fintype.card β := finrank_range_le_card (R := F) ((algebraMap R T) ∘ b)
  rwa [hL,finrank_top] at h
end locFin


section proofD
open Filter
open scoped nonZeroDivisors
variable {K R : Type} [Field K] [CommRing R] [Algebra (Polynomial K) R]
  {p : ℕ} [Fact p.Prime] [CharP K p] [CharP R p]

set_option maxHeartbeats 2400000 in
theorem proveD (F T : Type) [Field F] [Algebra (Polynomial K) F] [IsFractionRing (Polynomial K) F]
    [CommRing T] [Algebra (Polynomial K) T] [Algebra R T] [IsScalarTower (Polynomial K) R T]
    [Algebra F T] [IsScalarTower (Polynomial K) F T] [IsLocalization (Algebra.algebraMapSubmonoid R (Polynomial K)⁰) T]
    [Module.Finite (Polynomial K) R] [Module.Finite F T] (hsize : Module.finrank F T < p)
    (hreg : (algebraMap (Polynomial K) R) Polynomial.X ∈ R⁰) :
    ∀ᶠ j in atTop, ∀ E : R →+* Jet R, (∀ x, (E x).fst = x ^ p^j) →
      (∀ x, IsNilpotent x → (E x).snd = 0) → (E ((algebraMap (Polynomial K) R) Polynomial.X)).snd = 0 →
      ∀ x, (∃ n : ℕ, (algebraMap (Polynomial K) R) Polynomial.X ∣ x^n) → (algebraMap (Polynomial K) R) Polynomial.X ∣ (E x).snd := by
  classical
  let ρ := algebraMap R T
  let S := safe K R T
  let t := (algebraMap (Polynomial K) R) Polynomial.X
  let s := ρ t
  have hcon (x : R) (hx : ∃ y ∈ S, s*y = ρ x) : t ∣ x := by
    obtain ⟨y,hy,he⟩ := hx
    exact safe_contract hreg hy he.symm
  rcases subsingleton_or_nontrivial T with h | h
  · exact Eventually.of_forall fun _ E _ _ _ x _ =>
      hcon _ ⟨0,S.zero_mem,Subsingleton.elim ..⟩
  let U := T ⧸ nilradical T
  let π := Ideal.Quotient.mk (nilradical T)
  let : CharP F p := charP_of_injective_ringHom
    ((algebraMap (Polynomial K) F).comp (Polynomial.C : K →+* (Polynomial K))).injective p
  let : CharP T p := charP_of_injective_ringHom (algebraMap F T).injective p
  let : IsReduced U := (Ideal.isRadical_iff_quotient_reduced _).mp
    (Ideal.radical_isRadical (⊥ : Ideal T))
  let : IsNoetherianRing T := IsNoetherianRing.of_finite F T
  have hU : Module.finrank F U < p :=
    (LinearMap.finrank_le_finrank_of_surjective
      (f := (Ideal.Quotient.mkₐ F (nilradical T)).toLinearMap)
        (Ideal.Quotient.mkₐ_surjective F _)).trans_lt hsize
  let N := integralClosure (Polynomial K) U
  let : Module.Finite (Polynomial K) N := norm_finite (Polynomial K) hU
  let : Module.IsTorsionFree (Polynomial K) U := norm_free F
  let : Module.Free (Polynomial K) N := Module.free_of_finite_type_torsion_free'
  have hN : Module.finrank (Polynomial K) N < p := (norm_rank (Polynomial K) (F := F) (U := U)).trans_lt hU
  let g : R →ₐ[(Polynomial K)] U := (Ideal.Quotient.mkₐ (Polynomial K) _).comp (IsScalarTower.toAlgHom (Polynomial K) R T)
  let z : R →ₐ[(Polynomial K)] N := g.codRestrict N (fun x => (IsIntegral.of_finite (Polynomial K) x).map g)
  have ht : algebraMap (Polynomial K) N Polynomial.X = z t := (z.commutes _).symm
  have hs : IsUnit s := IsLocalization.map_units T (⟨t,Submonoid.mem_map_of_mem (algebraMap (Polynomial K) R)
    (mem_nonZeroDivisors_iff_ne_zero.mpr Polynomial.X_ne_zero)⟩ : (Algebra.algebraMapSubmonoid R (Polynomial K)⁰))
  have htU : IsUnit ((z t).val) := hs.map π
  have htN : z t ∈ N⁰ := by
    rw [mem_nonZeroDivisors_iff_left]
    intro y hy
    exact Subtype.ext (htU.mul_right_eq_zero.mp (congrArg Subtype.val hy))
  have hcl : ClosedAt (z t) := norm_closed _ htU
  obtain ⟨n,hn⟩ := (⊥ : Ideal T).exists_radical_pow_le_of_fg
    (IsNoetherian.noetherian (nilradical T))
  have pp := (Fact.out : p.Prime)
  obtain ⟨j₀,hj₀⟩ := ((tendsto_pow_atTop_atTop_of_one_lt pp.one_lt).eventually
    (eventually_ge_atTop n)).exists
  have hz (j : ℕ) (hj : j₀ ≤ j) (x : T) (hx : IsNilpotent x) : x^p^j = 0 := by
    have hle : n ≤ p^j := le_trans hj₀ (Nat.pow_le_pow_right pp.pos hj)
    exact hn ((Ideal.pow_le_pow_right hle) (Ideal.pow_mem_pow (mem_nilradical.mpr hx) _))
  let σ₀ : U →+* T := Ideal.Quotient.lift (nilradical T) (iterateFrobenius T p j₀)
    (fun x hx => hz j₀ le_rfl x (mem_nilradical.mp hx))
  let σ := σ₀.comp N.val.toRingHom
  have hσ (r : R) : σ (z r) = ρ r ^ p^j₀ := rfl
  have ha (a : (Polynomial K)) : σ (algebraMap (Polynomial K) N a) ∈ S := by
    rw [← z.commutes,hσ,← map_pow]
    exact safe_in K _
  have H := lattice_diff hN ht htN hcl hs S (safe_in K _) (fun _ a _ b => safe_mul a b)
    (fun x => safe_eventually x) σ ha (pow_pos pp.pos _) (hσ t)
  obtain ⟨m,hm⟩ := eventually_atTop.1 H
  filter_upwards [eventually_ge_atTop (j₀+m)] with j hj
  intro E hE hnil hEt x hx
  obtain ⟨D,hD,hD'⟩ := extend_jet (Algebra.algebraMapSubmonoid R (Polynomial K)⁰) (hz j (by omega)) E hE hnil
  let G := D.comp N.val.toRingHom
  let φ := (TrivSqZeroExt.fstHom T T T).toRingHom.comp G
  let d := (TrivSqZeroExt.sndHom T T).toAddMonoidHom.comp G.toAddMonoidHom
  have hφ (y : N) : φ y = σ (y^(p^(j-j₀))) := by
    rw [map_pow]
    change (D y.val).fst = σ₀ y.val ^ _
    obtain ⟨u,hu⟩ := Ideal.Quotient.mk_surjective y.val
    rw [← hu,hD]
    change u^p^j = (u^p^j₀) ^ _
    rw [← pow_mul,← pow_add,Nat.add_sub_of_le (by omega)]
  have hd (r : R) : d (z r) = ρ (E r).snd := hD' _
  have hdA (a : (Polynomial K)) : d (algebraMap (Polynomial K) N a) ∈ S := by
    rw [← z.commutes,hd]
    exact safe_in K _
  apply hcon
  rw [← hd]
  apply hm (j-j₀) (by omega) φ hφ d (jmul G) (by rw [hd,hEt,map_zero]) hdA
  obtain ⟨i,hi⟩ := hx
  exact ⟨i,Ideal.mem_span_singleton.mpr (by rw [← map_pow]; exact map_dvd z hi)⟩

theorem lemmaD (p : ℕ) [Fact p.Prime] : LemmaD p := by
  intro K R _ _ _ _ _ t ht hreg β _ hβ b hb
  subst t
  let F := FractionRing (Polynomial K)
  let T := Localization (Algebra.algebraMapSubmonoid R (Polynomial K)⁰)
  let := gen_fin hb
  obtain ⟨hT,hT'⟩ := loc_fin (F := F) (T := T) hb
  exact proveD F T (hT'.trans_lt hβ) hreg

theorem allbranch (n : ℕ) (w : Fin n → ℕ) (_ : ∀ i, 0 < w i) (N : ℕ) (_ : 0 < N) :
    MainBranch (Fin n) w N := by
  unfold MainBranch
  filter_upwards [eventually_gt_atTop (Fintype.card (Fin n → Fin N))] with p hp
  intro inst I a l hg hq hs hx
  exact branch_of_D (lemmaD p) hp I a l hg hq hs hx
end proofD

end Halperin

theorem OMA.solution :
    type_of% @OMA.S_wp_halperin_conjecture_on_rational_serre_spectral_sequences_of_certain_fibrations.main :=
  Halperin.finish Halperin.allbranch
