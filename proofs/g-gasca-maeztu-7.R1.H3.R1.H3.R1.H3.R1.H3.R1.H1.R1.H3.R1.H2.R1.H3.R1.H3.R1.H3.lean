import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
import Mathlib

section
section
/-!
# Projective comparisons in the defect-one case

Adapted from the proof in lefttosolve2/open-math-agents PR #396481.
The degree-seven statement was adapted by @thatoneguy006. Interpolation
and missing-intersection arguments adapt @drdedge's proof in
lefttosolve2/open-math-agents PR #354602 (Apache-2.0), drawing on
Qiyue Tang, The Gasca–Maeztu conjecture in degree six, Lemmas 2.2 and 2.7.
The irreducibility argument follows @nikcron's Green69 revision in
lefttosolve2/open-math-agents PR #286368 (Apache-2.0).
-/

section
namespace OMA.S_g_gasca_maeztu_7

open scoped Classical

open Finset
abbrev Point := ℝ × ℝ
abbrev Equation := ℝ × ℝ × ℝ
def through (u : Equation) (p : Point) := u.1 * p.1 + u.2.1 * p.2 + u.2.2 = 0

noncomputable def lineSet (X : Finset Point) (u : Equation) := X.filter (through u)

end OMA.S_g_gasca_maeztu_7
end

section

namespace OMA.S_g_gasca_maeztu_7

noncomputable section
open Finset MvPolynomial
open scoped Classical

abbrev Curve := MvPolynomial (Fin 2) ℝ
abbrev DSpace (d : ℕ) := MvPolynomial.restrictTotalDegree (Fin 2) ℝ d
def valAt (p : Point) : Curve →ₐ[ℝ] ℝ := MvPolynomial.aeval ![p.1, p.2]
def form (u : Equation) : Curve :=
  C u.1 * X 0 + C u.2.1 * X 1 + C u.2.2

theorem form_through (u : Equation) (p : Point) :
    valAt p (form u) = 0 ↔ through u p := by
  simp [valAt, form, through]

theorem form_degree (u : Equation) : (form u).totalDegree ≤ 1 := by
  unfold form
  apply (totalDegree_add _ _).trans
  refine max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_
  · exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_mul _ _).trans (by simp)
  · simp

private def exps (d : ℕ) : Set (Fin 2 →₀ ℕ) :=
  {m | m.sum (fun _ e => e) ≤ d}

private theorem exps_iff (d : ℕ) (m : Fin 2 →₀ ℕ) :
    m ∈ exps d ↔ m 0 + m 1 ≤ d := by
  simp only [exps, Set.mem_ofPred_eq]
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]

private def expEquiv (d : ℕ) : ↥(exps d) ≃ (Σ i : Fin (d+1), Fin (i.val+1)) where
  toFun m := ⟨⟨m.1 0 + m.1 1, Nat.lt_succ_of_le ((exps_iff _ _).mp m.2)⟩,
    ⟨m.1 0, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
  invFun ij := ⟨Finsupp.equivFunOnFinite.symm ![ij.2.val, ij.1.val - ij.2.val], by
    rw [exps_iff]
    change ij.2.val + (ij.1.val - ij.2.val) ≤ d
    have := ij.2.isLt
    have := ij.1.isLt
    omega⟩
  left_inv m := by
    ext i
    fin_cases i <;> simp
  right_inv ij := by
    rcases ij with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    have e : j + (i - j) = i := by simp only at hj; omega
    simp [e]
    exact (Fin.heq_ext_iff (by simp [e])).mpr rfl

theorem dim_space (d : ℕ) : Module.finrank ℝ (DSpace d) = (d+2)*(d+1)/2 := by
  let E := expEquiv d
  let : Fintype ↥(exps d) := Fintype.ofEquiv _ E.symm
  change Module.finrank ℝ (restrictSupport ℝ (exps d)) = _
  rw [Module.finrank_eq_card_basis (basisRestrictSupport ℝ (exps d)),
    Fintype.card_congr E, Fintype.card_sigma]
  simp only [Fintype.card_fin, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id]
  simp only [Nat.add_sub_cancel]
  rw [show (d+2)*(d+1) = (d+1)*d + 2*(d+1) by ring]
  omega

end
end OMA.S_g_gasca_maeztu_7
end

section

namespace OMA.S_g_gasca_maeztu_7

noncomputable section
open Finset MvPolynomial
open scoped Classical

def samples (A : Finset Point) (d : ℕ) : DSpace d →ₗ[ℝ] (↥A → ℝ) where
  toFun f p := valAt p.val f.val
  map_add' f g := by
    ext p
    change valAt p.val (f.val + g.val) = _
    exact map_add _ _ _
  map_smul' a f := by
    ext p
    change valAt p.val (a • f.val) = a • valAt p.val f.val
    exact map_smul _ _ _

theorem interpolation_sep {n : ℕ} {A : Finset Point} (h : IsGC n A) (x : ↥A) :
    ∃ q : DSpace n, ∀ y : ↥A, samples A n q y = if y = x then 1 else 0 := by
  obtain ⟨L, _, cov⟩ := h.2 x.val x.property
  let F := ∏ i : Fin n, form (L i)
  have degree : F.totalDegree ≤ n := by
    refine (totalDegree_finsetProd univ (fun i => form (L i))).trans ?_
    simpa using (sum_le_sum (s := (univ : Finset (Fin n)))
      (fun i _ => form_degree (L i)))
  have hx : valAt x.val F ≠ 0 := by
    unfold F
    rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro i _
    exact fun e => (cov x.val x.property).mp ⟨i, (form_through _ _).mp e⟩ rfl
  refine ⟨⟨(valAt x.val F)⁻¹ • F, (mem_restrictTotalDegree _ _ _).mpr
    ((totalDegree_smul_le _ _).trans degree)⟩, ?_⟩
  intro y
  change valAt y.val ((valAt x.val F)⁻¹ • F) = _
  rw [map_smul, smul_eq_mul]
  split_ifs with e
  · subst y
    exact inv_mul_cancel₀ hx
  · obtain ⟨i, hi⟩ := (cov y.val y.property).mpr (fun he => e (Subtype.ext he))
    have z : valAt y.val F = 0 := by
      unfold F
      rw [map_prod]
      exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr hi)
    rw [z, mul_zero]

theorem interpolation_onto {n : ℕ} {A : Finset Point} (h : IsGC n A) :
    Function.Surjective (samples A n) := by
  choose q hq using interpolation_sep h
  intro g
  refine ⟨∑ x : ↥A, g x • q x, ?_⟩
  rw [map_sum]
  ext y
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, hq, smul_eq_mul]
  simp

theorem interpolation_inj {n : ℕ} {A : Finset Point} (h : IsGC n A) :
    Function.Injective (samples A n) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr
    (interpolation_onto h)
  rw [dim_space, Module.finrank_pi, Fintype.card_coe, h.1]

theorem vanishing_zero {n : ℕ} {A : Finset Point} (h : IsGC n A) (f : Curve)
    (hd : f.totalDegree ≤ n) (hv : ∀ p ∈ A, valAt p f = 0) : f = 0 := by
  let g : DSpace n := ⟨f, (mem_restrictTotalDegree _ _ _).mpr hd⟩
  have z : g = 0 := by
    apply interpolation_inj h
    rw [map_zero]
    exact funext fun p => hv p.val p.property
  exact congrArg Subtype.val z

theorem small_vanishing (d : ℕ) (A : Finset Point) (h : A.card < (d+2)*(d+1)/2) :
    ∃ f : Curve, f ≠ 0 ∧ f.totalDegree ≤ d ∧ ∀ p ∈ A, valAt p f = 0 := by
  by_contra hh
  have hinj : Function.Injective (samples A d) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    by_contra hn
    apply hh
    refine ⟨f.val, fun e => hn (Subtype.ext e), (mem_restrictTotalDegree _ _ _).mp
      f.property, ?_⟩
    exact fun p hp => congrFun hf ⟨p,hp⟩
  have m := LinearMap.finrank_le_finrank_of_injective hinj
  rw [dim_space, Module.finrank_pi, Fintype.card_coe] at m
  exact h.not_ge m

end
end OMA.S_g_gasca_maeztu_7
end

section

namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

theorem form_ne_zero {u : Equation} (hu : u.1 ≠ 0 ∨ u.2.1 ≠ 0) : form u ≠ 0 := by
  intro z
  have hv (p : Point) : through u p := (form_through u p).mp (by rw [z, map_zero])
  have c := hv (0,0)
  have a := hv (1,0)
  have b := hv (0,1)
  simp [through] at a b c
  rcases hu with ha | hb
  · apply ha
    linarith
  · apply hb
    linarith

end
end OMA.S_g_gasca_maeztu_7
end

section

namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical

def proper (u : Equation) : Prop := u.1 ≠ 0 ∨ u.2.1 ≠ 0

def IsLine (A S : Finset Point) : Prop := ∃ u : Equation, proper u ∧ S = lineSet A u

lemma IsLine.sub {A S : Finset Point} (h : IsLine A S) : S ⊆ A := by
  obtain ⟨u, _, rfl⟩ := h
  exact filter_subset _ _

end
end OMA.S_g_gasca_maeztu_7
end

section

namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

theorem cp_factor {F : Curve} (hp : Prime F) {ι : Type} (s : Finset ι)
    (g : ι → Curve) (hd : F ∣ ∏ i ∈ s, g i) : ∃ i ∈ s, F ∣ g i := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty] at hd
    exact (hp.not_isUnit (isUnit_of_dvd_one hd)).elim
  | @insert a s ha ih =>
    rw [prod_insert ha, hp.dvd_mul] at hd
    rcases hd with h | h
    · exact ⟨a, mem_insert_self .., h⟩
    obtain ⟨j,hj,h⟩ := ih h
    exact ⟨j, mem_insert_of_mem hj, h⟩

end
end OMA.S_g_gasca_maeztu_7
end

namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

theorem gc_separator_multiple {X : Finset Point} {n : ℕ} (h : IsGC n X)
    {x : Point} {P F : Curve} (hp : P.totalDegree ≤ n) (hf : F.totalDegree ≤ n)
    (hn : F ≠ 0) (zp : ∀ y ∈ X, y ≠ x → valAt y P = 0)
    (zf : ∀ y ∈ X, y ≠ x → valAt y F = 0) : F ∣ P := by
  have nz : valAt x F ≠ 0 := by
    intro hx
    apply hn
    apply vanishing_zero h F hf
    intro y hy
    by_cases e : y = x
    · subst y; exact hx
    exact zf y hy e
  let c := valAt x P / valAt x F
  refine ⟨C c, sub_eq_zero.mp (vanishing_zero h _ ?_ ?_)⟩
  · refine (totalDegree_sub ..).trans (max_le hp ?_)
    exact (totalDegree_mul ..).trans (by simpa using hf)
  · intro y hy
    rw [map_sub, map_mul, show valAt y (C c) = c by simp [valAt]]
    by_cases e : y = x
    · subst y
      rw [mul_comm]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ nz).symm
    rw [zp y hy e, zf y hy e, zero_mul, sub_self]

end
end OMA.S_g_gasca_maeztu_7

section

namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

def Separates (d : ℕ) (Y : Finset Point) (x : Point) (G : Curve) : Prop :=
  G.totalDegree ≤ d ∧ valAt x G ≠ 0 ∧ ∀ y ∈ Y, y ≠ x → valAt y G = 0

end
end OMA.S_g_gasca_maeztu_7
end

section

namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

theorem divisor_of_pair {X : Finset Point} {n : ℕ} {Z A B G : Curve} {p q : Point}
    (h : IsGC n X) (ha : Separates n X p A) (hb : Separates n X q B)
    (da : Z ∣ A) (db : Z ∣ B) (dg : G.totalDegree ≤ n)
    (zg : ∀ y ∈ X, y ≠ p → y ≠ q → valAt y G = 0) :
    Z ∣ G := by
  let c := valAt p G / valAt p A
  have dg' : (G - C c * A).totalDegree ≤ n := by
    refine (totalDegree_sub ..).trans (max_le dg ?_)
    exact (totalDegree_mul ..).trans (by simpa using ha.1)
  have nb : B ≠ 0 := fun e => hb.2.1 (by rw [e,map_zero])
  have zz : ∀ y ∈ X, y ≠ q → valAt y (G - C c * A) = 0 := by
    intro y hy nq
    rw [map_sub, map_mul, show valAt y (C c) = c by simp [valAt]]
    by_cases np : y = p
    · subst y
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ ha.2.1).symm
    rw [zg y hy np nq, ha.2.2 y hy np, mul_zero, sub_self]
  have dvd := db.trans (gc_separator_multiple h dg' hb.1 nb zz hb.2.2)
  have plus := dvd_add dvd (dvd_mul_of_dvd_right da (C c))
  rwa [sub_add_cancel] at plus

theorem lin_prime {f : Curve} (h : f.totalDegree = 1) : Prime f := by
  apply Irreducible.prime
  apply irreducible_of_totalDegree_eq_one h
  intro a ha
  apply isUnit_iff_ne_zero.mpr
  intro z
  have e : f = 0 := by ext i; simpa [z] using ha i
  simp [e] at h

end
end OMA.S_g_gasca_maeztu_7
end
namespace OMA.S_g_gasca_maeztu_7.Paired
open Finset
open scoped Classical

abbrev Carrier := Finset Point
abbrev Family := Finset Carrier

def At (X : Carrier) (x : Point) (S : Family) : Prop :=
  S.card = 7 ∧ (∀ l ∈ S, IsLine X l) ∧ S.biUnion id = X.erase x

end OMA.S_g_gasca_maeztu_7.Paired

namespace OMA.S_g_gasca_maeztu_7.Paired
open Finset MvPolynomial
open scoped Classical
noncomputable section
variable {X l t : Carrier} {K T V : Family} {y z : Point}

def eqn (X l : Carrier) : Equation :=
  if h : IsLine X l then Classical.choose h else (0,0,0)
def lin (X l : Carrier) := form (eqn X l)
def pencil (X : Carrier) (T : Family) := ∏ l ∈ T, lin X l

theorem linInfo (h : IsLine X l) : proper (eqn X l) ∧ l = lineSet X (eqn X l) := by
  rw [eqn,dif_pos h]
  exact Classical.choose_spec h

theorem linValue (h : IsLine X l) (hy : y ∈ X) : valAt y (lin X l) = 0 ↔ y ∈ l := by
  rw [lin, form_through]
  exact (show y ∈ l ↔ through (eqn X l) y from calc
    y ∈ l ↔ y ∈ lineSet X (eqn X l) := by rw [←(linInfo h).2]
    _ ↔ through (eqn X l) y := by simp [lineSet,hy]).symm

theorem linDegree (h : IsLine X l) : (lin X l).totalDegree = 1 := by
  let u := eqn X l
  have g : u.1 ≠ 0 ∨ u.2.1 ≠ 0 := (linInfo h).1
  change (form u).totalDegree = 1
  have d := form_degree u
  by_contra no
  have c := (totalDegree_eq_zero_iff_eq_C (p := form u)).mp (by omega)
  have equal (p : Point) : valAt p (form u) = valAt (0,0) (form u) := by
    rw [c]
    simp [valAt]
  have e := equal (1,0)
  have f := equal (0,1)
  simp [valAt,form] at e f
  rcases g with g|g
  · exact g (by linarith)
  exact g (by linarith)

theorem linEq (h : IsLine X l) (g : IsLine X t) (dvd : lin X l ∣ lin X t) :
    l = t := by
  have back := (lin_prime (linDegree h)).irreducible.dvd_symm
    (lin_prime (linDegree g)).irreducible dvd
  ext p
  constructor
  · intro pl
    have px := h.sub pl
    apply (linValue g px).mp
    have e := map_dvd (valAt p) dvd
    rwa [(linValue h px).mpr pl,zero_dvd_iff] at e
  intro pt
  have px := g.sub pt
  apply (linValue h px).mp
  have e := map_dvd (valAt p) back
  rwa [(linValue g px).mpr pt,zero_dvd_iff] at e

theorem pencilNonzero (h : ∀ l ∈ T, IsLine X l) : pencil X T ≠ 0 :=
  prod_ne_zero_iff.mpr (fun l hl => form_ne_zero (linInfo (h l hl)).1)

theorem pencilDegree (h : ∀ l ∈ T, IsLine X l) : (pencil X T).totalDegree = T.card := by
  induction T using Finset.induction_on with
  | empty => simp [pencil]
  | @insert a T ha ih =>
    have g : ∀ l ∈ T, IsLine X l := fun l hl => h l (mem_insert_of_mem hl)
    have ka := h a (mem_insert_self ..)
    have nz : lin X a ≠ 0 := form_ne_zero (linInfo ka).1
    rw [show pencil X (insert a T) = lin X a * pencil X T from prod_insert ha,
      totalDegree_mul_of_isDomain nz (pencilNonzero g),linDegree ka,ih g,card_insert_of_notMem ha]
    omega

theorem pencilZero (h : ∀ l ∈ T, IsLine X l) (hy : y ∈ X) :
    valAt y (pencil X T) = 0 ↔ y ∈ T.biUnion id := by
  rw [pencil,map_prod,prod_eq_zero_iff,mem_biUnion]
  constructor
  · rintro ⟨l,hl,zero⟩
    exact ⟨l,hl,(linValue (h _ hl) hy).mp zero⟩
  rintro ⟨l,hl,hit⟩
  exact ⟨l,hl,(linValue (h _ hl) hy).mpr hit⟩

theorem pencilSeparates (cov : At X y T) (hy : y ∈ X) :
    Separates 7 X y (pencil X T) := by
  refine ⟨(pencilDegree cov.2.1).le.trans cov.1.le,?_,?_⟩
  · rw [Ne, pencilZero cov.2.1 hy,cov.2.2]
    exact notMem_erase _ _
  intro p hp ne
  rw [pencilZero cov.2.1 hp,cov.2.2]
  exact mem_erase.mpr ⟨ne,hp⟩

theorem avoidFactor (h : ∀ l ∈ K, IsLine X l) (g : ∀ l ∈ T, IsLine X l)
    (away : Disjoint K T) {a : Carrier} (ak : a ∈ K) : ¬ lin X a ∣ pencil X T := by
  intro dvd
  obtain ⟨t,ht,dt⟩ := cp_factor (lin_prime (linDegree (h a ak))) T (lin X) dvd
  exact disjoint_left.mp away ak ((linEq (h _ ak) (g _ ht) dt).symm ▸ ht)

theorem cancelPencil (h : ∀ l ∈ K, IsLine X l) (g : ∀ l ∈ T, IsLine X l)
    (away : Disjoint K T) (G : Curve) (d : pencil X K ∣ pencil X T * G) :
    pencil X K ∣ G := by
  induction K using Finset.induction_on generalizing G with
  | empty => simp [pencil]
  | @insert a K ha ih =>
    have hk : ∀ l ∈ K, IsLine X l := fun l hl => h l (mem_insert_of_mem hl)
    have sub : Disjoint K T := away.mono_left (subset_insert ..)
    rw [show pencil X (insert a K) = lin X a * pencil X K from prod_insert ha] at d ⊢
    have hp := lin_prime (linDegree (h a (mem_insert_self ..)))
    have left := (dvd_mul_right (lin X a) (pencil X K)).trans d
    obtain ⟨F,rfl⟩ := (hp.dvd_mul.mp left).resolve_left
      (avoidFactor h g away (mem_insert_self ..))
    rw [mul_left_comm] at d
    exact mul_dvd_mul_left _ (ih hk sub F ((mul_dvd_mul_iff_left hp.ne_zero).mp d))

end
end OMA.S_g_gasca_maeztu_7.Paired

namespace OMA.S_g_gasca_maeztu_7.Paired
open Finset MvPolynomial
open scoped Classical
variable {X : Carrier} {K T V : Family} {y z : Point}

theorem supportSubset (h : K ⊆ T) : pencil X K ∣ pencil X T := by
  have e := prod_sdiff h (f:=lin X)
  exact ⟨∏ l ∈ T \ K, lin X l, (mul_comm _ _).trans e |>.symm⟩

theorem obstruction (gc : IsGC 7 X) (ls : ∀ l ∈ K, IsLine X l)
    (cx : At X y T) (hx : y ∈ X) {a : Carrier} (ak : a ∈ K) (at' : a ∉ T)
    (G : Curve) (nz : G ≠ 0) (d : (pencil X K * G).totalDegree ≤ 7)
    (z : ∀ p ∈ X, p ≠ y → valAt p (pencil X K * G) = 0) : False := by
  have s := pencilSeparates cx hx
  have dv := gc_separator_multiple gc s.1 d (mul_ne_zero (pencilNonzero ls) nz) s.2.2 z
  have ad : lin X a ∣ pencil X T :=
    (dvd_prod_of_mem (lin X) ak).trans ((dvd_mul_right _ G).trans dv)
  obtain ⟨t,ht,dt⟩ := cp_factor (lin_prime (linDegree (ls _ ak))) T (lin X) ad
  exact at' ((linEq (ls _ ak) (cx.2.1 _ ht) dt).symm ▸ ht)

/-- Defect one forces the two fundamental products to agree, up to scale,
on every member of the union, including all multiple intersection data.
Only one member needs to be absent from both supports. -/
theorem project (gc : IsGC 7 X) (r : ℕ) (kr : K.card + r = 7)
    (size : (K.biUnion id).card + (r+2)*(r+1)/2 + 1 = 36)
    (ls : ∀ l ∈ K, IsLine X l) (yx : y ∈ X) (zx : z ∈ X) (yz : y ≠ z)
    (yd : y ∉ K.biUnion id) (zd : z ∉ K.biUnion id)
    (ct : At X y T) (cv : At X z V)
    {k : Carrier} (hk : k ∈ K) (ht : k ∉ T) (hv : k ∉ V) :
    ∃ a b : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ pencil X K ∣ C a * pencil X T - C b * pencil X V := by
  let D := K.biUnion id
  let N := X \ (D ∪ {y,z})
  have sub : D ⊆ X := by
    intro p hp
    obtain ⟨l,hl,pl⟩ := mem_biUnion.mp hp
    exact (ls _ hl).sub pl
  have n : N.card < (r+2)*(r+1)/2 := by
    have s : D ∪ {y,z} ⊆ X := union_subset sub (insert_subset yx (singleton_subset_iff.mpr zx))
    have t : Disjoint D {y,z} := by
      simp only [disjoint_insert_right,disjoint_singleton_right]
      exact ⟨yd,zd⟩
    rw [show N = X \ (D ∪ {y,z}) from rfl,card_sdiff_of_subset s,card_union_of_disjoint t,
      card_pair yz, gc.1]
    have bound : 1 ≤ (r+2)*(r+1)/2 := by
      have b := Nat.mul_le_mul (show 2 ≤ r+2 by omega) (show 1 ≤ r+1 by omega)
      omega
    unfold D
    omega
  obtain ⟨G,nz,dg,van⟩ := small_vanishing r N n
  let H := pencil X K * G
  have d : H.totalDegree ≤ 7 :=
    (totalDegree_mul ..).trans (by rw [pencilDegree ls]; omega)
  have v (p) (px : p ∈ X) (py : p ≠ y) (pz : p ≠ z) : valAt p H = 0 := by
    rw [show H = pencil X K * G from rfl,map_mul]
    by_cases pd : p ∈ D
    · exact mul_eq_zero_of_left ((pencilZero ls px).mpr pd) _
    exact mul_eq_zero_of_right _ (van p (mem_sdiff.mpr ⟨px,by simp [pd,py,pz]⟩))
  have ny : valAt y H ≠ 0 := by
    intro h
    apply obstruction gc ls cv zx hk hv G nz d
    intro p hp pz
    by_cases py : p = y
    · subst p; exact h
    exact v p hp py pz
  have nz' : valAt z H ≠ 0 := by
    intro h
    apply obstruction gc ls ct yx hk ht G nz d
    intro p hp py
    by_cases pz : p = z
    · subst p; exact h
    exact v p hp py pz
  have sy := pencilSeparates ct yx
  have sz := pencilSeparates cv zx
  let a := valAt y H / valAt y (pencil X T)
  let b := -(valAt z H / valAt z (pencil X V))
  refine ⟨a,b,div_ne_zero ny sy.2.1,neg_ne_zero.mpr (div_ne_zero nz' sz.2.1),G,?_⟩
  apply sub_eq_zero.mp
  apply vanishing_zero gc
  · exact (totalDegree_sub ..).trans (max_le ((totalDegree_sub ..).trans
      (max_le ((totalDegree_mul ..).trans (by simpa using sy.1))
        ((totalDegree_mul ..).trans (by simpa using sz.1)))) d)
  intro p hp
  change valAt p (_ - H) = 0
  rw [map_sub,map_sub,map_mul,map_mul,show valAt p (C a) = a by simp [valAt],
    show valAt p (C b) = b by simp [valAt]]
  by_cases py : p = y
  · subst p
    rw [sz.2.2 y yx yz,mul_zero,sub_zero,show a * _ = valAt y H from div_mul_cancel₀ _ sy.2.1,
      sub_self]
  rw [sy.2.2 p hp py,mul_zero,zero_sub]
  by_cases pz : p = z
  · subst p
    unfold b
    rw [neg_mul,neg_neg,div_mul_cancel₀ _ sz.2.1,sub_self]
  rw [sz.2.2 p hp pz,mul_zero,neg_zero,v p hp py pz,sub_self]

end OMA.S_g_gasca_maeztu_7.Paired
end

section
namespace OMA.S_g_gasca_maeztu_7.Paired
open Finset MvPolynomial
open scoped Classical
variable {X k : Carrier} {K T V : Family} {y z : Point}
theorem common (gc : IsGC 7 X) (r : ℕ) (kr : K.card + r = 7)
    (size : (K.biUnion id).card + (r+2)*(r+1)/2 + 1 = 36)
    (ls : ∀ l ∈ K, IsLine X l) (yx : y ∈ X) (zx : z ∈ X) (yz : y ≠ z)
    (yd : y ∉ K.biUnion id) (zd : z ∉ K.biUnion id)
    (ct : At X y T) (cv : At X z V)
    (hk : k ∈ K) (ht : k ∉ T) (hv : k ∉ V)
    {I : Family} (it : I ⊆ T) (iv : I ⊆ V) (di : Disjoint I K) :
    let N := X \ (K.biUnion id ∪ {y,z})
    ∃ F : Curve, F.totalDegree + I.card ≤ r ∧
      valAt y F ≠ 0 ∧ valAt z F ≠ 0 ∧ ∀ p ∈ N \ I.biUnion id, valAt p F = 0 := by
  have il : ∀ l ∈ I, IsLine X l := fun l hl => ct.2.1 _ (it hl)
  let D := K.biUnion id
  let N := X \ (D ∪ {y,z})
  have sub : D ⊆ X := by
    intro p hp
    obtain ⟨l,hl,pl⟩ := mem_biUnion.mp hp
    exact (ls _ hl).sub pl
  have n : N.card < (r+2)*(r+1)/2 := by
    have s : D ∪ {y,z} ⊆ X := union_subset sub (insert_subset yx (singleton_subset_iff.mpr zx))
    have t : Disjoint D {y,z} := by
      simp only [disjoint_insert_right,disjoint_singleton_right]
      exact ⟨yd,zd⟩
    rw [show N = X \ (D ∪ {y,z}) from rfl,card_sdiff_of_subset s,card_union_of_disjoint t,
      card_pair yz, gc.1]
    have bound : 1 ≤ (r+2)*(r+1)/2 := by
      have b := Nat.mul_le_mul (show 2 ≤ r+2 by omega) (show 1 ≤ r+1 by omega)
      omega
    unfold D
    omega
  obtain ⟨G,nz,dg,van⟩ := small_vanishing r N n
  have d : (pencil X K * G).totalDegree ≤ 7 :=
    (totalDegree_mul ..).trans (by rw [pencilDegree ls]; omega)
  have v (p) (px : p ∈ X) (py : p ≠ y) (pz : p ≠ z) : valAt p (pencil X K * G) = 0 := by
    rw [map_mul]
    by_cases pd : p ∈ D
    · exact mul_eq_zero_of_left ((pencilZero ls px).mpr pd) _
    exact mul_eq_zero_of_right _ (van p (mem_sdiff.mpr ⟨px,by simp [pd,py,pz]⟩))
  have ndy : valAt y G ≠ 0 := by
    intro h
    apply obstruction gc ls cv zx hk hv G nz d
    intro p hp pz
    by_cases py : p = y
    · subst p; rw [map_mul,h,mul_zero]
    exact v p hp py pz
  have ndz : valAt z G ≠ 0 := by
    intro h
    apply obstruction gc ls ct yx hk ht G nz d
    intro p hp py
    by_cases pz : p = z
    · subst p; rw [map_mul,h,mul_zero]
    exact v p hp py pz
  have dvd := divisor_of_pair gc (pencilSeparates ct yx) (pencilSeparates cv zx)
    (supportSubset it)
    (supportSubset iv) d v
  obtain ⟨F,rfl⟩ := cancelPencil il ls di G dvd
  rw [map_mul] at ndy ndz
  rw [totalDegree_mul_of_isDomain (pencilNonzero il) (right_ne_zero_of_mul nz),pencilDegree il] at dg
  refine ⟨F, by omega, right_ne_zero_of_mul ndy,
    right_ne_zero_of_mul ndz,?_⟩
  intro p hp
  obtain ⟨pn,no⟩ := mem_sdiff.mp hp
  have v' := van p pn
  rw [map_mul] at v'
  exact (mul_eq_zero.mp v').resolve_left (mt (pencilZero il (mem_sdiff.mp pn).1).mp no)

end OMA.S_g_gasca_maeztu_7.Paired
end

section
open Finset Polynomial
open scoped Classical

namespace HomogeneousOrder
noncomputable section

variable {ι : Type} {S T : Finset ι} {u v : ι → ℝ} {a b r : ℝ}

def lin (u v : ι → ℝ) (i : ι) : ℝ[X] := C (u i) + X * C (v i)

theorem extract_order (avoid : ∀ i ∈ S, u i = 0 → v i ≠ 0) :
    ∃ P : ℝ[X], P.eval 0 ≠ 0 ∧
      ∏ i ∈ S, lin u v i = X ^ (S.filter fun i => u i = 0).card * P := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨P,hP,e⟩ := ih fun j hj => avoid j (mem_insert_of_mem hj)
    have ni : i ∉ S.filter (fun j => u j = 0) := fun h => hi (mem_filter.mp h).1
    rw [prod_insert hi,e,filter_insert]
    by_cases z : u i = 0
    · refine ⟨C (v i) * P,by simpa using mul_ne_zero (avoid i (mem_insert_self ..) z) hP,?_⟩
      rw [if_pos z,card_insert_of_notMem ni,pow_succ,lin,z,map_zero,zero_add]
      ring
    refine ⟨lin u v i * P,by simpa [lin] using mul_ne_zero z hP,?_⟩
    rw [if_neg z,mul_left_comm]

theorem unique_order {P Q : ℝ[X]} {n m : ℕ} (hp : P.eval 0 ≠ 0) (hq : Q.eval 0 ≠ 0)
    (eq : X ^ n * P = X ^ m * Q) : n = m := by
  have le {A B : ℝ[X]} {j k : ℕ} (h : A.eval 0 ≠ 0)
      (e : X ^ j * A = X ^ k * B) : k ≤ j := by
    by_contra! lt
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_lt lt
    rw [hd,add_assoc,pow_add,mul_assoc] at e
    have t := mul_left_cancel₀ (pow_ne_zero j X_ne_zero) e
    apply h
    rw [t,eval_mul,eval_pow,eval_X,zero_pow (Nat.succ_ne_zero _),zero_mul]
  exact le_antisymm (le hq eq.symm) (le hp eq)

/-- Equal products away from one pole have equal local multiplicities. -/
theorem compare_orders (sa : ∀ i ∈ S, u i = 0 → v i ≠ 0)
    (ta : ∀ i ∈ T, u i = 0 → v i ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (equal : ∀ t : ℝ, r+t ≠ 0 →
      a * ∏ i ∈ S, (u i + t * v i) = b * ∏ i ∈ T, (u i + t * v i)) :
    (S.filter fun i => u i = 0).card = (T.filter fun i => u i = 0).card := by
  have nz : C r + X ≠ (0 : ℝ[X]) := by
    intro z
    have := congrArg (fun P : ℝ[X] => P.coeff 1) z
    simp at this
  have id : C a * ∏ i ∈ S, lin u v i = C b * ∏ i ∈ T, lin u v i := by
    apply mul_left_cancel₀ nz
    apply Polynomial.funext
    intro t
    simp only [eval_mul,eval_add,eval_C,eval_X,eval_prod,lin]
    by_cases h : r + t = 0
    · rw [h,zero_mul,zero_mul]
    rw [equal t h]
  obtain ⟨P,hP,pe⟩ := extract_order sa
  obtain ⟨Q,hQ,qe⟩ := extract_order ta
  rw [pe,qe,mul_left_comm (C a),mul_left_comm (C b)] at id
  exact unique_order (by simpa using mul_ne_zero ha hP) (by simpa using mul_ne_zero hb hQ) id

end
end HomogeneousOrder
end

section
namespace OMA.S_g_gasca_maeztu_7.Paired
open Finset MvPolynomial
open scoped Classical
noncomputable section

variable {X L m : Carrier} {T V : Family} {p q : Point} {a b : ℝ}

def value (X : Carrier) (p : Point) (l : Carrier) : ℝ := valAt p (lin X l)

def trace (X : Carrier) (p q : Point) (u v : ℝ) (l : Carrier) : ℝ :=
  u * value X p l + v * value X q l

def combination (p q : Point) (u v : ℝ) : Point :=
  ((u*p.1+v*q.1)/(u+v),(u*p.2+v*q.2)/(u+v))

theorem trace_value (X : Carrier) (p q : Point) (u v : ℝ) (h : u + v ≠ 0) (l : Carrier) :
    trace X p q u v l = (u+v) * value X (combination p q u v) l := by
  simp [trace,value,valAt,lin,form,combination]
  field_simp
  ring

theorem trace_nonzero (hl : IsLine X L) (hp : p ∈ L) (hq : q ∈ L)
    (pq : p ≠ q) (hm : IsLine X m) (ne : L ≠ m) (u v : ℝ) (hv : v ≠ 0)
    (z : trace X p q u v m = 0) : value X p m ≠ 0 := by
  intro g
  have px := hl.sub hp
  have qx := hl.sub hq
  have pm := (linValue hm px).mp g
  unfold trace at z
  rw [g,mul_zero,zero_add] at z
  have qm := (linValue hm qx).mp ((mul_eq_zero.mp z).resolve_left hv)
  obtain ⟨r,hr,rfl⟩ := hl
  obtain ⟨s,hs,rfl⟩ := hm
  apply ne
  ext w
  simp only [lineSet,mem_filter]
  exact and_congr_right fun _ =>
    ⟨OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1.transfer (u:=r) (v:=s) (z:=w)
      hr pq (mem_filter.mp hp).2 (mem_filter.mp hq).2 (mem_filter.mp pm).2 (mem_filter.mp qm).2,
     OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1.transfer (u:=s) (v:=r) (z:=w)
      hs pq (mem_filter.mp pm).2 (mem_filter.mp qm).2 (mem_filter.mp hp).2 (mem_filter.mp hq).2⟩

theorem trace_equal (hl : IsLine X L) (hp : p ∈ L) (hq : q ∈ L)
    (size : T.card = V.card)
    (dvd : lin X L ∣ C a * pencil X T - C b * pencil X V) (u v : ℝ) (h : u + v ≠ 0) :
    a * ∏ m ∈ T, trace X p q u v m = b * ∏ m ∈ V, trace X p q u v m := by
  let w := combination p q u v
  have zero : (valAt w) (lin X L) = 0 := by
    have e := trace_value X p q u v h L
    have g : value X p L = 0 := (linValue hl (hl.sub hp)).mpr hp
    have i : value X q L = 0 := (linValue hl (hl.sub hq)).mpr hq
    rw [trace,g,i,mul_zero,mul_zero,add_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left h
  have eq := map_dvd (valAt w) dvd
  rw [zero,zero_dvd_iff,map_sub,sub_eq_zero,map_mul,map_mul,
    show valAt w (C a) = a by simp [valAt],show valAt w (C b) = b by simp [valAt],
    pencil,pencil,map_prod,map_prod] at eq
  simp_rw [trace_value X p q u v h]
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,size,mul_left_comm a,
    mul_left_comm b]
  exact congrArg ((u+v)^V.card * ·) eq

/-- Projective multiplicities agree, even for coincident roots and at infinity. -/
theorem trace_order (hl : IsLine X L) (hp : p ∈ L) (hq : q ∈ L) (pq : p ≠ q)
    (ls : ∀ m ∈ T, IsLine X m) (ms : ∀ m ∈ V, IsLine X m) (size : T.card = V.card)
    (lt : L ∉ T) (lv : L ∉ V)
    (ha : a ≠ 0) (hb : b ≠ 0) (dvd : lin X L ∣ C a * pencil X T - C b * pencil X V)
    (u v : ℝ) :
    (T.filter fun m => trace X p q u v m = 0).card =
      (V.filter fun m => trace X p q u v m = 0).card := by
  have ord (f g : Point) (hf : f ∈ L) (hg : g ∈ L) (fg : f ≠ g)
      (x y : ℝ) (ny : y ≠ 0) :
      (T.filter fun m => trace X f g x y m = 0).card =
        (V.filter fun m => trace X f g x y m = 0).card := by
    refine HomogeneousOrder.compare_orders (r := x+y) (v := value X f)
      (fun m h => trace_nonzero hl hf hg fg (ls m h) (fun e => lt (e.symm ▸ h)) x y ny)
      (fun m h => trace_nonzero hl hf hg fg (ms m h) (fun e => lv (e.symm ▸ h)) x y ny)
      ha hb ?_
    intro t h
    have id (m : Carrier) : trace X f g x y m + t * value X f m =
        trace X f g (x+t) y m := by unfold trace; ring
    simp_rw [id]
    exact trace_equal hl hf hg size dvd (x+t) y (by rwa [add_right_comm])
  by_cases nz : v ≠ 0
  · exact ord p q hp hq pq u v nz
  by_cases nu : u ≠ 0
  · have flip (m : Carrier) : trace X p q u v m = trace X q p v u m := add_comm _ _
    simp_rw [flip]
    exact ord q p hq hp pq.symm v u nu
  simpa [trace,not_ne_iff.mp nz,not_ne_iff.mp nu] using size

end
end OMA.S_g_gasca_maeztu_7.Paired
end

section
namespace W24KRows
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
noncomputable section

abbrev Pt := ℝ × ℝ
abbrev N := Finset Pt
abbrev F := Finset N
def U (D : F) := D.biUnion id
def L (X l : N) := ∃ u : ℝ × ℝ × ℝ, (u.1≠0 ∨ u.2.1≠0) ∧
  l=X.filter fun p=>u.1*p.1+u.2.1*p.2+u.2.2=0
def Cov (X : N) (x : Pt) (S : F) :=
  S.card=7 ∧ (∀ l∈S,L X l) ∧ U S=X.erase x
def M (X : N) (R : F) := X \ U R
def Z (X : N) (G : Finset F) := X \ G.biUnion (M X)
def Own (R : F) (v : N) := v \ U (R.erase v)

structure Block (X : N) (G : Finset F) (R : F) (x : Pt) (S : F) : Prop where
  gc : IsGC 7 X
  cap : ∀ l, L X l  →  l.card ≤ 7
  flat : ∀ a b c,L X a → L X b → L X c → a.card=7 → b.card=7 → c.card=7 → 
    Disjoint a b → Disjoint a c → ¬ Disjoint b c
  low : ∀ D : F,(∀ l∈D,L X l) → D.card≤4 → (U D).card≤25
  three : G.card=3
  fam : ∀ R,R∈G↔(∀ l∈R,L X l)∧R.card=5∧(U R).card=30
  sep : ∀ R∈G,∀ Q∈G,R≠Q → Disjoint R Q∧Disjoint (M X R) (M X Q)
  priv : ∀ R∈G,∀ l∈R,5≤(Own R l).card
  small : ∀ R∈G,IsGC 2 (M X R)∧∀ l,L X l → (l∩M X R).card≤3
  zs : (Z X G).card=18
  lim : ∀ l,L X l → (l∩Z X G).card+(G.filter fun R=>l∉R).card*(l.card-5)≤l.card
  pair : ∀ R∈G,∀ Q∈G,R≠Q → 
    (∑ x∈U Q,((R.filter fun l=>x∈l).card - 1))+
    (∑ x∈U R,((Q.filter fun l=>x∈l).card - 1))+
    ((R×ˢ Q).filter fun p=>Disjoint p.1 p.2).card=1
  total : (∑ R∈G,∑ l∈R,l.card)≤93
  per : ∀ R∈G,(∑ l∈R,l.card)≤32
  used : ∀ x∈Z X G,∀ S,Cov X x S → ∀ R∈G,∀ l∈S∩R,
    6≤l.card∧(l∩Z X G).card+l.card=10∧∀ Q∈G,Q≠R → (l∩U Q).card=5
  xZ : x ∈ Z X G
  cover : Cov X x S
  hr : R ∈ G
  two : (S ∩ R).card = 2
  full : (U (S ∩ R)).card = 14
  uniq : ∀ y∈U R,∀ T,Cov X y T → S∩R⊆T → x=y
  others : ∀ Q∈G,Q≠R → (S∩Q).card≤1
  cond : let K:=S∩R
         let D:=U K
         (∀ v∈R,x∈v → v.card=6∧Disjoint v D∧∀ y∈U R,∀ T,Cov X y T → v∉T)∧
         (∀ v∈R\S,v.card=5+(if x∈v then 1 else 0)+(v∩D).card)∧
         (∀ y∈U R,y∉D → x≠y → ∀ T,Cov X y T → 
         Disjoint T K∧(∀ m∈T,∀ k∈K,(k∩m).card=1)∧
         ∀ v∈T∩R,v.card=7∧(v∩D).card=2)
  bound : ∀ Q∈G,∀ r∈Q,∀ l,L X l → l∉Q → 2≤l.card → 
    let B:=(Own Q r).filter fun y=>∀ T,Cov X y T → l∉T
    let t:=(l∩M X Q).card+B.card
    4≤t∧
    (t=4 → ∀ p∈l∩M X Q,∀ a b,L X a → L X b → (M X Q).erase p⊆a∪b → B⊆l∪a∪b)
  cert : let W:=U R \ (U (S∩R) ∪ {x})
         ∀ y∈W,∀ z∈W,y≠z → ∀ T V,Cov X y T → Cov X z V → 
         let N:=X\(U (S∩R)∪{y,z})
         ∃ J,T∩V⊆J∧J.card≤5∧y∉U J∧z∉U J∧
         (∀ l∈J,L X l)∧∀ l,L X l → (l∩(N\U J)).card+J.card≤5
  force : ∀ v∈R\S,¬Disjoint v (U (S∩R)) → ∀ u∈R\S,u≠v → x∉u → 
    ∀ y∈u\U (S∩R),∀ T,Cov X y T → v∈T
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z : Pt}
theorem L.sub (h : L X v) : v ⊆ X := by
  obtain ⟨_,_,rfl⟩ := h
  exact filter_subset _ _

theorem L.meet (h : L X l) (g : L X k) (ne : l ≠ k) : (l ∩ k).card ≤ 1 := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := g
  refine card_le_one.mpr ?_
  intro p hp q hq
  by_contra dif
  obtain ⟨hp1,hp2⟩ := mem_inter.mp hp
  obtain ⟨hq1,hq2⟩ := mem_inter.mp hq
  have a := (mem_filter.mp hp1).2
  have b := (mem_filter.mp hp2).2
  have c := (mem_filter.mp hq1).2
  have d := (mem_filter.mp hq2).2
  apply ne
  ext z
  rw [mem_filter,mem_filter]
  exact and_congr_right fun _ =>
    ⟨OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1.transfer (u := u) (v := v) (z := z) hu dif a c b d,
     OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1.transfer (u := v) (v := u) (z := z) hv dif b d a c⟩

theorem memU (h : l ∈ R) (e : y ∈ l) : y ∈ U R := mem_biUnion.mpr ⟨l,h,e⟩
theorem Cov.avoid (h : Cov X y T) (i : l ∈ T) : y ∉ l :=
  fun e => notMem_erase _ _ (h.2.2 ▸ memU i e : y ∈ X.erase y)

namespace Block
variable (d : Block X G R x S)
include d

theorem line (hr : v ∈ R) : L X v := ((d.fam R).mp d.hr).1 _ hr

theorem exists_v : ∃ V ∈ R \ S, x ∈ V := by
  have mx : x ∈ U R := by
    by_contra miss
    exact (mem_sdiff.mp d.xZ).2 (mem_biUnion.mpr ⟨R,d.hr,mem_sdiff.mpr ⟨(mem_sdiff.mp d.xZ).1,miss⟩⟩)
  obtain ⟨V,hV,e⟩ := mem_biUnion.mp mx
  exact ⟨V,mem_sdiff.mpr ⟨hV,fun f => d.cover.avoid f e⟩,e⟩

theorem small_size (hr : v ∈ R \ S) (h : x ∉ v) : (v \ U (S∩R)).card = 5 := by
  have n := d.cond.2.1 v hr
  rw [if_neg h] at n
  have t := card_sdiff_add_card_inter v (U (S∩R))
  omega

theorem own_small (hr : v ∈ R \ S) (h : x ∉ v) : Own R v = v \ U (S∩R) := by
  have inc : S ∩ R ⊆ R.erase v := fun l hl =>
    mem_erase.mpr ⟨fun e => (mem_sdiff.mp hr).2 (e ▸ (mem_inter.mp hl).1),(mem_inter.mp hl).2⟩
  exact eq_of_subset_of_card_le (sdiff_subset_sdiff Subset.rfl
    (biUnion_subset_biUnion_of_subset_left _ inc)) ((d.small_size hr h).le.trans (d.priv R d.hr _ (mem_sdiff.mp hr).1))

theorem own_cov (hr : l ∈ R) (hy : y ∈ Own R l) : ∃ T, Cov X y T := by
  obtain ⟨yl,no⟩ := mem_sdiff.mp hy
  have yR := memU hr yl
  obtain ⟨Q,hQ,ne⟩ := exists_mem_ne (show 1 < G.card by rw [d.three]; decide) R
  have t := d.pair Q hQ R d.hr ne
  have b := single_le_sum (f := fun y => (Q.filter fun m => y ∈ m).card - 1)
    (fun _ _ => Nat.zero_le _) yR
  let W := Q.filter fun m => y ∉ m
  have w := card_filter_add_card_filter_not (s := Q) (fun m => y ∈ m)
  change _ + W.card = _ at w
  rw [((d.fam Q).mp hQ).2.1] at w
  let A := R.erase l ∪ W
  have ac : 7 ≤ A.card := by
    have dis := (d.sep _ d.hr _ hQ ne.symm).1.mono (erase_subset l R) (filter_subset (fun m => y ∉ m) Q)
    rw [show A = R.erase l ∪ W by rfl,card_union_of_disjoint dis,card_erase_of_mem hr,
      ((d.fam R).mp d.hr).2.1]
    have bound : 3 ≤ W.card := by omega
    exact Nat.add_le_add_left bound 4
  obtain ⟨r,g,c⟩ := d.gc.2 y ((d.line hr).sub yl)
  let f := fun i => X.filter fun p => (r i).1*p.1+(r i).2.1*p.2+(r i).2.2=0
  let B := univ.image f
  have bs : B.card ≤ 7 := by
    apply card_image_le.trans
    simp
  have ub : U B = X.erase y := by
    ext p
    simp only [U,B,f,image_biUnion,mem_biUnion,mem_univ,id_eq,mem_filter,true_and,mem_erase]
    by_cases hp : p ∈ X
    · simp only [hp,true_and,and_true]
      exact c p hp
    · simp [hp]
  obtain ⟨T,hT,tc,tT⟩ := exists_subsuperset_card_eq (show B ⊆ B ∪ A from subset_union_left)
      bs (ac.trans (card_le_card subset_union_right))
  have lines : ∀ m ∈ T, L X m ∧ y ∉ m := by
    intro m hm
    rcases mem_union.mp (tc hm) with i|i
    · refine ⟨?_,fun h => notMem_erase _ _ (ub ▸ memU i h : y ∈ X.erase y)⟩
      obtain ⟨j,_,rfl⟩ := mem_image.mp i
      exact ⟨r j,g j,rfl⟩
    rcases mem_union.mp i with i|i
    · exact ⟨d.line (mem_of_mem_erase i),fun h => no (memU i h)⟩
    · exact ⟨((d.fam Q).mp hQ).1 _ (mem_filter.mp i).1,(mem_filter.mp i).2⟩
  refine ⟨T,tT,fun m hm => (lines m hm).1,Subset.antisymm ?_ ?_⟩
  · intro p hp
    obtain ⟨m,hm,e⟩ := mem_biUnion.mp hp
    exact mem_erase.mpr ⟨fun t => (lines m hm).2 (t ▸ e),(lines m hm).1.sub e⟩
  · rw [← ub]
    exact biUnion_subset_biUnion_of_subset_left _ hT

theorem z_in (hq : Q ∈ G) : x ∈ U Q := by
  by_contra miss
  exact (mem_sdiff.mp d.xZ).2 (mem_biUnion.mpr ⟨Q,hq,mem_sdiff.mpr ⟨(mem_sdiff.mp d.xZ).1,miss⟩⟩)

theorem second (hy : y ∈ X) : ∃ Q ∈ G, R ≠ Q ∧ y ∈ U Q := by
  have n : (G.erase R).card = 2 := by rw [card_erase_of_mem d.hr,d.three]
  obtain ⟨Q,P,ne,e⟩ := card_eq_two.mp n
  obtain ⟨qr,q⟩ := mem_erase.mp (show Q ∈ G.erase R by rw [e]; simp)
  obtain ⟨pr,p⟩ := mem_erase.mp (show P ∈ G.erase R by rw [e]; simp)
  by_cases h : y ∈ U Q
  · exact ⟨Q,q,qr.symm,h⟩
  exact ⟨P,p,pr.symm,by
    by_contra b
    exact disjoint_left.mp (d.sep _ q _ p ne).2 (mem_sdiff.mpr ⟨hy,h⟩) (mem_sdiff.mpr ⟨hy,b⟩)⟩

theorem at_most_two : (R.filter fun l => x ∈ l).card ≤ 2 := by
  obtain ⟨Q,q,rq,xq⟩ := d.second (mem_sdiff.mp d.xZ).1
  have c := d.pair _ d.hr _ q rq
  have t := single_le_sum (f := fun p => (R.filter fun l => p ∈ l).card-1)
    (fun _ _ => Nat.zero_le _) xq
  omega

theorem unique_hit (hV : V ∈ R) (hB : B ∈ R) (ne : V ≠ B) (xV : x ∈ V) (xB : x ∈ B)
    (hA : A ∈ R \ S) (xA : x ∉ A) : Disjoint A (U (S∩R)) := by
  refine disjoint_left.mpr fun y yA ym => ?_
  obtain ⟨k,hk,yk⟩ := mem_biUnion.mp ym
  obtain ⟨Q,q,rq,yq⟩ := d.second ((d.line (mem_sdiff.mp hA).1).sub yA)
  have xy : x ≠ y := fun e => xA (e.symm ▸ yA)
  have c := d.pair _ d.hr _ q rq
  have t := sum_le_sum_of_subset_of_nonneg (f := fun p => (R.filter fun l => p ∈ l).card-1)
    (show {x,y} ⊆ U Q from insert_subset (d.z_in q) (singleton_subset_iff.mpr yq))
    (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair xy] at t
  have a : 1 < (R.filter fun l => x ∈ l).card :=
    one_lt_card.mpr ⟨V,mem_filter.mpr ⟨hV,xV⟩,B,mem_filter.mpr ⟨hB,xB⟩,ne⟩
  have b : 1 < (R.filter fun l => y ∈ l).card :=
    one_lt_card.mpr ⟨A,mem_filter.mpr ⟨(mem_sdiff.mp hA).1,yA⟩,k,
      mem_filter.mpr ⟨(mem_inter.mp hk).2,yk⟩,fun e => (mem_sdiff.mp hA).2 (e.symm ▸ (mem_inter.mp hk).1)⟩
  omega

theorem forced (hA : A ∈ R \ S) (a : ¬ Disjoint A (U (S∩R))) (hB : B ∈ R \ S)
    (ne : B ≠ A) (b : x ∉ B) : A.card = 7 ∧ (A ∩ U (S∩R)).card = 2 := by
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (Own R B).card from
    lt_of_lt_of_le (by decide) (d.priv _ d.hr B (mem_sdiff.mp hB).1))
  obtain ⟨T,c⟩ := d.own_cov (mem_sdiff.mp hB).1 hy
  rw [d.own_small hB b] at hy
  have e := d.force A hA a B hB ne b y hy T c
  have p := (mem_sdiff.mp hy).1
  exact (d.cond.2.2 y (memU (mem_sdiff.mp hB).1 p) (mem_sdiff.mp hy).2
    (fun e => b (e.symm ▸ p)) T c).2.2 A (mem_inter.mpr ⟨e,(mem_sdiff.mp hA).1⟩)

theorem twenty (hV : V ∈ R) (xV : x ∈ V) : (U (insert V (S∩R))).card = 20 := by
  obtain ⟨sz,di,_⟩ := d.cond.1 V hV xV
  rw [U,biUnion_insert]
  change (V ∪ U (S∩R)).card = 20
  rw [card_union_of_disjoint di,sz]
  exact congrArg (6 + ·) d.full

theorem twenty_five (hV : V ∈ R) (xV : x ∈ V) (hA : A ∈ R \ S) (ne : A ≠ V) :
    (U (insert A (insert V (S∩R)))).card = 25 := by
  have sub : insert V (S∩R) ⊆ R.erase A := by
    refine insert_subset (mem_erase.mpr ⟨ne.symm,hV⟩) (fun l hl => mem_erase.mpr ⟨?_,(mem_inter.mp hl).2⟩)
    exact fun e => (mem_sdiff.mp hA).2 (e ▸ (mem_inter.mp hl).1)
  have t : Own R A ⊆ A \ U (insert V (S∩R)) :=
    sdiff_subset_sdiff Subset.rfl (biUnion_subset_biUnion_of_subset_left _ sub)
  have hi := d.low (insert A (insert V (S∩R))) (fun l hl => d.line
    (insert_subset (mem_sdiff.mp hA).1 (insert_subset hV inter_subset_right) hl))
    ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [d.two]))))
  refine hi.antisymm ?_
  rw [U,biUnion_insert,← card_sdiff_add_card,show (insert V (S∩R)).biUnion id = U (insert V (S∩R)) from rfl,
    d.twenty hV xV]
  exact Nat.add_le_add_right ((d.priv R d.hr _ (mem_sdiff.mp hA).1).trans (card_le_card t)) 20

theorem no_two (hV : V ∈ R \ S) (xV : x ∈ V) (hA : A ∈ R \ S) (xA : x ∉ A)
    (hB : B ∈ R \ S) (xB : x ∉ B) (ne : A ≠ B)
    (a : ¬Disjoint A (U (S∩R))) (b : ¬Disjoint B (U (S∩R))) : False := by
  have na := (d.forced hA a hB ne.symm xB).1
  have nb := (d.forced hB b hA ne xA).1
  let H := insert V (S∩R)
  have hr : H ⊆ R := insert_subset (mem_sdiff.mp hV).1 inter_subset_right
  have ea : A ∉ H := by
    intro h
    rcases mem_insert.mp h with e|e
    · exact xA (e.symm ▸ xV)
    · exact (mem_sdiff.mp hA).2 (mem_inter.mp e).1
  have eb : B ∉ H := by
    intro h
    rcases mem_insert.mp h with e|e
    · exact xB (e.symm ▸ xV)
    · exact (mem_sdiff.mp hB).2 (mem_inter.mp e).1
  have big : 20 ≤ ∑ l ∈ H, l.card := by
    rw [← d.twenty (mem_sdiff.mp hV).1 xV]
    exact card_biUnion_le
  have sub : insert A (insert B H) ⊆ R := insert_subset (mem_sdiff.mp hA).1
    (insert_subset (mem_sdiff.mp hB).1 hr)
  have t := sum_le_sum_of_subset_of_nonneg (f := fun l : N => l.card) sub (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simp [ne,ea]),sum_insert eb,na,nb] at t
  have p := d.per R d.hr
  omega

theorem choose_rows (hV : V ∈ R \ S) (xV : x ∈ V) :
    ∃ A ∈ R \ S, ∃ B ∈ R \ S, V ≠ A ∧ V ≠ B ∧ A ≠ B ∧
      x ∉ B ∧ Disjoint B (U (S∩R)) := by
  have n : ((R \ S).erase V).card = 2 := by
    have k := card_sdiff_add_card_inter R S
    rw [inter_comm,d.two,((d.fam R).mp d.hr).2.1] at k
    rw [card_erase_of_mem hV]
    omega
  obtain ⟨A,B,ne,e⟩ := card_eq_two.mp n
  obtain ⟨av,a⟩ := mem_erase.mp (show A ∈ (R \ S).erase V by rw [e]; simp)
  obtain ⟨bv,b⟩ := mem_erase.mp (show B ∈ (R \ S).erase V by rw [e]; simp)
  by_cases xa : x ∈ A
  · have xb : x ∉ B := by
      intro xb
      have t : ({V,A,B} : F) ⊆ R.filter fun l => x ∈ l := by
        refine insert_subset (mem_filter.mpr ⟨(mem_sdiff.mp hV).1,xV⟩) ?_
        exact insert_subset (mem_filter.mpr ⟨(mem_sdiff.mp a).1,xa⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_sdiff.mp b).1,xb⟩))
      have m := (card_le_card t).trans d.at_most_two
      simp [av.symm,bv.symm,ne] at m
    exact ⟨A,a,B,b,av.symm,bv.symm,ne,xb,
      d.unique_hit (mem_sdiff.mp hV).1 (mem_sdiff.mp a).1 av.symm xV xa b xb⟩
  by_cases xb : x ∈ B
  · exact ⟨B,b,A,a,bv.symm,av.symm,ne.symm,xa,
      d.unique_hit (mem_sdiff.mp hV).1 (mem_sdiff.mp b).1 bv.symm xV xb a xa⟩
  by_cases h : Disjoint B (U (S∩R))
  · exact ⟨A,a,B,b,av.symm,bv.symm,ne,xb,h⟩
  exact ⟨B,b,A,a,bv.symm,av.symm,ne.symm,xa,Classical.byContradiction fun hn => d.no_two hV xV a xa b xb ne hn h⟩

theorem rows : ∃ V ∈ R \ S, ∃ A ∈ R \ S, ∃ B ∈ R \ S,
    x ∈ V ∧ V ≠ A ∧ V ≠ B ∧ A ≠ B ∧ x ∉ B ∧ Disjoint B (U (S∩R)) ∧
    (U (insert V (S∩R))).card = 20 ∧
    (U (insert A (insert V (S∩R)))).card = 25 ∧
    (U (insert B (insert V (S∩R)))).card = 25 ∧
    (Disjoint A (U (S∩R)) ∨ (A.card = 7 ∧ (A ∩ U (S∩R)).card = 2)) := by
  obtain ⟨V,v,xv⟩ := d.exists_v
  obtain ⟨A,a,B,b,va,vb,ab,xb,di⟩ := d.choose_rows v xv
  have r := (mem_sdiff.mp v).1
  refine ⟨V,v,A,a,B,b,xv,va,vb,ab,xb,di,d.twenty r xv,
    d.twenty_five r xv a va.symm,d.twenty_five r xv b vb.symm,?_⟩
  exact or_iff_not_imp_left.mpr fun n => d.forced a n b ab.symm xb

end Block

end
end W24KRows
end

section
namespace W24KRows
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical
noncomputable section

variable {X m l k V : N} {R S T P J : F} {G : Finset F} {x y z : Pt}

def Agrees (X l : N) (T P : F) : Prop :=
  ∀ p ∈ l, ∀ q ∈ l, p ≠ q → ∀ u v : ℝ,
    (T.filter fun m => trace X p q u v m = 0).card =
    (P.filter fun m => trace X p q u v m = 0).card

theorem supports_eq (gc : IsGC 7 X) (hy : y ∈ X) (ct : Cov X y T) (cp : Cov X y P) :
    T = P := by
  have s := pencilSeparates (T := T) ct hy
  have t := pencilSeparates (T := P) cp hy
  have dvd := gc_separator_multiple gc t.1 s.1
    (pencilNonzero (T := T) (X := X) ct.2.1) t.2.2 s.2.2
  apply eq_of_subset_of_card_le _ (cp.1.trans ct.1.symm).le
  intro l hl
  have d : lin X l ∣ pencil X P := (dvd_prod_of_mem (lin X) hl).trans dvd
  obtain ⟨m,hm,e⟩ := cp_factor (lin_prime (linDegree (X := X) (l := l) (ct.2.1 l hl)))
    P (lin X) d
  rwa [linEq (X := X) (l := l) (t := m) (ct.2.1 l hl) (cp.2.1 m hm) e]

namespace Block
variable (d : Block X G R x S)
include d

theorem node (hy : y ∈ U R) : y ∈ X := by
  obtain ⟨m,hm,e⟩ := mem_biUnion.mp hy
  exact (d.line hm).sub e

theorem compare_clean (r : ℕ) (sj : S ∩ R ⊆ J) (jr : J ⊆ R)
    (xj : x ∈ U J) (kr : J.card + r = 7)
    (size : (U J).card + (r+2)*(r+1)/2 + 1 = 36)
    (lj : l ∈ J) (clean : Disjoint l (U (S ∩ R)))
    (yr : y ∈ U R) (zr : z ∈ U R) (yj : y ∉ U J) (zj : z ∉ U J)
    (ct : Cov X y T) (cp : Cov X z P) : Agrees X l T P := by
  by_cases yz : y = z
  · subst z
    rw [supports_eq d.gc (d.node yr) ct cp]
    exact fun _ _ _ _ _ _ _ => rfl
  have sub : U (S ∩ R) ⊆ U J := biUnion_subset_biUnion_of_subset_left _ sj
  have yt := d.cond.2.2 y yr (fun h => yj (sub h)) (fun e => yj (e ▸ xj)) T ct
  have zp := d.cond.2.2 z zr (fun h => zj (sub h)) (fun e => zj (e ▸ xj)) P cp
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (S ∩ R).card by rw [d.two];decide)
  have ls : ∀ m ∈ J, IsLine X m := fun m hm => d.line (jr hm)
  have kt : k ∉ T := disjoint_right.mp yt.1 hk
  have kp : k ∉ P := disjoint_right.mp zp.1 hk
  obtain ⟨a,b,ha,hb,dvd⟩ := project (K := J) (T := T) (V := P) d.gc r kr size ls
    (d.node yr) (d.node zr) yz yj zj ct cp (sj hk) kt kp
  have empty := disjoint_iff_inter_eq_empty.mp clean
  have lt : l ∉ T := fun h => by
    have e := (yt.2.2 l (mem_inter.mpr ⟨h,jr lj⟩)).2
    rw [empty,card_empty] at e
    contradiction
  have lp : l ∉ P := fun h => by
    have e := (zp.2.2 l (mem_inter.mpr ⟨h,jr lj⟩)).2
    rw [empty,card_empty] at e
    contradiction
  intro p hp q hq ne
  exact trace_order (ls l lj) hp hq ne ct.2.1 cp.2.1 (ct.1.trans cp.1.symm)
    lt lp ha hb ((dvd_prod_of_mem (lin X) lj).trans dvd)

theorem match_clean (hV : V ∈ R \ S) (xV : x ∈ V)
    (hl : l ∈ R \ S) (clean : Disjoint l (U (S ∩ R)))
    (yr : y ∈ U R) (zr : z ∈ U R)
    (yj : y ∉ l ∪ V ∪ U (S ∩ R)) (zj : z ∉ l ∪ V ∪ U (S ∩ R))
    (ct : Cov X y T) (cp : Cov X z P) : Agrees X l T P := by
  have vr := (mem_sdiff.mp hV).1
  have j : insert V (S ∩ R) ⊆ R := insert_subset vr inter_subset_right
  have xj := memU (show V ∈ insert V (S ∩ R) from mem_insert_self ..) xV
  have j3 : (insert V (S ∩ R)).card = 3 := by
    rw [card_insert_of_notMem (fun h => (mem_sdiff.mp hV).2 (mem_inter.mp h).1),d.two]
  by_cases e : l = V
  · subst l
    refine d.compare_clean 4 (subset_insert ..) j xj (by rw [j3])
      (by rw [d.twenty vr xV]) (mem_insert_self ..) clean yr zr ?_ ?_ ct cp
    · simpa [U] using yj
    simpa [U] using zj
  have incl : insert l (insert V (S ∩ R)) ⊆ R := insert_subset (mem_sdiff.mp hl).1 j
  have n : l ∉ insert V (S ∩ R) := fun h =>
    (mem_sdiff.mp hl).2 (mem_inter.mp ((mem_insert.mp h).resolve_left e)).1
  refine d.compare_clean 3 ((subset_insert ..).trans (subset_insert ..)) incl
    (mem_biUnion.mpr ⟨V,mem_insert_of_mem (mem_insert_self ..),xV⟩)
    (by rw [card_insert_of_notMem n,j3]) (by rw [d.twenty_five vr xV hl e])
    (mem_insert_self ..) clean yr zr ?_ ?_ ct cp
  · simpa [U,union_assoc] using yj
  simpa [U,union_assoc] using zj

end Block
end
end W24KRows
end

section
namespace W24KRows
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z : Pt}
def grid (K : F) (x : Pt) (l : N) := (l \ U K).erase x
def rest (X : N) (K : F) (y z : Pt) := X \ (U K ∪ {y,z})
structure Cost (X : N) (K : F) (y z : Pt) (J : F) : Prop where
  sy : y ∉ U J
  sz : z ∉ U J
  lines : ∀ l ∈ J, L X l
  bound : ∀ l, L X l → (l ∩ (rest X K y z \ U J)).card + J.card ≤ 5
variable {K J T' : F} {D H : N}

theorem Cost.debit (c : Cost X K y z J) (lv : L X v) (nv : v ∉ J)
    (hv : D ⊆ v) (hd : D ⊆ rest X K y z) (sub : T ⊆ J)
    (miss : ∀ m ∈ T, Disjoint m D) : D.card + T.card ≤ 5 := by
  have q : D ∩ U J ⊆ (J \ T).biUnion (fun m => v ∩ m) := by
    intro p hp
    obtain ⟨pd,pj⟩ := mem_inter.mp hp
    obtain ⟨m,mj,pm⟩ := mem_biUnion.mp pj
    exact mem_biUnion.mpr ⟨m,mem_sdiff.mpr ⟨mj,fun h => disjoint_left.mp (miss m h) pm pd⟩,
      mem_inter.mpr ⟨hv pd,pm⟩⟩
  have b : (D ∩ U J).card ≤ (J \ T).card := by
    refine ((card_le_card q).trans card_biUnion_le).trans ?_
    rw [card_eq_sum_ones (J \ T)]
    exact sum_le_sum fun m hm => lv.meet (c.lines _ (mem_sdiff.mp hm).1)
      (fun e => nv (e.symm ▸ (mem_sdiff.mp hm).1))
  have q' : D \ U J ⊆ v ∩ (rest X K y z \ U J) := by
    intro p hp
    obtain ⟨pd,pj⟩ := mem_sdiff.mp hp
    exact mem_inter.mpr ⟨hv pd,mem_sdiff.mpr ⟨hd pd,pj⟩⟩
  have hi := c.bound v lv
  have le := card_le_card q'
  have t := card_sdiff_add_card_inter D (U J)
  have a := card_sdiff_add_card_eq_card sub
  omega

theorem Cost.keep (c : Cost X K y z J) (lv : L X v) (nv : v ∉ J)
    (hv : D ⊆ v) (hd : D ⊆ rest X K y z) (big : 5 ≤ D.card) (mj : m ∈ J) :
    ¬ Disjoint m D := by
  intro dis
  have h := c.debit lv nv hv hd (singleton_subset_iff.mpr mj)
    (fun t ht => by obtain rfl := mem_singleton.mp ht; exact dis)
  rw [card_singleton] at h
  omega

theorem Cost.force (c : Cost X K y z J) (lv : L X v)
    (hd : v ⊆ rest X K y z) (big : 6 ≤ v.card) : v ∈ J := by
  by_contra nv
  have h := c.debit lv nv Subset.rfl hd (empty_subset _) (by simp)
  omega

theorem mem_grid {p : Pt} : p ∈ grid K x l ↔ p ∈ l ∧ p ∉ U K ∧ p ≠ x := by
  simp only [grid,mem_erase,mem_sdiff]
  tauto

theorem mem_rest {p : Pt} : p ∈ rest X K y z ↔ p ∈ X ∧ p ∉ U K ∧ p ≠ y ∧ p ≠ z := by
  simp only [rest,mem_sdiff,mem_union,mem_insert,mem_singleton]
  tauto

namespace Block
variable (d : Block X G R x S)
include d

theorem grid_size (hr : A ∈ R \ S) : (grid (S∩R) x A).card = 5 := by
  by_cases h : x ∈ A
  · obtain ⟨n,dis,-⟩ := d.cond.1 _ (mem_sdiff.mp hr).1 h
    rw [grid,sdiff_eq_self_of_disjoint dis,card_erase_of_mem h,n]
  · rw [grid,erase_eq_of_notMem (fun p => h (mem_sdiff.mp p).1),d.small_size hr h]

theorem grid_private (ha : A ∈ R \ S) (hb : B ∈ R \ S) (ne : A ≠ B)
    (hy : y ∈ grid (S∩R) x A) : y ∉ B := by
  obtain ⟨ya,yn,yx⟩ := mem_grid.mp hy
  intro yb
  have xs (v : N) (hv : v ∈ R \ S) (u : N) (hu : u ∈ R \ S)
      (n : u ≠ v) (yv : y ∈ v) (yu : y ∈ u) : x ∈ v := by
    by_contra m
    have ho : y ∈ Own R v := (d.own_small hv m).symm ▸ mem_sdiff.mpr ⟨yv,yn⟩
    exact (mem_sdiff.mp ho).2 (memU (mem_erase.mpr ⟨n,(mem_sdiff.mp hu).1⟩) yu)
  have t := (d.line (mem_sdiff.mp ha).1).meet (d.line (mem_sdiff.mp hb).1) ne
  exact yx (card_le_one.mp t _ (mem_inter.mpr ⟨ya,yb⟩) _
    (mem_inter.mpr ⟨xs _ ha _ hb ne.symm ya yb,xs _ hb _ ha ne yb ya⟩))

omit d in
theorem grid_UR (ha : A ∈ R \ S) (hy : y ∈ grid (S∩R) x A) :
    y ∈ U R \ (U (S∩R) ∪ {x}) := by
  obtain ⟨ya,yn,yx⟩ := mem_grid.mp hy
  exact mem_sdiff.mpr ⟨memU (mem_sdiff.mp ha).1 ya,fun h =>
    (mem_union.mp h).elim yn fun t => yx (mem_singleton.mp t)⟩
theorem found_cost (ha : A ∈ R \ S) (hb : B ∈ R \ S) (ab : A ≠ B)
    (hy : y ∈ grid (S∩R) x A) (hz : z ∈ grid (S∩R) x B)
    (cy : Cov X y T) (cz : Cov X z T') :
    ∃ J, T ∩ T' ⊆ J ∧ Cost X (S∩R) y z J := by
  have ne : y ≠ z := fun e => d.grid_private ha hb ab hy (e.symm ▸ (mem_grid.mp hz).1)
  obtain ⟨J,sub,_,h1,h2,h3,h4⟩ := d.cert y (grid_UR ha hy) z (grid_UR hb hz) ne _ _ cy cz
  exact ⟨J,sub,h1,h2,h3,h4⟩

theorem shared_AB_one (hV : V ∈ R \ S) (xV : x ∈ V)
    (ha : A ∈ R \ S) (hb : B ∈ R \ S) (ab : A ≠ B) (av : A ≠ V) (bv : B ≠ V)
    (hy : y ∈ grid (S∩R) x A) (hz : z ∈ grid (S∩R) x B)
    (cy : Cov X y T) (cz : Cov X z T') (hm : m ∈ T ∩ T') :
    ¬ Disjoint m (grid (S∩R) x A) := by
  obtain ⟨J,sub,c⟩ := d.found_cost ha hb ab hy hz cy cz
  obtain ⟨six,apart,no⟩ := d.cond.1 V (mem_sdiff.mp hV).1 xV
  have vr : V ⊆ rest X (S∩R) y z := by
    intro p hp
    refine mem_rest.mpr ⟨(d.line (mem_sdiff.mp hV).1).sub hp,disjoint_left.mp apart hp,?_,?_⟩
    · exact fun e => d.grid_private ha hV av hy (e ▸ hp)
    · exact fun e => d.grid_private hb hV bv hz (e ▸ hp)
  have vj := c.force (d.line (mem_sdiff.mp hV).1) vr six.ge
  have vne : V ≠ m := fun e => no y (mem_sdiff.mp (grid_UR ha hy)).1 T cy (e.symm ▸ (mem_inter.mp hm).1)
  let D := (grid (S∩R) x A).erase y
  have sz : D.card = 4 := by unfold D; rw [card_erase_of_mem hy,d.grid_size ha]
  have aj : A ∉ J := fun a => c.sy (memU a (mem_grid.mp hy).1)
  have da : D ⊆ A := fun p hp => (mem_grid.mp (mem_of_mem_erase hp)).1
  have dr : D ⊆ rest X (S∩R) y z := by
    intro p hp
    exact mem_rest.mpr ⟨(d.line (mem_sdiff.mp ha).1).sub (da hp),
      (mem_grid.mp (mem_of_mem_erase hp)).2.1,(mem_erase.mp hp).1,
      fun e => d.grid_private hb ha ab.symm hz (e ▸ da hp)⟩
  intro miss
  have mj : ({V,m} : F) ⊆ J := insert_subset vj (singleton_subset_iff.mpr (sub hm))
  have h := c.debit (d.line (mem_sdiff.mp ha).1) aj da dr mj (by
    intro l hl
    rcases mem_insert.mp hl with rfl|e
    · exact disjoint_right.mpr fun p hp => d.grid_private ha hV av (mem_of_mem_erase hp)
    · obtain rfl := mem_singleton.mp e
      exact miss.mono_right (erase_subset _ _))
  rw [sz,card_pair vne] at h
  contradiction

theorem shared_AB (hV : V ∈ R \ S) (xV : x ∈ V)
    (ha : A ∈ R \ S) (hb : B ∈ R \ S) (ab : A ≠ B) (av : A ≠ V) (bv : B ≠ V)
    (hy : y ∈ grid (S∩R) x A) (hz : z ∈ grid (S∩R) x B)
    (cy : Cov X y T) (cz : Cov X z T') (hm : m ∈ T ∩ T') :
    ¬ Disjoint m (grid (S∩R) x A) ∧ ¬ Disjoint m (grid (S∩R) x B) :=
  ⟨d.shared_AB_one hV xV ha hb ab av bv hy hz cy cz hm,
   d.shared_AB_one hV xV hb ha ab.symm bv av hz hy cz cy (inter_comm T T' ▸ hm)⟩

theorem shared_V (hV : V ∈ R \ S) (xV : x ∈ V)
    (ha : A ∈ R \ S) (av : A ≠ V)
    (hy : y ∈ grid (S∩R) x A) (hz : z ∈ grid (S∩R) x V)
    (cy : Cov X y T) (cz : Cov X z T') (hm : m ∈ T ∩ T') :
    ¬ Disjoint m V ∧
      ∀ B ∈ R \ S, B ≠ A → B ≠ V → x ∉ B → ¬ Disjoint m (grid (S∩R) x B) := by
  obtain ⟨J,sub,c⟩ := d.found_cost ha hV av hy hz cy cz
  obtain ⟨six,apart,_⟩ := d.cond.1 V (mem_sdiff.mp hV).1 xV
  have zj := (mem_grid.mp hz).1
  have vr : V.erase z ⊆ rest X (S∩R) y z := by
    intro p hp
    obtain ⟨pz,pv⟩ := mem_erase.mp hp
    exact mem_rest.mpr ⟨(d.line (mem_sdiff.mp hV).1).sub pv,disjoint_left.mp apart pv,
      fun e => d.grid_private ha hV av hy (e ▸ pv),pz⟩
  have need : ∀ {l}, l ∈ J → ¬ Disjoint l (V.erase z) :=
    fun {_} h => c.keep (d.line (mem_sdiff.mp hV).1) (fun e => c.sz (memU e zj))
      (erase_subset z V) vr (by rw [card_erase_of_mem zj,six]) h
  refine ⟨fun miss => need (sub hm) (miss.mono_right (erase_subset _ _)),?_⟩
  intro B hb ba bv xb
  have bj : B ∉ J := by
    intro h
    obtain ⟨p,pb,pv⟩ := not_disjoint_iff.mp (need h)
    exact d.grid_private hV hb bv.symm (mem_grid.mpr ⟨mem_of_mem_erase pv,
      disjoint_left.mp apart (mem_of_mem_erase pv),fun e => xb (e ▸ pb)⟩) pb
  refine c.keep (d.line (mem_sdiff.mp hb).1) bj (fun p hp => (mem_grid.mp hp).1)
    ?_ (d.grid_size hb).ge (sub hm)
  intro p hp
  exact mem_rest.mpr ⟨(d.line (mem_sdiff.mp hb).1).sub (mem_grid.mp hp).1,(mem_grid.mp hp).2.1,
    fun e => d.grid_private hb ha ba hp (e.symm ▸ (mem_grid.mp hy).1),
    fun e => d.grid_private hb hV bv hp (e.symm ▸ (mem_grid.mp hz).1)⟩

end Block

end
end W24KRows
end

section
namespace W24KRows
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z : Pt}
variable {T' K : F} {D : N}
/- Degree bound using a line substitution, adapted from PR 396425. -/
open MvPolynomial in
theorem compose_degree (P Q : Polynomial ℝ) (dP : P.natDegree ≤ 1) (dQ : Q.natDegree ≤ 1)
    (f : Curve) : (MvPolynomial.aeval ![P,Q] f).natDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s hs
  rw [MvPolynomial.aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
  have a : (P ^ s 0).natDegree ≤ s 0 := by
    simpa using (Polynomial.natDegree_pow_le (p := P) (n := s 0)).trans (Nat.mul_le_mul_left _ dP)
  have b : (Q ^ s 1).natDegree ≤ s 1 := by
    simpa using (Polynomial.natDegree_pow_le (p := Q) (n := s 1)).trans (Nat.mul_le_mul_left _ dQ)
  have c := MvPolynomial.le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two] at c
  have bound := Polynomial.natDegree_C_mul_le (MvPolynomial.coeff s f) (P ^ s 0 * Q ^ s 1)
  simpa [mul_assoc] using bound.trans (Polynomial.natDegree_mul_le.trans ((Nat.add_le_add a b).trans c))

open Polynomial in
theorem linear_degree (a b : ℝ) : (C a * Polynomial.X + C b).natDegree ≤ 1 := by
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le)
    (by rw [natDegree_C]; decide))

theorem zero_cap (la : L X A) (ya : y ∈ A) (sub : D ⊆ A)
    (f : Curve) (nz : valAt y f ≠ 0) (van : ∀ p ∈ D, valAt p f = 0) : D.card ≤ f.totalDegree := by
  obtain ⟨P,Q,r,a,b,e⟩ : ∃ (P Q : Polynomial ℝ) (r : Pt → ℝ),
      P.natDegree ≤ 1 ∧ Q.natDegree ≤ 1 ∧ ∀ p ∈ A,
        (P.eval (r p),Q.eval (r p)) = p := by
    obtain ⟨⟨u,v,w⟩,h,line⟩ := la
    rcases h with h|h
    · refine ⟨Polynomial.C (-v/u)*Polynomial.X+Polynomial.C (-w/u),Polynomial.X,Prod.snd,
        linear_degree _ _,Polynomial.natDegree_X_le,?_⟩
      intro p hp
      rw [line] at hp
      have q : u*p.1+v*p.2+w=0 := (mem_filter.mp hp).2
      change u ≠ 0 at h
      simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
      exact Prod.ext (by dsimp; field_simp; linarith) rfl
    · refine ⟨Polynomial.X,Polynomial.C (-u/v)*Polynomial.X+Polynomial.C (-w/v),Prod.fst,
        Polynomial.natDegree_X_le,linear_degree _ _,?_⟩
      intro p hp
      rw [line] at hp
      have q : u*p.1+v*p.2+w=0 := (mem_filter.mp hp).2
      change v ≠ 0 at h
      simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
      exact Prod.ext rfl (by dsimp; field_simp; linarith)
  let g := MvPolynomial.aeval ![P,Q] f
  have eq (p) (hp : p ∈ A) : g.eval (r p) = valAt p f := by
    have hom : (Polynomial.aeval (r p)).comp (MvPolynomial.aeval ![P,Q]) = valAt p := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simpa [valAt,Polynomial.aeval_def] using congrArg Prod.fst (e p hp)
      · simpa [valAt,Polynomial.aeval_def] using congrArg Prod.snd (e p hp)
    simpa [Polynomial.aeval_def,g] using AlgHom.congr_fun hom f
  have nn : g ≠ 0 := fun t => nz (by rw [← eq y ya,t,Polynomial.eval_zero])
  have m : D.image r ⊆ g.roots.toFinset := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    rw [Multiset.mem_toFinset,Polynomial.mem_roots nn,Polynomial.IsRoot.def,eq p (sub hp)]
    exact van p hp
  have inj : Set.InjOn r D := by
    intro p hp q hq h
    have t := e p (sub hp)
    rw [h,e q (sub hq)] at t
    exact t.symm
  rw [← card_image_of_injOn inj]
  exact (card_le_card m).trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' g).trans (compose_degree _ _ a b f)))

namespace Block
variable (d : Block X G R x S)
include d

theorem private_eq (hv : V ∈ R \ S) (xv : x ∈ V) (ha : A ∈ R \ S) (av : A ≠ V) :
    Own R A = grid (S∩R) x A := by
  have s : Own R A ⊆ grid (S∩R) x A := by
    intro p hp
    obtain ⟨pa,no⟩ := mem_sdiff.mp hp
    refine mem_grid.mpr ⟨pa,?_,fun e => no (memU (mem_erase.mpr ⟨av.symm,(mem_sdiff.mp hv).1⟩)
      (e.symm ▸ xv))⟩
    intro t
    obtain ⟨l,hl,pl⟩ := mem_biUnion.mp t
    exact no (memU (mem_erase.mpr ⟨fun e => (mem_sdiff.mp ha).2 (e ▸ (mem_inter.mp hl).1),
      (mem_inter.mp hl).2⟩) pl)
  exact eq_of_subset_of_card_le s ((d.grid_size ha).le.trans (d.priv _ d.hr _ (mem_sdiff.mp ha).1))

theorem grid_det (hv : V ∈ R \ S) (xv : x ∈ V) (ha : A ∈ R \ S) (av : A ≠ V)
    (hy : y ∈ grid (S∩R) x A) (hz : z ∈ grid (S∩R) x A) (yz : y ≠ z)
    (cy : Cov X y T) (cz : Cov X z T') {I : F} (it : I ⊆ T ∩ T') (ir : Disjoint I R) :
    ∃ f : Curve, f.totalDegree + I.card ≤ 3 ∧ valAt y f ≠ 0 ∧
      (∀ p ∈ grid (S∩R) x A, p ≠ y → p ≠ z → p ∉ U I → valAt p f = 0) ∧
      (∀ p ∈ M X R \ U I, valAt p f = 0) := by
  have ar := (mem_sdiff.mp ha).1
  have la := d.line ar
  have own := d.private_eq hv xv ha av
  have cy' := hy
  have cz' := hz
  rw [← own] at cy' cz'
  obtain ⟨py,yout⟩ := mem_sdiff.mp cy'
  obtain ⟨pz,zout⟩ := mem_sdiff.mp cz'
  have n : (R.erase A).card + 3 = 7 := by
    rw [card_erase_of_mem ar,((d.fam R).mp d.hr).2.1]
  have sz : (U (R.erase A)).card = 25 := by
    have t := ((d.fam R).mp d.hr).2.2
    have u : U R = A ∪ U (R.erase A) := by
      conv_lhs => rw [← insert_erase ar]
      rw [U,biUnion_insert]
      rfl
    rw [u,← card_sdiff_add_card] at t
    have k : (A \ U (R.erase A)).card = 5 := by change (Own R A).card = _; rw [own,d.grid_size ha]
    omega
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (S∩R).card by rw [d.two]; decide)
  have ke : k ∈ R.erase A := mem_erase.mpr ⟨fun e =>
    (mem_sdiff.mp ha).2 (e ▸ (mem_inter.mp hk).1),(mem_inter.mp hk).2⟩
  have miss {y : Pt} {T : F} (hy : y ∈ grid (S∩R) x A) (cy : Cov X y T) : k ∉ T := by
    obtain ⟨pa,pd,px⟩ := mem_grid.mp hy
    exact fun h => disjoint_left.mp (d.cond.2.2 _ (memU ar pa) pd px.symm _ cy).1 h hk
  obtain ⟨f,deg,e,_,van⟩ := Paired.common d.gc 3 n (by change (U (R.erase A)).card + _ + 1 = _; rw [sz])
    (fun l hl => d.line (mem_of_mem_erase hl)) (la.sub py) (la.sub pz) yz yout zout cy cz ke
    (miss hy cy) (miss hz cz) (it.trans inter_subset_left) (it.trans inter_subset_right)
    (ir.mono_right (erase_subset _ _))
  refine ⟨f,deg,e,?_,?_⟩
  · intro p hp nyt nzt no
    rw [← own] at hp
    obtain ⟨pa,mu⟩ := mem_sdiff.mp hp
    exact van p (mem_sdiff.mpr ⟨mem_rest.mpr ⟨la.sub pa,mu,nyt,nzt⟩,no⟩)
  · intro p hp
    obtain ⟨h,no⟩ := mem_sdiff.mp hp
    obtain ⟨px,np⟩ := mem_sdiff.mp h
    refine van p (mem_sdiff.mpr ⟨mem_rest.mpr ⟨px,?_,fun e => np (memU ar (e.symm ▸ py)),
      fun e => np (memU ar (e.symm ▸ pz))⟩,no⟩)
    exact fun t => np (biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _) t)

theorem shared_AA (hv : V ∈ R \ S) (xv : x ∈ V) (ha : A ∈ R \ S) (av : A ≠ V)
    (hy : y ∈ grid (S∩R) x A) (hz : z ∈ grid (S∩R) x A) (yz : y ≠ z)
    (cy : Cov X y T) (cz : Cov X z T') (hm : m ∈ T ∩ T') (mr : m ∉ R) :
    ¬ Disjoint m (grid (S∩R) x A) ∧ ¬ Disjoint m (M X R) := by
  obtain ⟨f,deg,nz,vg,vm⟩ := d.grid_det hv xv ha av hy hz yz cy cz (singleton_subset_iff.mpr hm)
    (disjoint_singleton_left.mpr mr)
  have e : U {m} = m := by simp [U]
  rw [e] at vg vm
  rw [card_singleton] at deg
  constructor
  · intro miss
    let D := ((grid (S∩R) x A).erase y).erase z
    have n : D.card = 3 := by
      unfold D
      rw [card_erase_of_mem (mem_erase.mpr ⟨yz.symm,hz⟩),card_erase_of_mem hy,d.grid_size ha]
    have s : D ⊆ grid (S∩R) x A := (erase_subset _ _).trans (erase_subset _ _)
    have c := zero_cap (d.line (mem_sdiff.mp ha).1) (mem_grid.mp hy).1
      (show D ⊆ A from fun p hp => (mem_grid.mp (s hp)).1) f nz (by
      intro p hp
      obtain ⟨pz,hp⟩ := mem_erase.mp hp
      obtain ⟨py,pg⟩ := mem_erase.mp hp
      exact vg p pg py pz (disjoint_right.mp miss pg))
    omega
  · intro miss
    rw [sdiff_eq_self_of_disjoint miss.symm] at vm
    have t := vanishing_zero (d.small _ d.hr).1 f (by omega) vm
    exact nz (by rw [t,map_zero])

end Block

end
end W24KRows
end

section
namespace W24KRows
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z : Pt}
variable {T' K J : F} {p : Pt}

namespace Block
variable (d : Block X G R x S)
include d

theorem six_private (hV : V ∈ R \ S) (xV : x ∈ V)
    (ha : A ∈ R \ S) (xa : x ∉ A) : Disjoint A V := by
  refine disjoint_right.mpr fun p pv pa => ?_
  have av : V ≠ A := fun e => xa (e ▸ xV)
  have nn : p ≠ x := fun e => xa (e ▸ pa)
  have nh := disjoint_left.mp (d.cond.1 _ (mem_sdiff.mp hV).1 xV).2.1 pv
  exact d.grid_private hV ha av (mem_grid.mpr ⟨pv,nh,nn⟩) pa

theorem shared_VV (hV : V ∈ R \ S) (xV : x ∈ V)
    (ha : A ∈ R \ S) (xa : x ∉ A) (hb : B ∈ R \ S) (xb : x ∉ B) (ab : A ≠ B)
    (hy : y ∈ grid (S∩R) x V) (hz : z ∈ grid (S∩R) x V) (ne : y ≠ z)
    (cy : Cov X y T) (cz : Cov X z T') (hm : m ∈ T ∩ T') :
    ¬ Disjoint m (grid (S∩R) x A) := by
  obtain ⟨J,s,_,e,f,g,h⟩ := d.cert y (grid_UR hV hy) z (grid_UR hV hz) ne _ _ cy cz
  have c : Cost X (S∩R) y z J := ⟨e,f,g,h⟩
  have yv := (mem_grid.mp hy).1
  have zv := (mem_grid.mp hz).1
  have force (l : N) (hl : l ∈ R \ S) (xl : x ∉ l)
      (u : N) (uj : u ∈ J) (vu : Disjoint u (grid (S∩R) x l)) : l ∈ J := by
    by_contra lj
    have di := d.six_private hV xV hl xl
    apply c.keep (d.line (mem_sdiff.mp hl).1) lj
      (show grid (S∩R) x l ⊆ l from fun p hp => (mem_grid.mp hp).1) ?_ (d.grid_size hl).ge uj vu
    intro p hp
    obtain ⟨pl,pd,_⟩ := mem_grid.mp hp
    exact mem_rest.mpr ⟨(d.line (mem_sdiff.mp hl).1).sub pl,pd,
      fun e => disjoint_left.mp di pl (e.symm ▸ yv),fun e => disjoint_left.mp di pl (e.symm ▸ zv)⟩
  intro miss
  have aj := force _ ha xa m (s hm) miss
  have bj := force _ hb xb A aj (disjoint_right.mpr fun _ t => d.grid_private hb ha ab.symm t)
  obtain ⟨six,di,_⟩ := d.cond.1 _ (mem_sdiff.mp hV).1 xV
  let D := (V.erase y).erase z
  have n : D.card = 4 := by
    unfold D
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,zv⟩),card_erase_of_mem yv,six]
  have dv : D ⊆ V := (erase_subset _ _).trans (erase_subset _ _)
  have dr : D ⊆ rest X (S∩R) y z := by
    intro p hp
    exact mem_rest.mpr ⟨(d.line (mem_sdiff.mp hV).1).sub (dv hp),disjoint_left.mp di (dv hp),
      (mem_erase.mp (mem_of_mem_erase hp)).1,(mem_erase.mp hp).1⟩
  have t := c.debit (d.line (mem_sdiff.mp hV).1) (fun lj => c.sy (memU lj yv)) dv dr
    (show ({A,B} : F) ⊆ J from insert_subset aj (singleton_subset_iff.mpr bj)) (by
      intro l hl
      rcases mem_insert.mp hl with h|h
      · rw [h]; exact (d.six_private hV xV ha xa).mono_right dv
      · rw [mem_singleton.mp h]; exact (d.six_private hV xV hb xb).mono_right dv)
  rw [card_pair ab,n] at t
  contradiction

theorem grid_line (ha : A ∈ R \ S) (hy : y ∈ grid (S∩R) x A)
    (pD : p ∈ U (S∩R)) :
    ∃ m, L X m ∧ p ∈ m ∧ (∀ k∈S∩R,(k∩m).card = 1) ∧
      ∃ T, Cov X y T ∧ m ∈ T := by
  obtain ⟨T,c⟩ : ∃ T, Cov X y T := by
    apply d.own_cov (mem_sdiff.mp ha).1
    obtain ⟨ya,yn,yx⟩ := mem_grid.mp hy
    refine mem_sdiff.mpr ⟨ya,?_⟩
    intro h
    obtain ⟨l,hl,pl⟩ := mem_biUnion.mp h
    obtain ⟨la,lr⟩ := mem_erase.mp hl
    by_cases ls : l ∈ S
    · exact yn (memU (mem_inter.mpr ⟨ls,lr⟩) pl)
    exact d.grid_private ha (mem_sdiff.mpr ⟨lr,ls⟩) la.symm hy pl
  obtain ⟨k,hk,pk⟩ := mem_biUnion.mp pD
  have py : p ≠ y := fun e => (mem_grid.mp hy).2.1 (e ▸ pD)
  have pt : p ∈ U T := by
    rw [c.2.2]
    exact mem_erase.mpr ⟨py,(d.line (mem_inter.mp hk).2).sub pk⟩
  obtain ⟨m,hm,pm⟩ := mem_biUnion.mp pt
  obtain ⟨ya,yn,yx⟩ := mem_grid.mp hy
  exact ⟨m,c.2.1 _ hm,pm,(d.cond.2.2 _ (memU (mem_sdiff.mp ha).1 ya) yn yx.symm _ c).2.1 _ hm,T,c,hm⟩

end Block

end
end W24KRows
end

section
namespace W24KRows
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z : Pt}
variable {T' K J : F} {p : Pt}
def pencil (X : N) (K : F) (A : N) (p : Pt) : F :=
  X.powerset.filter fun m => L X m ∧ p ∈ m ∧ m ≠ A ∧ ∀ k∈K,(k∩m).card=1

theorem mem_pencil : m ∈ pencil X K A p ↔
    L X m ∧ p ∈ m ∧ m ≠ A ∧ ∀ k∈K,(k∩m).card=1 :=
  mem_filter.trans (and_iff_right_of_imp fun h => mem_powerset.mpr h.1.sub)

namespace Block
variable (d : Block X G R x S)
include d

theorem pencil_bound (ha : A ∈ R \ S)
    (hit : (A∩U (S∩R)).card = 2) (pa : p ∈ A) :
    (pencil X (S∩R) A p).card ≤ 6 := by
  obtain ⟨q,hq,ne⟩ := exists_mem_ne (show 1 < (A∩U (S∩R)).card by rw [hit];decide) p
  obtain ⟨qa,qd⟩ := mem_inter.mp hq
  obtain ⟨k,hk,qk⟩ := mem_biUnion.mp qd
  have lk := d.line (mem_inter.mp hk).2
  have la := d.line (mem_sdiff.mp ha).1
  have ak : A ≠ k := fun e => (mem_sdiff.mp ha).2 (e.symm ▸ (mem_inter.mp hk).1)
  have pk : p ∉ k := fun h => ne (card_le_one.mp (la.meet lk ak) _
    (mem_inter.mpr ⟨qa,qk⟩) _ (mem_inter.mpr ⟨pa,h⟩))
  have ex : ∀ m ∈ pencil X (S∩R) A p, ∃ r ∈ k.erase q, r ∈ m := by
    intro m hm
    obtain ⟨lm,pm,ma,t⟩ := mem_pencil.mp hm
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (k∩m).card by rw [t _ hk];decide)
    obtain ⟨rk,rm⟩ := mem_inter.mp hr
    exact ⟨r,mem_erase.mpr ⟨fun e => ne (card_le_one.mp (lm.meet la ma) _
      (mem_inter.mpr ⟨e ▸ rm,qa⟩) _ (mem_inter.mpr ⟨pm,pa⟩)),rk⟩,rm⟩
  choose! f hf ft using ex
  have i : Set.InjOn f ↑(pencil X (S∩R) A p) := by
    intro l hl m hm e
    by_contra ne'
    obtain ⟨ll,pl,_⟩ := mem_pencil.mp hl
    obtain ⟨lm,pm,_⟩ := mem_pencil.mp hm
    have u := card_le_one.mp (ll.meet lm ne') _ (mem_inter.mpr ⟨pl,pm⟩) _
      (mem_inter.mpr ⟨ft l hl,e.symm ▸ ft m hm⟩)
    exact pk (u.symm ▸ mem_of_mem_erase (hf l hl))
  have s := card_le_card_of_injOn f (fun m hm => hf m hm) i
  change q ∈ k at qk
  rw [card_erase_of_mem qk] at s
  have t := d.cap _ lk
  omega

theorem off (ha : A ∈ R \ S) (pa : p ∈ A) (pd : p ∈ U (S∩R))
    (hm : m ∈ pencil X (S∩R) A p) : m ∉ R := by
  intro mr
  obtain ⟨_,pm,ma,w⟩ := mem_pencil.mp hm
  obtain ⟨k,hk,pk⟩ := mem_biUnion.mp pd
  have ak : A ≠ k := fun e => (mem_sdiff.mp ha).2 (e.symm ▸ (mem_inter.mp hk).1)
  have mk : m ≠ k := by
    intro e
    subst m
    have n := w _ hk
    rw [inter_self] at n
    have b := d.priv _ d.hr _ mr
    have t : (Own R k).card ≤ k.card := card_le_card sdiff_subset
    omega
  obtain ⟨Q,q,rq,pq⟩ := d.second ((d.line mr).sub pm)
  have c := d.pair _ d.hr _ q rq
  have t := single_le_sum (f := fun p => (R.filter fun l => p ∈ l).card-1)
    (fun _ _ => Nat.zero_le _) pq
  have sub : ({m,A,k} : F) ⊆ R.filter fun l => p ∈ l :=
    insert_subset (mem_filter.mpr ⟨mr,pm⟩) (insert_subset
      (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,pa⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_inter.mp hk).2,pk⟩)))
  have b := card_le_card sub
  simp only [card_insert_of_notMem (show m ∉ ({A,k} : F) by simp [ma,mk]),card_pair ak] at b
  omega

def active (X : N) (K : F) (x : Pt) (A : N) (p : Pt) (C : N) :=
  (pencil X K A p).filter fun m => ∃ y ∈ grid K x C, ∃ T, Cov X y T ∧ m ∈ T

theorem active_five (ha : A ∈ R \ S) (pa : p ∈ A) (pd : p ∈ U (S∩R)) (hc : v ∈ R \ S)
    (no : ∀ y ∈ grid (S∩R) x v, ∀ T, Cov X y T → A ∉ T)
    (each : ∀ y ∈ grid (S∩R) x v, ∀ z ∈ grid (S∩R) x v, y ≠ z →
      ∀ T T', Cov X y T → Cov X z T' → ∀ m ∈ T ∩ T', m ∉ R →
        ¬ Disjoint m (grid (S∩R) x A)) :
    5 ≤ (active X (S∩R) x A p v).card := by
  have ex := fun y hy => d.grid_line (y := y) hc hy pd
  have ex' : ∀ y ∈ grid (S∩R) x v, ∃ m ∈ active X (S∩R) x A p v,
      ∃ T, Cov X y T ∧ m ∈ T := by
    intro y hy
    obtain ⟨m,lm,pm,h,T,c,i⟩ := ex _ hy
    have ne : m ≠ A := fun e => no _ hy _ c (e ▸ i)
    exact ⟨m,mem_filter.mpr ⟨mem_pencil.mpr ⟨lm,pm,ne,h⟩,y,hy,T,c,i⟩,T,c,i⟩
  choose! f hf hu using ex'
  have i : Set.InjOn f ↑(grid (S∩R) x v) := by
    intro y hy z hz e
    by_contra yz
    obtain ⟨T,c,k⟩ := hu y hy
    obtain ⟨T',c',k'⟩ := hu z hz
    have h := (mem_filter.mp (hf y hy)).1
    have mr := d.off ha pa pd h
    obtain ⟨lm,pm,ma,_⟩ := mem_pencil.mp h
    obtain ⟨q,qm,qg⟩ := not_disjoint_iff.mp
      (each y hy z hz yz T T' c c' (f y) (mem_inter.mpr ⟨k,e.symm ▸ k'⟩) mr)
    have t := card_le_one.mp (lm.meet (d.line (mem_sdiff.mp ha).1) ma) _
      (mem_inter.mpr ⟨qm,(mem_grid.mp qg).1⟩) _ (mem_inter.mpr ⟨pm,pa⟩)
    exact (mem_grid.mp qg).2.1 (t.symm ▸ pd)
  rw [← d.grid_size hc]
  exact card_le_card_of_injOn f (fun y hy => hf y hy) i

theorem cross_four (hV : V ∈ R \ S) (xV : x ∈ V)
    (ha : A ∈ R \ S) (xa : x ∉ A) (hb : B ∈ R \ S) (xb : x ∉ B) (ab : A ≠ B)
    (pa : p ∈ A) (pd : p ∈ U (S∩R)) :
    4 ≤ ((pencil X (S∩R) A p).filter fun l => ¬ Disjoint l V ∧
       ¬ Disjoint l (grid (S∩R) x B)).card := by
  have av : A ≠ V := fun e => xa (e.symm ▸ xV)
  have bv : B ≠ V := fun e => xb (e.symm ▸ xV)
  have hit : ¬ Disjoint A (U (S∩R)) := not_disjoint_iff.mpr ⟨p,pa,pd⟩
  have ht := d.forced ha hit hb ab.symm xb
  have np := d.pencil_bound ha ht.2 pa
  have na : 5 ≤ (active X (S∩R) x A p A).card := d.active_five ha pa pd ha
    (fun _ hy _ cy h => cy.avoid h (mem_grid.mp hy).1)
    (fun _ hy _ hz n _ _ cy cz _ hm mr => (d.shared_AA hV xV ha av hy hz n cy cz hm mr).1)
  have no : ∀ z ∈ grid (S∩R) x V, ∀ T, Cov X z T → A ∉ T := by
    intro z hz T ct at'
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (grid (S∩R) x B).card by rw [d.grid_size hb]; decide)
    have own := d.private_eq hV xV hb bv
    obtain ⟨T',ct'⟩ := d.own_cov (mem_sdiff.mp hb).1 (own.symm ▸ hy)
    have a := d.force A ha hit B hb ab.symm xb y (mem_of_mem_erase hy) T' ct'
    exact (d.shared_V hV xV hb bv hy hz ct' ct (mem_inter.mpr ⟨a,at'⟩)).1 (d.six_private hV xV ha xa)
  have nv : 5 ≤ (active X (S∩R) x A p V).card := d.active_five ha pa pd hV no
    (fun _ hy _ hz n _ _ cy cz _ hm _ => d.shared_VV hV xV ha xa hb xb ab hy hz n cy cz hm)
  let E := active X (S∩R) x A p A
  let H := active X (S∩R) x A p V
  have un : (E ∪ H).card ≤ 6 := (card_le_card
    (show E ∪ H ⊆ pencil X (S∩R) A p from union_subset (filter_subset _ _) (filter_subset _ _))).trans np
  have t := card_union_add_card_inter E H
  change 5 ≤ E.card at na
  change 5 ≤ H.card at nv
  refine (show 4 ≤ (E ∩ H).card by omega).trans (card_le_card ?_)
  intro l hl
  obtain ⟨e,h⟩ := mem_inter.mp hl
  obtain ⟨r,y,hy,T,ct,i⟩ := mem_filter.mp e
  obtain ⟨_,z,hz,T',ct',j⟩ := mem_filter.mp h
  have v := d.shared_V hV xV ha av hy hz ct ct' (mem_inter.mpr ⟨i,j⟩)
  exact mem_filter.mpr ⟨r,v.1,v.2 _ hb ab.symm bv xb⟩

end Block

end
end W24KRows
end

section
namespace W24KRows
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z : Pt}

variable {D E Y : N} {J : F} {n : ℕ}

def Free (D : N) (n : ℕ) := ∀ f : Pt → ℝ, ∃ r : DSpace n, ∀ p ∈ D, valAt p r.val = f p

theorem Free.expand (h : Free D n)
    (u : ∀ y ∈ E, ∃ g : Curve, Separates n (D∪E) y g) : Free (D∪E) n := by
  intro f
  obtain ⟨r,fr⟩ := h f
  have ex (y : Pt) (hy : y ∈ E) : ∃ q : DSpace n, ∀ p ∈ D∪E, valAt p q.val = if p = y then 1 else 0 := by
    obtain ⟨g,d,v,z⟩ := u y hy
    refine ⟨⟨(valAt y g)⁻¹ • g,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
      ((MvPolynomial.totalDegree_smul_le _ _).trans d)⟩,?_⟩
    intro p hp
    change valAt p ((valAt y g)⁻¹ • g) = _
    rw [map_smul,smul_eq_mul]
    by_cases e : p = y
    · rw [if_pos e,e,inv_mul_cancel₀ v]
    · rw [if_neg e,z _ hp e,mul_zero]
  choose! q vq using ex
  refine ⟨r + ∑ y ∈ E, (f y - valAt y r.val) • q y,?_⟩
  intro p hp
  have eq : valAt p (∑ y ∈ E, (f y - valAt y r.val) • q y : DSpace n).val =
      ∑ y ∈ E, (f y - valAt y r.val) * (if p = y then 1 else 0) := by
    rw [Submodule.coe_sum,map_sum]
    exact sum_congr rfl fun y hy => by rw [Submodule.coe_smul_of_tower,map_smul,vq _ hy p hp,smul_eq_mul]
  rw [Submodule.coe_add,map_add,eq]
  by_cases e : p ∈ E
  · simp [e]
  · simp [e,fr p ((mem_union.mp hp).resolve_right e)]

theorem Free.empty (n : ℕ) : Free ∅ n := fun _ => ⟨0,by simp⟩

theorem Free.small (h : D.card ≤ n+1) : Free D n := by
  have one (p q : Pt) (e : p ≠ q) :
      ∃ l : Curve, l.totalDegree ≤ 1 ∧ valAt p l = 0 ∧ valAt q l ≠ 0 := by
    by_cases a : p.1 = q.1
    · refine ⟨form (0,1,-p.2),form_degree _,?_,?_⟩
      · simp [form_through,through]
      · rw [Ne,form_through]
        exact fun h => e (Prod.ext a (by unfold through at h; dsimp at h; linarith))
    · refine ⟨form (1,0,-p.1),form_degree _,?_,?_⟩
      · simp [form_through,through]
      · rw [Ne,form_through]
        exact fun h => a (by unfold through at h; dsimp at h; linarith)
  rw [← empty_union D]
  apply (Free.empty n).expand
  intro y hy
  choose! l dl zl nl using fun p (e : p ≠ y) => one p y e
  refine ⟨∏ p ∈ D.erase y, l p,(MvPolynomial.totalDegree_finsetProd _ _).trans ?_,?_,?_⟩
  · have t := sum_le_sum (s := D.erase y) (fun p hp => dl p (mem_erase.mp hp).1)
    rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hy] at t
    omega
  · rw [map_prod]
    exact prod_ne_zero_iff.mpr fun p hp => nl p (mem_erase.mp hp).1
  intro p hp ne
  rw [empty_union] at hp
  rw [map_prod]
  exact prod_eq_zero (mem_erase.mpr ⟨ne,hp⟩) (zl p ne)

theorem Free.layer (sub : Y ⊆ X) (lA : L X A) (h : (Y∩A).card ≤ n+2)
    (k : Free (Y\A) n) : Free Y (n+1) := by
  obtain ⟨u,_,e⟩ := lA
  have z (p) (hp : p ∈ Y) : valAt p (form u) = 0 ↔ p ∈ A := by
    rw [form_through,e,mem_filter,and_iff_right (sub hp)]
    rfl

  intro f
  obtain ⟨r,fr⟩ := Free.small (n := n+1) h f
  obtain ⟨w,fw⟩ := k (fun p => (f p - valAt p r.val) / valAt p (form u))
  have b := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp w.property
  have a := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp r.property
  refine ⟨⟨r.val + w.val * form u,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
    ((MvPolynomial.totalDegree_add ..).trans (max_le a
      ((MvPolynomial.totalDegree_mul ..).trans (Nat.add_le_add b (form_degree _)))))⟩,?_⟩
  intro p hp
  change valAt p (r.val + w.val * form u) = _
  rw [map_add,map_mul]
  by_cases e : p ∈ A
  · rw [(z p hp).mpr e,mul_zero,add_zero,fr _ (mem_inter.mpr ⟨hp,e⟩)]
  rw [fw _ (mem_sdiff.mpr ⟨hp,e⟩),div_mul_cancel₀ _ (mt (z p hp).mp e)]
  abel

theorem Free.cap (h : Free Y 6) : Y.card ≤ 28 := by
  have sur : Function.Surjective (samples Y 6) := by
    intro g
    obtain ⟨w,t⟩ := h (fun p => if e : p ∈ Y then g ⟨p,e⟩ else 0)
    refine ⟨w,?_⟩
    ext p
    change valAt p.val w.val = _
    rw [t p p.property,dif_pos p.property]
  have b := LinearMap.finrank_le_finrank_of_surjective sur
  rw [dim_space,Module.finrank_pi,Fintype.card_coe] at b
  exact b

theorem full_three (sub : Y ⊆ X) (sz : Y.card = 29)
    (jt : J.card = 3) (jl : ∀ l ∈ J, L X l) (small : ∀ l ∈ J,(Y∩l).card ≤ 6)
    (sep : ∀ z ∈ Y \ U J, ∃ f : Curve, Separates 6 Y z f)
    (hy : y ∈ Y ∩ U J) (f : Curve) (s : Separates 6 Y y f) : False := by
  obtain ⟨C,c,yc⟩ := mem_biUnion.mp (mem_inter.mp hy).2
  obtain ⟨A,B,_,e⟩ := card_eq_two.mp (show (J.erase C).card = 2 by
    rw [card_erase_of_mem c,jt])
  have a := mem_of_mem_erase (show A ∈ J.erase C by rw [e]; simp)
  have b := mem_of_mem_erase (show B ∈ J.erase C by rw [e]; simp)
  let D := (Y∩U J).erase y
  have ds : D ⊆ Y := (erase_subset _ _).trans inter_subset_left
  have free : Free D 6 := by
    apply Free.layer (n := 5) (ds.trans sub) (jl _ a)
      ((card_le_card (inter_subset_inter ds Subset.rfl)).trans ((small A a).trans (by decide)))
    have da : D \ A ⊆ Y := sdiff_subset.trans ds
    apply Free.layer (n := 4) (da.trans sub) (jl _ b)
      ((card_le_card (inter_subset_inter da Subset.rfl)).trans (small B b))
    apply Free.small
    have i : (D \ A) \ B ⊆ (Y ∩ C).erase y := by
      intro p hp
      obtain ⟨h,nb⟩ := mem_sdiff.mp hp
      obtain ⟨pd,na⟩ := mem_sdiff.mp h
      refine mem_erase.mpr ⟨(mem_erase.mp pd).1,mem_inter.mpr ⟨ds pd,?_⟩⟩
      obtain ⟨l,lj,pl⟩ := mem_biUnion.mp (mem_inter.mp (mem_of_mem_erase pd)).2
      by_cases eq : l = C
      · exact eq ▸ pl
      have m := mem_erase.mpr ⟨eq,lj⟩
      rw [e,mem_insert,mem_singleton] at m
      exact (m.elim (fun q => na (q ▸ pl)) (fun q => nb (q ▸ pl))).elim
    have bound := card_le_card i
    change y ∈ C at yc
    rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_inter.mp hy).1,yc⟩)] at bound
    have := small C c
    omega
  have eq : D ∪ (Y \ D) = Y := union_sdiff_of_subset ds
  have free' : Free (D ∪ (Y \ D)) 6 := by
    apply free.expand
    intro z hz
    rw [eq]
    by_cases zy : z = y
    · exact ⟨f,zy.symm ▸ s⟩
    obtain ⟨h,no⟩ := mem_sdiff.mp hz
    exact sep z (mem_sdiff.mpr ⟨h,fun q => no (mem_erase.mpr ⟨zy,mem_inter.mpr ⟨h,q⟩⟩)⟩)
  rw [eq] at free'
  have := free'.cap
  omega

theorem quotient (ct : Cov X y T) (yx : y ∈ X) (at' : A ∈ T) :
    ∃ f : Curve, Separates 6 (X \ A) y f := by
  let J := T.erase A
  have ls : ∀ l ∈ J, IsLine X l := fun l hl => ct.2.1 l (mem_of_mem_erase hl)
  refine ⟨Paired.pencil X J,?_,?_,?_⟩
  · rw [Paired.pencilDegree ls]
    unfold J
    rw [card_erase_of_mem at',ct.1]
  · rw [Ne,Paired.pencilZero ls yx]
    intro h
    obtain ⟨l,hl,yl⟩ := mem_biUnion.mp h
    exact ct.avoid (mem_of_mem_erase hl) yl
  intro p hp ne
  obtain ⟨px,pa⟩ := mem_sdiff.mp hp
  rw [Paired.pencilZero ls px]
  have pt : p ∈ U T := ct.2.2.symm ▸ mem_erase.mpr ⟨ne,px⟩
  obtain ⟨l,hl,pl⟩ := mem_biUnion.mp pt
  exact mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨fun e => pa (e ▸ pl),hl⟩,pl⟩

namespace Block
variable (d : Block X G R x S)
include d

theorem exterior_user (ha : A ∈ R) (yM : y ∈ M X R) (ct : Cov X y T) : A ∈ T := by
  obtain ⟨ls,five,thirty⟩ := (d.fam R).mp d.hr
  have ne : ∀ l ∈ R, l.Nonempty := fun l hl =>
    let t := d.priv _ d.hr _ hl
    let b : (Own R l).card ≤ l.card := card_le_card sdiff_subset
    card_pos.mp (by omega)
  exact (OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1.residual
    d.gc R five thirty ls ne).2.2.2 y yM T ct.1 ct.2.1 ct.2.2 ha

theorem exterior_sep (ha : A ∈ R) (yM : y ∈ M X R) :
    ∃ f : Curve, Separates 6 (X \ A) y f := by
  obtain ⟨w,g⟩ := interpolation_sep (d.small _ d.hr).1 (⟨y,yM⟩ : ↥(M X R))
  let J := R.erase A
  have ls : ∀ l ∈ J, IsLine X l := fun l hl => d.line (mem_of_mem_erase hl)
  refine ⟨w.val * Paired.pencil X J,?_,?_,?_⟩
  · apply (MvPolynomial.totalDegree_mul ..).trans
    have t : w.val.totalDegree ≤ 2 := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp w.property
    rw [Paired.pencilDegree ls]
    unfold J
    rw [card_erase_of_mem ha,((d.fam R).mp d.hr).2.1]
    omega
  · have e := g ⟨y,yM⟩
    change valAt y w.val = _ at e
    rw [if_pos rfl] at e
    rw [map_mul,e,one_mul,Ne,Paired.pencilZero ls (mem_sdiff.mp yM).1]
    exact fun t => (mem_sdiff.mp yM).2 (biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _) t)
  intro p hp ne
  obtain ⟨px,pa⟩ := mem_sdiff.mp hp
  rw [map_mul]
  by_cases h : p ∈ U R
  · obtain ⟨l,hl,pl⟩ := mem_biUnion.mp h
    exact mul_eq_zero_of_right _ ((Paired.pencilZero ls px).mpr
      (mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨fun e => pa (e ▸ pl),hl⟩,pl⟩))
  have q := g ⟨p,mem_sdiff.mpr ⟨px,h⟩⟩
  rw [if_neg (fun e => ne (congrArg Subtype.val e))] at q
  exact mul_eq_zero_of_left q _

theorem both_hit (ha : A ∈ R \ S) (hit : (A∩U (S∩R)).card = 2) (hk : k ∈ S∩R) :
    ¬ Disjoint k A := by
  intro dis
  have b : ((S∩R).erase k).card = 1 := by rw [card_erase_of_mem hk,d.two]
  obtain ⟨l,e⟩ := card_eq_one.mp b
  have hl := mem_of_mem_erase (show l ∈ (S∩R).erase k by rw [e];simp)
  have al : A ≠ l := fun q => (mem_sdiff.mp ha).2 (q.symm ▸ (mem_inter.mp hl).1)
  have sub : A ∩ U (S∩R) ⊆ A ∩ l := by
    intro p hp
    obtain ⟨pa,pd⟩ := mem_inter.mp hp
    obtain ⟨m,hm,pm⟩ := mem_biUnion.mp pd
    have mk : m ≠ k := fun q => disjoint_left.mp dis (q ▸ pm) pa
    have q := mem_erase.mpr ⟨mk,hm⟩
    rw [e,mem_singleton] at q
    exact mem_inter.mpr ⟨pa,q ▸ pm⟩
  have := (card_le_card sub).trans ((d.line (mem_sdiff.mp ha).1).meet
    (d.line (mem_inter.mp hl).2) al)
  omega

theorem exact_users (hv : V ∈ R \ S) (xv : x ∈ V) (ha : A ∈ R \ S)
    (hit : ¬ Disjoint A (U (S∩R))) (hb : B ∈ R \ S)
    (ab : A ≠ B) (xb : x ∉ B) (db : Disjoint B (U (S∩R)))
    (yx : y ∈ X) (ct : Cov X y T) :
    A ∈ T ↔ y ∈ B ∪ M X R := by
  obtain ⟨a7,a2⟩ := d.forced ha hit hb ab.symm xb
  have ar := (mem_sdiff.mp ha).1
  have br := (mem_sdiff.mp hb).1
  have vr := (mem_sdiff.mp hv).1
  have la := d.line ar
  have force : ∀ z ∈ B, ∀ Q, Cov X z Q → A ∈ Q :=
    fun _ h Q cq => d.force _ ha hit _ hb ab.symm xb _ (mem_sdiff.mpr ⟨h,disjoint_left.mp db h⟩) Q cq
  refine ⟨?_,fun hy => (mem_union.mp hy).elim (fun h => force _ h _ ct) (fun h => d.exterior_user ar h ct)⟩
  intro at'
  by_contra bad
  let J := insert V (S∩R)
  have jr : J ⊆ R := insert_subset vr inter_subset_right
  have jn : J.card = 3 := by
    unfold J
    rw [card_insert_of_notMem (fun h => (mem_sdiff.mp hv).2 (mem_inter.mp h).1),d.two]
  have bj : B ∉ J := fun e => (mem_insert.mp e).elim (fun q => xb (q.symm ▸ xv))
    (fun h => (mem_sdiff.mp hb).2 (mem_inter.mp h).1)
  have aj : A ∉ J := fun e => (mem_insert.mp e).elim (fun q =>
    hit (q.symm ▸ (d.cond.1 V vr xv).2.1)) (fun h => (mem_sdiff.mp ha).2 (mem_inter.mp h).1)
  have eq : insert B (insert A J) = R := by
    refine eq_of_subset_of_card_le (insert_subset br (insert_subset ar jr)) ?_
    rw [card_insert_of_notMem (by simp [ab.symm,bj]),card_insert_of_notMem aj,jn,
      ((d.fam R).mp d.hr).2.1]
  have pp (p : Pt) (px : p ∈ X) (pa : p ∉ A) (pj : p ∉ U J) : p ∈ B ∪ M X R := by
    by_cases h : p ∈ U R
    · rw [← eq,U,biUnion_insert,biUnion_insert] at h
      exact mem_union_left _ ((mem_union.mp h).resolve_right
        (fun q => (mem_union.mp q).elim pa pj))
    exact mem_union_right _ (mem_sdiff.mpr ⟨px,h⟩)
  have n : (X \ A).card = 29 := by rw [card_sdiff_of_subset la.sub,d.gc.1,a7]
  have small : ∀ l ∈ J, ((X \ A)∩l).card ≤ 6 := by
    intro l hl
    have s : (X \ A) ∩ l ⊆ l \ A := fun p hp =>
      mem_sdiff.mpr ⟨(mem_inter.mp hp).2,(mem_sdiff.mp (mem_inter.mp hp).1).2⟩
    refine (card_le_card s).trans ?_
    rcases mem_insert.mp hl with rfl|hk
    · exact (card_le_card sdiff_subset).trans (d.cond.1 _ vr xv).1.le
    · have b := d.cap _ (d.line (mem_inter.mp hk).2)
      have t := card_sdiff_add_card_inter l A
      obtain ⟨p,pl,pa⟩ := not_disjoint_iff.mp (d.both_hit ha a2 hk)
      have u : 0 < (l∩A).card := card_pos.mpr ⟨p,mem_inter.mpr ⟨pl,pa⟩⟩
      omega
  obtain ⟨f,s⟩ := quotient ct yx at'
  have ya := ct.avoid at'
  have yj : y ∈ U J := Classical.byContradiction fun h => bad (pp y yx ya h)
  refine full_three sdiff_subset n jn (fun _ hl => d.line (jr hl)) small ?_
    (mem_inter.mpr ⟨mem_sdiff.mpr ⟨yx,ya⟩,yj⟩) f s
  intro p hp
  obtain ⟨hp,pj⟩ := mem_sdiff.mp hp
  obtain ⟨px,pa⟩ := mem_sdiff.mp hp
  rcases mem_union.mp (pp p px pa pj) with pb | pm
  · have own : p ∈ Own R B := by
      rw [d.own_small hb xb]
      exact mem_sdiff.mpr ⟨pb,disjoint_left.mp db pb⟩
    obtain ⟨Q,cq⟩ := d.own_cov br own
    exact quotient cq px (force _ pb _ cq)
  exact d.exterior_sep ar pm

theorem eleven (hv : V ∈ R \ S) (xv : x ∈ V) (ha : A ∈ R \ S)
    (hit : ¬ Disjoint A (U (S∩R))) (hb : B ∈ R \ S)
    (ab : A ≠ B) (xb : x ∉ B) (db : Disjoint B (U (S∩R)))
    (P : Pt → F) (cov : ∀ z ∈ X, Cov X z (P z)) :
    (X.filter fun z => A ∈ P z).card = 11 := by
  have br := (mem_sdiff.mp hb).1
  have eq : (X.filter fun z => A ∈ P z) = B ∪ M X R := by
    ext p
    rw [mem_filter]
    constructor
    · exact fun h => (d.exact_users hv xv ha hit hb ab xb db h.1 (cov p h.1)).mp h.2
    · intro h
      have px : p ∈ X := (mem_union.mp h).elim (fun t => (d.line br).sub t) (fun t => (mem_sdiff.mp t).1)
      exact ⟨px,(d.exact_users hv xv ha hit hb ab xb db px (cov p px)).mpr h⟩
  have di : Disjoint B (M X R) := disjoint_left.mpr fun _ p q => (mem_sdiff.mp q).2 (memU br p)
  have b := d.small_size hb xb
  rw [sdiff_eq_self_of_disjoint db] at b
  rw [eq,card_union_of_disjoint di,b,(d.small _ d.hr).1.1]


end Block

end
end W24KRows
end

section
namespace W24KRows
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z : Pt}
variable {T' K J E : F} {p : Pt}
def fan (X : N) (K R : F) (x : Pt) := X.powerset.filter fun m =>
  L X m ∧ x ∈ m ∧ m ∉ R ∧ ∀ k∈K,(k∩m).card=1
def rays (X : N) (K R : F) (x : Pt) (A : N) :=
  (fan X K R x).filter fun m => ∃ y ∈ grid K x A, ∃ T, Cov X y T ∧ m ∈ T

theorem mem_fan : m ∈ fan X K R x ↔
    L X m ∧ x ∈ m ∧ m ∉ R ∧ ∀ k∈K,(k∩m).card=1 :=
  mem_filter.trans (and_iff_right_of_imp fun h => mem_powerset.mpr h.1.sub)

theorem ray_not (h : m ∈ fan X K R x) (la : L X A) (ar : A ∈ R)
    (xa : x ∈ A) : Disjoint m (grid K x A) := by
  obtain ⟨lm,xm,mr,_⟩ := mem_fan.mp h
  refine disjoint_left.mpr fun p pm pg => ?_
  obtain ⟨pa,_,px⟩ := mem_grid.mp pg
  exact px (card_le_one.mp (lm.meet la (fun e => mr (e.symm ▸ ar))) _
    (mem_inter.mpr ⟨pm,pa⟩) _ (mem_inter.mpr ⟨xm,xa⟩))

theorem fan_ray {D : N} (sub : E ⊆ fan X K R x)
    (nx : x ∉ D) (hit : ∀ m∈E, ¬ Disjoint m D) : E.card ≤ D.card := by
  choose! f hf ft using fun m hm => not_disjoint_iff.mp (hit m hm)
  refine card_le_card_of_injOn f (fun m hm => ft m hm) ?_
  intro m hm l hl e
  by_contra ne
  obtain ⟨lm,xm,_⟩ := mem_fan.mp (sub hm)
  obtain ⟨ll,xl,_⟩ := mem_fan.mp (sub hl)
  have t := card_le_one.mp (lm.meet ll ne) _ (mem_inter.mpr ⟨xm,xl⟩) _
    (mem_inter.mpr ⟨hf m hm,e.symm ▸ hf l hl⟩)
  exact nx (t.symm ▸ ft m hm)

namespace Block
variable (d : Block X G R x S)
include d

theorem fan_size : (fan X (S∩R) R x).card ≤ 7 := by
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (S∩R).card by rw [d.two];decide)
  refine (fan_ray Subset.rfl (d.cover.avoid (mem_inter.mp hk).1) ?_).trans
    (d.cap _ (d.line (mem_inter.mp hk).2))
  intro m hm
  have t := (mem_fan.mp hm).2.2.2 k hk
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (k∩m).card by omega)
  exact not_disjoint_iff.mpr ⟨_,(mem_inter.mp hp).2,(mem_inter.mp hp).1⟩

theorem ray_choice (a : A ∈ R \ S) (hy : y ∈ grid (S∩R) x A) :
    ∃ m ∈ rays X (S∩R) R x A, ∃ T, Cov X y T ∧ m ∈ T := by
  obtain ⟨ya,yn,yx⟩ := mem_grid.mp hy
  have ho : y ∈ Own R A := by
    refine mem_sdiff.mpr ⟨ya,?_⟩
    intro w
    obtain ⟨l,hl,pl⟩ := mem_biUnion.mp w
    obtain ⟨la,lr⟩ := mem_erase.mp hl
    by_cases ls : l ∈ S
    · exact yn (memU (mem_inter.mpr ⟨ls,lr⟩) pl)
    exact d.grid_private a (mem_sdiff.mpr ⟨lr,ls⟩) la.symm hy pl
  obtain ⟨T,c⟩ := d.own_cov (mem_sdiff.mp a).1 ho
  have xt : x ∈ U T := c.2.2.symm ▸ mem_erase.mpr ⟨yx.symm,(mem_sdiff.mp d.xZ).1⟩
  obtain ⟨m,hm,xm⟩ := mem_biUnion.mp xt
  have yr := memU (mem_sdiff.mp a).1 ya
  have mr : m ∉ R := fun h => (d.cond.1 _ h xm).2.2 _ yr _ c hm
  have f := mem_fan.mpr (show L X m ∧ x ∈ m ∧ m ∉ R ∧ ∀ k∈S∩R,(k∩m).card=1 from
    ⟨c.2.1 _ hm,xm,mr,(d.cond.2.2 _ yr yn yx.symm _ c).2.1 _ hm⟩)
  exact ⟨m,mem_filter.mpr ⟨f,y,hy,T,c,hm⟩,T,c,hm⟩

theorem ray_repeat (v : V ∈ R \ S) (xv : x ∈ V) (a : A ∈ R \ S)
    (av : A ≠ V) (few : (rays X (S∩R) R x A).card < 5) :
    ∃ m ∈ rays X (S∩R) R x A, ¬ Disjoint m (grid (S∩R) x A) := by
  choose! f hf ht using fun y hy => d.ray_choice (y := y) a hy
  by_contra! bad
  have inj : Set.InjOn f ↑(grid (S∩R) x A) := by
    intro y hy z hz e
    by_contra ne
    obtain ⟨T,ct,mt⟩ := ht y hy
    obtain ⟨T',ct',mt'⟩ := ht z hz
    have mr := (mem_fan.mp (mem_filter.mp (hf y hy)).1).2.2.1
    exact (d.shared_AA v xv a av hy hz ne ct ct'
      (mem_inter.mpr ⟨mt,e.symm ▸ mt'⟩) mr).1 (bad _ (hf _ hy))
  have n := card_le_card_of_injOn f (fun y hy => hf y hy) inj
  rw [d.grid_size a] at n
  omega

theorem five_rays (v : V ∈ R \ S) (xv : x ∈ V) (a : A ∈ R \ S) (xa : x ∈ A)
    (av : A ≠ V) : 5 ≤ (rays X (S∩R) R x A).card := by
  by_contra! few
  obtain ⟨m,h,t⟩ := d.ray_repeat v xv a av few
  exact t (ray_not (mem_filter.mp h).1 (d.line (mem_sdiff.mp a).1) (mem_sdiff.mp a).1 xa)

theorem two_rays (v : V ∈ R \ S) (xv : x ∈ V) (b : B ∈ R \ S)
    (bv : B ≠ V) : 2 ≤ (rays X (S∩R) R x B).card := by
  by_contra! few
  obtain ⟨m,h,t⟩ := d.ray_repeat v xv b bv (by omega)
  obtain ⟨p,pm,pg⟩ := not_disjoint_iff.mp t
  obtain ⟨l,hl,T,ct,lt⟩ := d.ray_choice b pg
  obtain rfl := card_le_one.mp (show (rays X (S∩R) R x B).card ≤ 1 by omega) m h l hl
  exact ct.avoid lt pm

theorem disj_rays (v : V ∈ R \ S) (xv : x ∈ V) (a : A ∈ R \ S) (xa : x ∈ A)
    (b : B ∈ R \ S) (av : A ≠ V) (ab : A ≠ B) (bv : B ≠ V) :
    Disjoint (rays X (S∩R) R x A) (rays X (S∩R) R x B) := by
  refine disjoint_left.mpr fun m hm h => ?_
  obtain ⟨f,y,hy,T,cy,mt⟩ := mem_filter.mp hm
  obtain ⟨_,z,hz,T',cz,mt'⟩ := mem_filter.mp h
  exact d.shared_AB_one v xv a b ab av bv hy hz cy cz (mem_inter.mpr ⟨mt,mt'⟩)
    (ray_not f (d.line (mem_sdiff.mp a).1) (mem_sdiff.mp a).1 xa)

theorem no_twins (v : V ∈ R \ S) (xv : x ∈ V) (a : A ∈ R \ S) (xa : x ∈ A)
    (b : B ∈ R \ S) (xb : x ∉ B) (av : A ≠ V) : False := by
  have ba : B ≠ A := fun e => xb (e.symm ▸ xa)
  have bv : B ≠ V := fun e => xb (e.symm ▸ xv)
  let P := rays X (S∩R) R x A
  let Q := rays X (S∩R) R x V
  let H := rays X (S∩R) R x B
  let D := fan X (S∩R) R x
  have pd : P ⊆ D := filter_subset _ _
  have qd : Q ⊆ D := filter_subset _ _
  have hd : H ⊆ D := filter_subset _ _
  have ph : Disjoint P H := d.disj_rays v xv a xa b av ba.symm bv
  have qh : Disjoint Q H := d.disj_rays a xa v xv b av.symm bv.symm ba
  have all : ((P ∪ Q) ∪ H).card ≤ 7 := (card_le_card (union_subset (union_subset pd qd) hd)).trans d.fan_size
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨ph,qh⟩)] at all
  have np : 5 ≤ P.card := d.five_rays v xv a xa av
  have nq : 5 ≤ Q.card := d.five_rays a xa v xv av.symm
  have nh : 2 ≤ H.card := d.two_rays v xv b bv
  have pi : P ⊆ P ∪ Q := subset_union_left
  have qi : Q ⊆ P ∪ Q := subset_union_right
  have eq : Q = P ∪ Q := eq_of_subset_of_card_le qi (by omega)
  have hl : ∀ m∈P, ¬ Disjoint m (grid (S∩R) x B) := by
    intro m hm
    have hq : m ∈ Q := eq.symm ▸ pi hm
    obtain ⟨_,y,hy,T,cy,mt⟩ := mem_filter.mp hm
    obtain ⟨_,z,hz,T',cz,mt'⟩ := mem_filter.mp hq
    exact (d.shared_V v xv a av hy hz cy cz (mem_inter.mpr ⟨mt,mt'⟩)).2 _ b ba bv xb
  have pt := card_le_card pi
  have few : H.card < 5 := by omega
  obtain ⟨u,uh,hit⟩ := d.ray_repeat v xv b bv few
  have sub : insert u P ⊆ D := insert_subset (hd uh) pd
  have ub : u ∉ P := fun h => disjoint_left.mp ph h uh
  have bd := fan_ray sub (show x ∉ grid (S∩R) x B from notMem_erase _ _) (by
    intro m hm
    rcases mem_insert.mp hm with rfl|h
    · exact hit
    exact hl m h)
  rw [card_insert_of_notMem ub,d.grid_size b] at bd
  omega

theorem simple (v : V ∈ R \ S) (xv : x ∈ V) (a : A ∈ R \ S) (av : A ≠ V) :
    x ∉ A := by
  intro xa
  obtain ⟨_,_,_,b,_,_,_,xb,_⟩ := d.choose_rows v xv
  exact d.no_twins v xv a xa b xb av

end Block

end
end W24KRows
end

section
/-!
# The single-pair branch

An extra six through the distinguished node is impossible. The remaining
rows are either two disjoint fives or a seven meeting both fixed sevens
and a disjoint five. In the latter case the new seven has precisely eleven
users and each crossing gives four further simultaneous incidences.
-/
namespace W24KRows
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z : Pt}

structure Normal (X : N) (G : Finset F) (R : F) (x : Pt) (S : F) (V A B : N)
    : Prop extends Block X G R x S where
  v : V ∈ R \ S
  a : A ∈ R \ S
  b : B ∈ R \ S
  xv : x ∈ V
  xa : x ∉ A
  xb : x ∉ B
  av : A ≠ V
  bv : B ≠ V
  ab : A ≠ B
  b5 : B.card = 5
  db : Disjoint B (U (S∩R))
  v6 : V.card = 6
  dv : Disjoint V (U (S∩R))
  da : Disjoint A V
  dB : Disjoint B V
  dab : Disjoint A B
  eq : R = insert B (insert A (insert V (S∩R)))

theorem Block.normal (d : Block X G R x S) : ∃ V A B, Normal X G R x S V A B := by
  obtain ⟨V,v,A,a,B,b,xv,va,vb,ab,xb,db,_⟩ := d.rows
  obtain ⟨v6,dv,_⟩ := d.cond.1 _ (mem_sdiff.mp v).1 xv
  have xa := d.simple v xv a va.symm
  have bs := d.small_size b xb
  rw [sdiff_eq_self_of_disjoint db] at bs
  have da := d.six_private v xv a xa
  have dB := d.six_private v xv b xb
  have dab : Disjoint A B := by
    refine disjoint_right.mpr fun p pb =>
      d.grid_private b a ab.symm (mem_grid.mpr ⟨pb,disjoint_left.mp db pb,fun e => xb (e ▸ pb)⟩)

  refine ⟨V,A,B,d,v,a,b,xv,xa,xb,va.symm,vb.symm,ab,bs,db,v6,dv,da,dB,dab,?_⟩
  have ns : ∀ l ∈ R \ S, l ∉ S ∩ R := fun _ h t => (mem_sdiff.mp h).2 (mem_inter.mp t).1
  refine (eq_of_subset_of_card_le (insert_subset (mem_sdiff.mp b).1
    (insert_subset (mem_sdiff.mp a).1 (insert_subset (mem_sdiff.mp v).1 inter_subset_right))) ?_).symm
  rw [card_insert_of_notMem (by simp [ab.symm,vb.symm,ns _ b]),
    card_insert_of_notMem (by simp [va.symm,ns _ a]),card_insert_of_notMem (ns _ v),
    d.two,((d.fam R).mp d.hr).2.1]

structure SevenCase (X : N) (G : Finset F) (R : F) (x : Pt) (S : F) (V A B : N)
    : Prop extends Normal X G R x S V A B where
  size : A.card = 7
  hit : (A ∩ U (S∩R)).card = 2
  users : ∀ y ∈ X, ∀ T, Cov X y T → (A ∈ T ↔ y ∈ B ∪ M X R)
  four : ∀ p ∈ A ∩ U (S∩R), 4 ≤
    ((pencil X (S∩R) A p).filter fun l => ¬ Disjoint l V ∧ ¬ Disjoint l B).card

theorem Normal.seven (d : Normal X G R x S V A B) (h : ¬ Disjoint A (U (S∩R))) :
    SevenCase X G R x S V A B := by
  obtain ⟨a7,a2⟩ := d.forced d.a h d.b d.ab.symm d.xb
  refine ⟨d,a7,a2,fun y hy _ ct => d.exact_users d.v d.xv d.a h d.b d.ab d.xb d.db hy ct,?_⟩
  intro p hp
  have s := d.cross_four d.v d.xv d.a d.xa d.b d.xb d.ab (mem_inter.mp hp).1 (mem_inter.mp hp).2
  rw [grid,sdiff_eq_self_of_disjoint d.db,erase_eq_of_notMem d.xb] at s
  exact s

def CleanGoal : Prop := ∀ {X G R x S V A B}, Normal X G R x S V A B →
    Disjoint A (U (S∩R)) → A.card = 5 → False
def SevenGoal : Prop := ∀ {X G R x S V A B}, SevenCase X G R x S V A B → False

theorem conditional (clean : CleanGoal) (seven : SevenGoal) :
    OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro X gc L cap flat low c M G g fam sep priv small Z zs lim pair total per used x xZ S cover
    R hr two full uniq others cond bound cert force
  have d : Block X G R x S :=
    ⟨gc,cap,flat,low,g,fam,sep,priv,small,zs,lim,pair,total,per,used,xZ,cover,hr,
      two,full,uniq,others,cond,bound,cert,force⟩
  obtain ⟨V,A,B,h⟩ := d.normal
  by_cases e : Disjoint A (U (S∩R))
  · have n := d.small_size h.a h.xa
    rw [sdiff_eq_self_of_disjoint e] at n
    exact clean h e n
  exact seven (h.seven e)
end
end W24KRows

end

section
namespace W24KRows
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z : Pt}
open OMA.S_g_gasca_maeztu_7.Paired
variable {p q : Pt}

def aligned (X A : N) (p q : Pt) (m : N) :=
  trace X p q (value X q A) (-(value X p A)) m = 0

def atE (e : Equation) (p : Pt) := e.1 * p.1 + e.2.1 * p.2 + e.2.2

theorem value_eq (X l : N) (p : Pt) : value X p l = atE (eqn X l) p := by
  simp [value,lin,form,valAt,atE]

theorem aligned_separate (la : L X A) (lv : L X V) (lm : L X m)
    (pv : p ∈ V) (qv : q ∈ V) (ne : p ≠ q) (dis : Disjoint A V)
    (am : A ≠ m) (vm : V ≠ m) (al : aligned X A p q m) :
    Disjoint m V ∧ Disjoint m A := by
  have na : value X p A ≠ 0 := fun h =>
    disjoint_left.mp dis ((linValue la (lv.sub pv)).mp h) pv
  have nm : value X p m ≠ 0 := trace_nonzero lv pv qv ne lm vm _ _ (neg_ne_zero.mpr na) al
  let a := value X p A
  let b := value X p m
  let u := eqn X A
  let v := eqn X m
  let w : Equation := (a*v.1-b*u.1,a*v.2.1-b*u.2.1,a*v.2.2-b*u.2.2)
  have ev (r : Pt) : atE w r = a * value X r m - b * value X r A := by
    rw [value_eq,value_eq]
    simp only [atE,w,u,v]
    ring
  have pw : atE w p = 0 := by rw [ev]; unfold a b; ring
  have qw : atE w q = 0 := by
    rw [ev]
    unfold a b
    unfold aligned trace at al
    linarith
  obtain ⟨c,hc,e⟩ := lv
  have pc := (mem_filter.mp (e ▸ pv : p ∈ X.filter fun r => atE c r = 0)).2
  have qc := (mem_filter.mp (e ▸ qv : q ∈ X.filter fun r => atE c r = 0)).2
  have on (r : Pt) (rv : r ∈ V) : atE w r = 0 :=
    OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1.transfer
      (u:=c) (v:=w) (z:=r) hc ne pc qc pw qw
      (mem_filter.mp (e ▸ rv : r ∈ X.filter fun t => atE c t = 0)).2
  have mv : Disjoint m V := by
    refine disjoint_left.mpr fun r rm rv => ?_
    have f := on _ rv
    have z : value X r m = 0 := (linValue lm (lm.sub rm)).mpr rm
    rw [ev,z,mul_zero,zero_sub,neg_eq_zero] at f
    exact disjoint_left.mp dis ((linValue la (lm.sub rm)).mp ((mul_eq_zero.mp f).resolve_left nm)) rv
  refine ⟨mv,disjoint_left.mpr fun r rm ra => ?_⟩
  have rx := lm.sub rm
  have rw' : atE w r = 0 := by
    rw [ev,show value X r m = 0 from (linValue lm rx).mpr rm,
      show value X r A = 0 from (linValue la rx).mpr ra,mul_zero,mul_zero,sub_zero]
  by_cases h : w.1 ≠ 0 ∨ w.2.1 ≠ 0
  · apply disjoint_left.mp mv rm
    rw [e]
    exact mem_filter.mpr ⟨rx,OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1.transfer
      (u:=w) (v:=c) (z:=r) h ne pw qw pc qc rw'⟩
  push Not at h
  have z : ∀ t, atE w t = 0 := by
    intro t
    unfold atE at pw ⊢
    simpa [h.1,h.2] using pw
  apply am
  ext t
  by_cases tx : t ∈ X
  · have f := z t
    rw [ev,sub_eq_zero] at f
    change a ≠ 0 at na
    change b ≠ 0 at nm
    rw [← linValue la tx,← linValue lm tx]
    change value X t A = 0 ↔ value X t m = 0
    constructor
    · intro h
      rw [h,mul_zero] at f
      exact (mul_eq_zero.mp f).resolve_left na
    · intro h
      rw [h,mul_zero] at f
      exact (mul_eq_zero.mp f.symm).resolve_left nm
  · exact iff_of_false (fun h => tx (la.sub h)) (fun h => tx (lm.sub h))

def pencilAt (X A V : N) (K : F) (p q : Pt) :=
  X.powerset.filter fun m => L X m ∧ Disjoint m A ∧ Disjoint m V ∧
    aligned X A p q m ∧ ∀ k ∈ K,(k∩m).card = 1

namespace SevenCase
variable (d : SevenCase X G R x S V A B)
include d

theorem pick {p q : Pt} (pv : p ∈ V) (qv : q ∈ V) (ne : p ≠ q)
    (hy : y ∈ grid (S∩R) x A) :
    ∃ m ∈ pencilAt X A V (S∩R) p q, m ∉ R ∧ ∃ T, Cov X y T ∧ m ∈ T := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (grid (S∩R) x B).card by rw [d.grid_size d.b]; decide)
  have ar := (mem_sdiff.mp d.a).1
  have br := (mem_sdiff.mp d.b).1
  have vr := (mem_sdiff.mp d.v).1
  obtain ⟨T,c⟩ := d.own_cov ar ((d.private_eq d.v d.xv d.a d.av).symm ▸ hy)
  obtain ⟨P,h⟩ := d.own_cov br ((d.private_eq d.v d.xv d.b d.bv).symm ▸ hz)
  obtain ⟨ya,yd,yx⟩ := mem_grid.mp hy
  obtain ⟨zb,zd,_⟩ := mem_grid.mp hz
  have use := (d.users z ((d.line br).sub zb) P h).mpr (mem_union_left _ zb)
  have e : y ∉ V ∪ V ∪ U (S∩R) := by simp [disjoint_left.mp d.da ya,yd]
  have f : z ∉ V ∪ V ∪ U (S∩R) := by simp [disjoint_left.mp d.dB zb,zd]
  have comp := d.match_clean d.v d.xv d.v d.dv (memU ar ya) (memU br zb) e f c h
  have t := comp p pv q qv ne (value X q A) (-(value X p A))
  have n : 0 < (P.filter (fun m => trace X p q (value X q A) (-(value X p A)) m = 0)).card :=
    card_pos.mpr ⟨A,mem_filter.mpr ⟨use,by dsimp [trace]; ring⟩⟩
  have np : 0 < (T.filter (fun m => trace X p q (value X q A) (-(value X p A)) m = 0)).card := t.symm ▸ n
  obtain ⟨m,hm⟩ := card_pos.mp np
  obtain ⟨mt,al⟩ := mem_filter.mp hm
  have lm := c.2.1 _ mt
  have am : A ≠ m := fun e => c.avoid (e.symm ▸ mt) ya
  have vm : V ≠ m := fun e =>
    (d.cond.1 _ vr d.xv).2.2 _ (memU ar ya) _ c (e.symm ▸ mt)
  obtain ⟨mv,ma⟩ := aligned_separate (d.line ar) (d.line vr) lm pv qv ne d.da am vm al
  have t' := d.cond.2.2 _ (memU ar ya) yd yx.symm T c
  have mr : m ∉ R := by
    intro r
    have seven := (t'.2.2 m (mem_inter.mpr ⟨mt,r⟩)).1
    rw [d.eq,mem_insert,mem_insert,mem_insert] at r
    rcases r with e | e | e | e
    · rw [e,d.b5] at seven; contradiction
    · exact am e.symm
    · exact vm e.symm
    · exact disjoint_left.mp t'.1 mt e
  exact ⟨m,mem_filter.mpr ⟨mem_powerset.mpr lm.sub,lm,ma,mv,al,t'.2.1 _ mt⟩,mr,T,c,mt⟩

theorem five_lines {p q : Pt} (pv : p ∈ V) (qv : q ∈ V) (ne : p ≠ q) :
    5 ≤ (pencilAt X A V (S∩R) p q).card := by
  choose! m hm no ht using fun y h => d.pick pv qv ne (y := y) h
  have inj : Set.InjOn m ↑(grid (S∩R) x A) := by
    intro y hy z hz eq
    by_contra yz
    obtain ⟨T,c,i⟩ := ht y hy
    obtain ⟨T',c',j⟩ := ht z hz
    have u := d.shared_AA d.v d.xv d.a d.av hy hz yz c c' (mem_inter.mpr ⟨i,eq.symm ▸ j⟩) (no y hy)
    exact u.1 ((mem_filter.mp (hm y hy)).2.2.1.mono_right (fun _ hp => (mem_grid.mp hp).1))
  rw [← d.grid_size d.a]
  exact card_le_card_of_injOn m (fun y hy => hm y hy) inj

end SevenCase

end
end W24KRows
end

section
namespace W24KRows
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z : Pt}
variable {p q : Pt}

namespace SevenCase
variable (d : SevenCase X G R x S V A B)
include d

theorem cross_six (hy : y ∈ grid (S∩R) x A) (ct : Cov X y T)
    (lt : l ∈ T) (pa : p ∈ A) (pl : p ∈ l) : ¬ Disjoint l V := by
  intro miss
  obtain ⟨s,sv,t,tv,ne⟩ := one_lt_card.mp (show 1 < V.card by rw [d.v6]; decide)
  obtain ⟨m,hm,_,T',ct',mt⟩ := d.pick sv tv ne hy
  have yx := (d.line (mem_sdiff.mp d.a).1).sub (mem_grid.mp hy).1
  have same := supports_eq d.gc yx ct ct'
  rw [← same] at mt
  obtain ⟨_,ma,mv,_⟩ := (mem_filter.mp hm).2
  have lm : l ≠ m := fun e => disjoint_left.mp ma (e ▸ pl) pa
  let H := (T.erase m).erase l
  have hc : H.card = 5 := by
    unfold H
    rw [card_erase_of_mem (mem_erase.mpr ⟨lm,lt⟩),card_erase_of_mem mt,ct.1]
  have vr := (mem_sdiff.mp d.v).1
  have lv := d.line vr
  have sub : V ⊆ H.biUnion (fun k => V ∩ k) := by
    intro u uv
    have uy : u ≠ y := fun e => disjoint_left.mp d.da (mem_grid.mp hy).1 (e ▸ uv)
    have ut : u ∈ U T := ct.2.2.symm ▸ mem_erase.mpr ⟨uy,lv.sub uv⟩
    obtain ⟨k,kt,uk⟩ := mem_biUnion.mp ut
    have kl : k ≠ l := fun e => disjoint_left.mp miss (e ▸ uk) uv
    have km : k ≠ m := fun e => disjoint_left.mp mv (e ▸ uk) uv
    exact mem_biUnion.mpr ⟨k,mem_erase.mpr ⟨kl,mem_erase.mpr ⟨km,kt⟩⟩,mem_inter.mpr ⟨uv,uk⟩⟩

  have nv := (d.cond.1 V vr d.xv).2.2 y (memU (mem_sdiff.mp d.a).1 (mem_grid.mp hy).1) T ct
  have cap : V.card ≤ H.card := by
    refine ((card_le_card sub).trans card_biUnion_le).trans ?_
    rw [card_eq_sum_ones H]
    refine sum_le_sum fun k hk => ?_
    have kt : k ∈ T := mem_of_mem_erase (mem_of_mem_erase hk)
    exact lv.meet (ct.2.1 _ kt) (fun e => nv (e.symm ▸ kt))
  rw [hc,d.v6] at cap
  contradiction

theorem cross_five (pa : p ∈ A) (pd : p ∈ U (S∩R)) :
    5 ≤ ((pencil X (S∩R) A p).filter fun l => ¬Disjoint l V).card := by
  have low : 5 ≤ (Block.active X (S∩R) x A p A).card := d.active_five d.a pa pd d.a
    (fun _ hy _ cy h => cy.avoid h (mem_grid.mp hy).1)
    (fun _ hy _ hz n _ _ cy cz _ hm mr => (d.shared_AA d.v d.xv d.a d.av hy hz n cy cz hm mr).1)
  refine low.trans (card_le_card ?_)
  intro l hl
  obtain ⟨h,y,hy,T,c,lt⟩ := mem_filter.mp hl
  exact mem_filter.mpr ⟨h,d.cross_six hy c lt pa (mem_pencil.mp h).2.1⟩

end SevenCase
end
end W24KRows
end

section
namespace W24KRows
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z : Pt}
variable {p q : Pt}


def Matches (T : F) (D : N) : Prop :=
  D ⊆ U T ∧ T.card = D.card ∧ ∀ m ∈ T, (D∩m).card = 1

theorem match_of_cover {D : N} (sub : D ⊆ U T) (ct : T.card = D.card)
    (one : ∀ m ∈ T, (D∩m).card ≤ 1) : Matches T D := by
  refine ⟨sub,ct,fun m hm => (one m hm).antisymm ?_⟩
  by_contra! e
  have a : D ⊆ (T.erase m).biUnion fun k => D ∩ k := by
    intro p hp
    obtain ⟨k,hk,pk⟩ := mem_biUnion.mp (sub hp)
    have ne : k ≠ m := fun eq => e.not_ge (card_pos.mpr ⟨p,mem_inter.mpr ⟨hp,eq ▸ pk⟩⟩)
    exact mem_biUnion.mpr ⟨k,mem_erase.mpr ⟨ne,hk⟩,mem_inter.mpr ⟨hp,pk⟩⟩
  have n : D.card ≤ (T.erase m).card := by
    refine ((card_le_card a).trans card_biUnion_le).trans ?_
    rw [card_eq_sum_ones]
    exact sum_le_sum fun k hk => one k (mem_of_mem_erase hk)
  rw [← ct] at n
  exact (card_erase_lt_of_mem hm).not_ge n

namespace SevenCase
variable (d : SevenCase X G R x S V A B)
include d
theorem toMatch (hb : y ∈ B) (ct : Cov X y T) {D : N} (sub : D ⊆ X)
    (sz : D.card = 6) (da : Disjoint D A) (db : Disjoint D B)
    (one : ∀ m ∈ T, (D∩m).card ≤ 1) : Matches (T.erase A) D := by
  have yx := (d.line (mem_sdiff.mp d.b).1).sub hb
  have at' := (d.users _ yx _ ct).mpr (mem_union_left _ hb)
  refine match_of_cover ?_ (by rw [card_erase_of_mem at',ct.1,sz]) fun m hm => one m (mem_of_mem_erase hm)
  intro p hp
  have t : p ∈ U T := ct.2.2.symm ▸ mem_erase.mpr ⟨fun e => disjoint_left.mp db hp (e.symm ▸ hb),sub hp⟩
  obtain ⟨l,lt,pl⟩ := mem_biUnion.mp t
  exact memU (mem_erase.mpr ⟨fun e => disjoint_left.mp da hp (e ▸ pl),lt⟩) pl

theorem triple (hb : y ∈ B) (ct : Cov X y T) :
    Matches (T.erase A) V ∧ ∀ k ∈ S∩R, Matches (T.erase A) (k \ A) := by
  have vr := (mem_sdiff.mp d.v).1
  have ym := memU (mem_sdiff.mp d.b).1 hb
  have all' := d.cond.2.2 _ ym (disjoint_left.mp d.db hb) (fun e => d.xb (e.symm ▸ hb)) _ ct
  have yx := (d.line (mem_sdiff.mp d.b).1).sub hb
  have at' := (d.users _ yx _ ct).mpr (mem_union_left _ hb)
  refine ⟨d.toMatch hb ct (d.line vr).sub d.v6 d.da.symm d.dB.symm (fun m hm =>
    (d.line vr).meet (ct.2.1 _ hm) (fun e => (d.cond.1 V vr d.xv).2.2 y ym T ct (e.symm ▸ hm))),?_⟩
  intro k hk
  have kl := d.line (mem_inter.mp hk).2
  have sz : (k \ A).card = 6 := by
    obtain ⟨l,hl,lk⟩ := exists_mem_ne (show 1 < (S∩R).card by rw [d.two];decide) k
    have eq : S∩R = {k,l} := (eq_of_subset_of_card_le (insert_subset hk (singleton_subset_iff.mpr hl))
      (by rw [d.two,card_pair lk.symm])).symm
    have n : 14 ≤ k.card + l.card := by
      rw [← d.full,eq,U,biUnion_insert,singleton_biUnion]
      exact card_union_le _ _
    have c := d.cap _ kl
    have b := d.cap _ (d.line (mem_inter.mp hl).2)
    have t := card_sdiff_add_card_inter k A
    rw [all'.2.1 _ at' _ hk] at t
    omega
  refine d.toMatch hb ct (sdiff_subset.trans kl.sub) sz sdiff_disjoint
    (d.db.symm.mono_left fun _ hp => memU hk (mem_sdiff.mp hp).1) ?_
  exact fun m hm => (card_le_card (inter_subset_inter_right sdiff_subset)).trans (all'.2.1 _ hm _ hk).le

end SevenCase
end
end W24KRows
end

section
namespace W24KRows
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z : Pt}
variable {p q : Pt}


/-- Cancelling a low-degree curve leaves an injective sampling problem. -/
theorem missing_rank {D E : N} {n r : ℕ} (gc : IsGC n D)
    {f : Curve} (ne : f ≠ 0) (deg : f.totalDegree + r ≤ n)
    (van : ∀ p ∈ D \ E, valAt p f = 0) :
    Function.Injective (samples (D ∩ E) r) ∧ (r+2)*(r+1)/2 ≤ (D ∩ E).card := by
  have h : Function.Injective (samples (D ∩ E) r) := by
    intro a b eq
    have v : ∀ p ∈ D, valAt p (f*(a-b).val) = 0 := by
      intro p hp
      rw [map_mul]
      by_cases e : p ∈ E
      · have z := congrFun (show samples (D ∩ E) r (a-b) = 0 by rw [map_sub,eq,sub_self])
          ⟨p,mem_inter.mpr ⟨hp,e⟩⟩
        exact mul_eq_zero.mpr (.inr z)
      rw [van p (mem_sdiff.mpr ⟨hp,e⟩),zero_mul]
    have s := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp (a-b).property
    have t := vanishing_zero gc _ ((MvPolynomial.totalDegree_mul _ _).trans
      ((Nat.add_le_add_left s _).trans deg)) v
    exact sub_eq_zero.mp (Subtype.ext ((mul_eq_zero.mp t).resolve_left ne))
  have h' := LinearMap.finrank_le_finrank_of_injective h
  rw [dim_space,Module.finrank_pi,Fintype.card_coe] at h'
  exact ⟨h,h'⟩

theorem Block.common_rank (d : Block X G R x S)
    (hv : V ∈ R \ S) (xv : x ∈ V) (ha : A ∈ R \ S) (av : A ≠ V)
    (hy : y ∈ grid (S∩R) x A) (hz : z ∈ grid (S∩R) x A) (yz : y ≠ z)
    {T' I : F} (cy : Cov X y T) (cz : Cov X z T') (it : I ⊆ T ∩ T')
    (ir : Disjoint I R) (hi : 0 < I.card) :
    I.card ≤ 3 ∧ Function.Injective (samples (M X R ∩ U I) (I.card-1)) ∧
      (I.card+1)*I.card/2 ≤ (M X R ∩ U I).card := by
  obtain ⟨f,deg,nz,_,vm⟩ := d.grid_det hv xv ha av hy hz yz cy cz it ir
  have h := missing_rank (r := I.card-1) (d.small _ d.hr).1
    (show f ≠ 0 from fun e => nz (by rw [e,map_zero])) (by omega) vm
  rw [show I.card-1+2=I.card+1 by omega,show I.card-1+1=I.card by omega] at h
  exact ⟨by omega,h⟩

end
end W24KRows
end

section
namespace W24KRows
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z : Pt}
variable {p q : Pt}


namespace Block
variable (d : Block X G R x S)
include d

theorem pair_rank {K I T' : F} {n r : ℕ}
    (h : S∩R ⊆ K) (hK : K ⊆ R) (hn : K.card+n = 7)
    (sz : (U K).card+(n+2)*(n+1)/2+1=36)
    (hy : y ∈ U R) (hz : z ∈ U R) (yd : y ∉ U K) (zd : z ∉ U K)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (cy : Cov X y T) (cz : Cov X z T') (it : I ⊆ T ∩ T') (ik : Disjoint I K)
    (lo : n + r ≤ I.card + 2) :
    I.card ≤ n ∧ Function.Injective (samples (M X R ∩ U I) r) ∧
      (r+2)*(r+1)/2 ≤ (M X R ∩ U I).card := by
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (S∩R).card by rw [d.two]; decide)
  have sub : U (S∩R) ⊆ U K := biUnion_subset_biUnion_of_subset_left _ h
  have sub' : U K ⊆ U R := biUnion_subset_biUnion_of_subset_left _ hK
  have subX : U R ⊆ X := by
    intro p hp
    obtain ⟨l,hl,pl⟩ := mem_biUnion.mp hp
    exact (d.line hl).sub pl
  have no {u : Pt} {P : F} (hu : u ∈ U R) (ud : u ∉ U K) (xu : x ≠ u)
      (c : Cov X u P) : k ∉ P := fun h' =>
    disjoint_left.mp (d.cond.2.2 u hu (fun e => ud (sub e)) xu P c).1 h' hk
  obtain ⟨f,deg,nz,_,van⟩ := Paired.common d.gc n hn sz (fun _ jl => d.line (hK jl))
    (subX hy) (subX hz) yz yd zd cy cz (h hk) (no hy yd xy cy) (no hz zd xz cz)
    (it.trans inter_subset_left) (it.trans inter_subset_right) ik
  refine ⟨by omega,missing_rank (d.small _ d.hr).1 (show f ≠ 0 from fun e => nz (by rw [e,map_zero]))
    (by omega) ?_⟩
  intro p hp
  obtain ⟨m,t⟩ := mem_sdiff.mp hp
  obtain ⟨px,np⟩ := mem_sdiff.mp m
  exact van p (mem_sdiff.mpr ⟨mem_rest.mpr ⟨px,fun e => np (sub' e),
    fun e => np (e.symm ▸ hy),fun e => np (e.symm ▸ hz)⟩,t⟩)

theorem off_six_rank {I T' : F} (hv : V ∈ R \ S) (xv : x ∈ V)
    (ha : A ∈ R \ S) (hb : B ∈ R \ S) (av : A ≠ V) (bv : B ≠ V)
    (hy : y ∈ grid (S∩R) x A) (hz : z ∈ grid (S∩R) x B) (yz : y ≠ z)
    (cy : Cov X y T) (cz : Cov X z T') (it : I ⊆ T ∩ T') (hi : 2 ≤ I.card) :
    I.card ≤ 4 ∧ Function.Injective (samples (M X R ∩ U I) (I.card-2)) ∧
      I.card*(I.card-1)/2 ≤ (M X R ∩ U I).card := by
  have vr := (mem_sdiff.mp hv).1
  have K : insert V (S∩R) ⊆ R := insert_subset vr inter_subset_right
  have n : (insert V (S∩R)).card + 4 = 7 := by
    rw [card_insert_of_notMem (fun h => (mem_sdiff.mp hv).2 (mem_inter.mp h).1),d.two]
  have out {l : N} {p : Pt} (hl : l ∈ R \ S) (lv : l ≠ V)
      (hp : p ∈ grid (S∩R) x l) : p ∉ U (insert V (S∩R)) := by
    rw [U,biUnion_insert]
    exact fun e => (mem_union.mp e).elim (d.grid_private hl hv lv hp) (mem_grid.mp hp).2.1
  have yR := memU (mem_sdiff.mp ha).1 (mem_grid.mp hy).1
  have zR := memU (mem_sdiff.mp hb).1 (mem_grid.mp hz).1
  have no : Disjoint I (insert V (S∩R)) := by
    rw [disjoint_insert_right]
    exact ⟨fun e => (d.cond.1 _ vr xv).2.2 y yR T cy (mem_inter.mp (it e)).1,
      (d.cond.2.2 _ yR (mem_grid.mp hy).2.1 (mem_grid.mp hy).2.2.symm _ cy).1.mono_left
        (it.trans inter_subset_left)⟩
  have m := d.pair_rank (r := I.card-2) (subset_insert ..) K n (by rw [d.twenty vr xv])
    yR zR (out ha av hy) (out hb bv hz) (mem_grid.mp hy).2.2.symm (mem_grid.mp hz).2.2.symm
    yz cy cz it no (by omega)
  rw [show I.card-2+2=I.card by omega,show I.card-2+1=I.card-1 by omega] at m
  exact m

end Block
end
end W24KRows
end

section
namespace W24KRows
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
noncomputable section
variable {X v u l k m A B V : N} {R Q S T : F} {G : Finset F} {x y z : Pt}
variable {p q : Pt}


namespace Block
variable (d : Block X G R x S)
include d


theorem all_rank {I T' : F} (ha : A ∈ R \ S) (hb : B ∈ R \ S)
    (hy : y ∈ grid (S∩R) x A) (hz : z ∈ grid (S∩R) x B) (yz : y ≠ z)
    (cy : Cov X y T) (cz : Cov X z T') (it : I ⊆ T ∩ T') (hi : 3 ≤ I.card) :
    I.card ≤ 5 ∧ Function.Injective (samples (M X R ∩ U I) (I.card-3)) ∧
      (I.card-1)*(I.card-2)/2 ≤ (M X R ∩ U I).card := by
  have yR := memU (mem_sdiff.mp ha).1 (mem_grid.mp hy).1
  have zR := memU (mem_sdiff.mp hb).1 (mem_grid.mp hz).1
  obtain ⟨_,yd,xy⟩ := mem_grid.mp hy
  obtain ⟨_,zd,xz⟩ := mem_grid.mp hz
  have no := (d.cond.2.2 _ yR yd xy.symm _ cy).1.mono_left (it.trans inter_subset_left)
  have m := d.pair_rank (r := I.card-3) (n := 5) Subset.rfl inter_subset_right
    (by rw [d.two]) (by rw [d.full]) yR zR yd zd xy.symm xz.symm yz cy cz it no (by omega)
  rw [show I.card-3+2=I.card-1 by omega,show I.card-3+1=I.card-2 by omega] at m
  exact m

end Block
end
end W24KRows
end
end

section
namespace W24KRows
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

structure Chart (X K J V A : N) (p q : Pt) where
  k : Pt → (ℝ × ZMod 2)
  l : Pt → (ℝ × ZMod 2)
  v : Pt → (ℝ × ZMod 2)
  kinj : Set.InjOn k ↑K
  linj : Set.InjOn l ↑J
  vinj : Set.InjOn v ↑V
  kzero : ∀ a ∈ K, k a = 0 ↔ a ∈ A
  lzero : ∀ a ∈ J, l a = 0 ↔ a ∈ A
  vn : ∀ a ∈ V, v a ≠ 0
  tri : ∀ m, L X m → ∀ a ∈ K, a ∈ m → ∀ b ∈ J, b ∈ m → ∀ c ∈ V, c ∈ m → k a = l b + v c
  spare : ∀ m, L X m → aligned X A p q m → ∀ a ∈ K, a ∈ m → ∀ b ∈ J, b ∈ m → k a = l b

end W24KRows
end

section
/-! Evaluate a linear form from its values on a projective basis. -/
namespace W24KRows.Coord
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical
noncomputable section
variable {X K J V A : N} {p q : Pt}


def generates (x y z : Pt → ℝ) :=
  ∀ u : Equation, ∃ h k t : ℝ, ∀ a : Pt, atE u a = h*x a + k*y a + t*z a

theorem eq_zero {u v : Equation} {a b c : Pt} (ne : a ≠ b)
    (av : atE v a = 0) (bv : atE v b = 0) (cv : atE v c ≠ 0)
    (au : atE u a = 0) (bu : atE u b = 0) (cu : atE u c = 0) (p : Pt) :
    atE u p = 0 := by
  by_cases hu : u.1 ≠ 0 ∨ u.2.1 ≠ 0
  · exact (cv (OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1.transfer
      (u:=u) (v:=v) (z:=c) hu ne au bu av bv cu)).elim
  push Not at hu
  unfold atE at au ⊢
  simpa [hu.1,hu.2] using au

theorem from_frame {u v w : Equation} {a b c : Pt} (ne : a ≠ b)
    (au : atE u a = 0) (av : atE v a ≠ 0) (aw : atE w a = 0)
    (bu : atE u b ≠ 0) (bv : atE v b = 0) (bw : atE w b = 0)
    (cw : atE w c ≠ 0) : generates (atE u) (atE v) (atE w) := by
  intro m
  let h := atE m b / atE u b
  let k := atE m a / atE v a
  let t := (atE m c - h*atE u c - k*atE v c) / atE w c
  let G : Equation :=
    (m.1 - h*u.1 - k*v.1 - t*w.1,
      m.2.1 - h*u.2.1 - k*v.2.1 - t*w.2.1,
      m.2.2 - h*u.2.2 - k*v.2.2 - t*w.2.2)
  have ev (p : Pt) :
      atE G p = atE m p - h*atE u p - k*atE v p - t*atE w p := by
    simp only [atE,G]
    ring
  have ag : atE G a = 0 := by
    rw [ev,au,aw,show k*atE v a = atE m a from div_mul_cancel₀ _ av]
    ring
  have bg : atE G b = 0 := by
    rw [ev,bv,bw,show h*atE u b = atE m b from div_mul_cancel₀ _ bu]
    ring
  have cg : atE G c = 0 := by
    rw [ev,show t*atE w c = _ from div_mul_cancel₀ (atE m c - h*atE u c - k*atE v c) cw]
    ring
  refine ⟨h,k,t,fun p => ?_⟩
  have e := eq_zero ne aw bw cw ag bg cg p
  rw [ev] at e
  linarith

variable {x y z : Pt → ℝ} {a b : Pt}

theorem generates.rescale (r : generates x y z) {h k : ℝ} (hn : h ≠ 0) (kn : k ≠ 0) :
    generates (fun a => h*x a) (fun a => k*y a) z := by
  intro u
  obtain ⟨α,β,γ,e⟩ := r u
  refine ⟨α/h,β/k,γ,fun p => ?_⟩
  rw [← mul_assoc,div_mul_cancel₀ _ hn,← mul_assoc (β/k),div_mul_cancel₀ _ kn]
  exact e p

theorem generates.proportional (r : generates x y z) {t : ℝ}
    (hx : x a = t*x b) (hy : y a = t*y b) (hz : z a = t*z b) : a = b := by
  have aux (u : Equation) : atE u a = t * atE u b := by
    obtain ⟨α,β,γ,e⟩ := r u
    rw [e a,e b,hx,hy,hz]
    ring
  have ht : (1 : ℝ) = t := by simpa [atE] using aux (0,0,1)
  apply Prod.ext
  · simpa [atE,← ht] using aux (1,0,0)
  · simpa [atE,← ht] using aux (0,1,0)

theorem generates.flip (r : generates x y z) : generates y x z := by
  intro u
  obtain ⟨α,β,γ,e⟩ := r u
  exact ⟨β,α,γ,fun p => (e p).trans (by rw [add_comm (α*x p)])⟩

theorem generates.ratio (r : generates x y z) {g : ℝ}
    (ha : x a + g*z a = 0) (hb : x b + g*z b = 0)
    (ya : y a ≠ 0) (yb : y b ≠ 0) (eq : z a / y a = z b / y b) :
    a = b := by
  have h : z a = y a / y b * z b := by
    rw [div_mul_eq_mul_div,eq_div_iff yb,mul_comm (y a)]
    exact (div_eq_div_iff ya yb).mp eq
  refine r.proportional ?_ (div_mul_cancel₀ _ yb).symm h
  rw [show x a = -(g*z a) from eq_neg_of_add_eq_zero_left ha,
    show x b = -(g*z b) from eq_neg_of_add_eq_zero_left hb,h]
  ring

theorem generates.ratioV (r : generates x y z) {g : ℝ}
    (ha : x a + y a + g*z a = 0) (hb : x b + y b + g*z b = 0)
    (ya : y a ≠ 0) (yb : y b ≠ 0) (eq : z a / y a = z b / y b) :
    a = b := by
  have h : z a = y a / y b * z b := by
    rw [div_mul_eq_mul_div,eq_div_iff yb,mul_comm (y a)]
    exact (div_eq_div_iff ya yb).mp eq
  refine r.proportional ?_ (div_mul_cancel₀ _ yb).symm h
  have y' := div_mul_cancel₀ (y a) yb
  linear_combination ha - y a / y b * hb - g*h + y'

end
end W24KRows.Coord
end

section
/-! A frame with A as the line at infinity and V given by x+y+g z = 0. -/
namespace W24KRows.Coord
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical
noncomputable section
variable {X K J V A : N} {p q : Pt}


structure Frame (X K J V A : N) where
  x : Pt → ℝ
  y : Pt → ℝ
  z : Pt → ℝ
  g : ℝ
  gen : generates x y z
  z_eq : ∀ t, z t = value X t A
  az : ∀ a ∈ X, z a = 0 ↔ a ∈ A
  kk : ∀ a ∈ K, x a = 0 ∧ y a ≠ 0 ∧ y a + g*z a ≠ 0
  jj : ∀ b ∈ J, y b = 0 ∧ x b ≠ 0 ∧ x b + g*z b ≠ 0
  vv : ∀ c ∈ V, x c + y c + g*z c = 0 ∧ x c ≠ 0 ∧ y c ≠ 0 ∧ z c ≠ 0
  ksub : K ⊆ X
  jsub : J ⊆ X

theorem val_iff {D : N} (ld : L X D) {t : Pt} (tx : t ∈ X) :
    atE (eqn X D) t = 0 ↔ t ∈ D := by
  rw [← value_eq]
  exact linValue ld tx

theorem frame (lk : L X K) (lj : L X J) (lv : L X V) (la : L X A)
    (kj : Disjoint K J) (vk : Disjoint V K) (vj : Disjoint V J) (av : Disjoint A V)
    {a b c : Pt} (ka : a ∈ K) (aa : a ∈ A) (jb : b ∈ J) (ab : b ∈ A) (vc : c ∈ V) :
    Nonempty (Frame X K J V A) := by
  let u := eqn X K
  let v := eqn X J
  let w := eqn X A
  have ax := lk.sub ka
  have bx := lj.sub jb
  have cx := lv.sub vc
  have ne : a ≠ b := fun e => disjoint_left.mp kj ka (e.symm ▸ jb)
  have ua : atE u a = 0 := (val_iff lk ax).mpr ka
  have ub : atE u b ≠ 0 := (val_iff lk bx).not.mpr (disjoint_right.mp kj jb)
  have va : atE v a ≠ 0 := (val_iff lj ax).not.mpr (disjoint_left.mp kj ka)
  have vb : atE v b = 0 := (val_iff lj bx).mpr jb
  have wa : atE w a = 0 := (val_iff la ax).mpr aa
  have wb : atE w b = 0 := (val_iff la bx).mpr ab
  have wc : atE w c ≠ 0 := (val_iff la cx).not.mpr (disjoint_right.mp av vc)
  have gen := from_frame ne ua va wa ub vb wb wc
  obtain ⟨h,k,g,e⟩ := gen (eqn X V)
  have hn : h ≠ 0 := by
    intro h0
    apply disjoint_left.mp av ab
    exact (val_iff lv bx).mp (by rw [e b,h0,vb,wb]; ring)
  have kn : k ≠ 0 := by
    intro k0
    apply disjoint_left.mp av aa
    exact (val_iff lv ax).mp (by rw [e a,k0,ua,wa]; ring)
  refine ⟨⟨fun a => h*atE u a, fun a => k*atE v a, atE w, g, gen.rescale hn kn,
    fun t => (value_eq X A t).symm,fun _ hx => val_iff la hx,?_,?_,?_,lk.sub,lj.sub⟩⟩
  · intro t tk
    have tx := lk.sub tk
    have tu : atE u t = 0 := (val_iff lk tx).mpr tk
    have tv : atE v t ≠ 0 := (val_iff lj tx).not.mpr (disjoint_left.mp kj tk)
    refine ⟨by rw [tu,mul_zero],mul_ne_zero kn tv,?_⟩
    have nf := (val_iff lv tx).not.mpr (disjoint_right.mp vk tk)
    rw [e t,tu,mul_zero,zero_add] at nf
    exact nf
  · intro t tj
    have tx := lj.sub tj
    have tu : atE u t ≠ 0 := (val_iff lk tx).not.mpr (disjoint_right.mp kj tj)
    have tv : atE v t = 0 := (val_iff lj tx).mpr tj
    refine ⟨by rw [tv,mul_zero],mul_ne_zero hn tu,?_⟩
    have nf := (val_iff lv tx).not.mpr (disjoint_right.mp vj tj)
    rw [e t,tv,mul_zero,add_zero] at nf
    exact nf
  · intro t tv
    have tx := lv.sub tv
    exact ⟨(e t).symm.trans ((val_iff lv tx).mpr tv),
      mul_ne_zero hn ((val_iff lk tx).not.mpr (disjoint_left.mp vk tv)),
      mul_ne_zero kn ((val_iff lj tx).not.mpr (disjoint_left.mp vj tv)),
      (val_iff la tx).not.mpr (disjoint_right.mp av tv)⟩
end
end W24KRows.Coord
end

section
/-! A line joining two rows has normalised equation z = u y + d x. -/
namespace W24KRows.Coord
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical
noncomputable section
variable {X K J V A : N} {p q : Pt}

namespace Frame
variable (f : Frame X K J V A)
variable {a b c : Pt} {m : N}

def U (a : Pt) := f.z a / f.y a
def D (b : Pt) := f.z b / f.x b

theorem U_mul (ny : f.y a ≠ 0) : f.U a * f.y a = f.z a := div_mul_cancel₀ _ ny

theorem D_mul (nx : f.x b ≠ 0) : f.D b * f.x b = f.z b := div_mul_cancel₀ _ nx

theorem coeff {r s t : ℝ} (x z : ℝ) (nx : x ≠ 0)
    (eq : r*x + t*z = 0) (es : s*x = z) : r = -(t*s) := by
  apply mul_right_cancel₀ nx
  rw [neg_mul,mul_assoc,es]
  exact eq_neg_of_add_eq_zero_left eq

theorem line (lm : L X m) (ak : a ∈ K) (am : a ∈ m) (bj : b ∈ J) (bm : b ∈ m) :
    ∃ t : ℝ, t ≠ 0 ∧ ∀ c, value X c m = t * (f.z c - f.U a*f.y c - f.D b*f.x c) := by
  obtain ⟨h,k,t,e⟩ := f.gen (eqn X m)
  have ea := (val_iff lm (lm.sub am)).mpr am
  have eb := (val_iff lm (lm.sub bm)).mpr bm
  rw [e a,(f.kk a ak).1,mul_zero,zero_add] at ea
  rw [e b,(f.jj b bj).1,mul_zero,add_zero] at eb
  have na := (f.kk a ak).2.1
  have nb := (f.jj b bj).2.1
  have ek := coeff _ _ na ea (f.U_mul na)
  have eh := coeff _ _ nb eb (f.D_mul nb)
  have norm (c) : atE (eqn X m) c = t * (f.z c - f.U a*f.y c - f.D b*f.x c) := by
    rw [e c,ek,eh]
    ring
  refine ⟨t,?_,fun c => (value_eq X m c).trans (norm c)⟩
  intro n
  have z (c) : atE (eqn X m) c = 0 := by rw [norm c,n,zero_mul]
  have z0 := z (0,0)
  have z1 := z (1,0)
  have z2 := z (0,1)
  simp only [atE,mul_zero,mul_one,zero_add,add_zero] at z0 z1 z2
  exact (linInfo lm).1.elim (fun h => h (by linarith)) (fun h => h (by linarith))

theorem transversal (lm : L X m) (ak : a ∈ K) (am : a ∈ m) (bj : b ∈ J) (bm : b ∈ m)
    (cv : c ∈ V) (cm : c ∈ m) :
    f.U a = f.D b + f.U c + f.g * f.D b * f.U c := by
  obtain ⟨t,nt,e⟩ := f.line lm ak am bj bm
  have ec := (show value X c m = 0 from (linValue lm (lm.sub cm)).mpr cm)
  rw [e c] at ec
  have h := (mul_eq_zero.mp ec).resolve_left nt
  obtain ⟨v,_,ny,_⟩ := f.vv _ cv
  apply mul_right_cancel₀ ny
  linear_combination -h - f.D b * v - (1 + f.g * f.D b) * f.U_mul ny

theorem spare (hp : p ∈ V) (hq : q ∈ V) (ne : p ≠ q)
    (lm : L X m) (al : aligned X A p q m) (ak : a ∈ K) (am : a ∈ m)
    (bj : b ∈ J) (bm : b ∈ m) : f.U a = f.D b := by
  obtain ⟨t,nt,e⟩ := f.line lm ak am bj bm
  obtain ⟨vp,_,yp,_⟩ := f.vv _ hp
  obtain ⟨vq,_,yq,_⟩ := f.vv _ hq
  have det : f.z p * f.y q - f.z q * f.y p ≠ 0 := by
    intro bad
    exact ne (f.gen.ratioV vp vq yp yq ((div_eq_div_iff yp yq).mpr (sub_eq_zero.mp bad)))
  unfold aligned trace at al
  rw [← f.z_eq,← f.z_eq,e p,e q] at al
  apply sub_eq_zero.mp
  apply mul_right_cancel₀ det
  apply mul_left_cancel₀ nt
  rw [zero_mul,mul_zero]
  linear_combination al + t * f.D b * (f.z q * vp - f.z p * vq)
end Frame
end
end W24KRows.Coord
end

section
/-! Additive coordinates for a one-parameter affine law. -/
namespace W24KRows.Coord
noncomputable section

def bit (x : ℝ) : ZMod 2 := if x < 0 then 1 else 0

theorem bit_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    bit (x*y) = bit x + bit y := by
  rcases lt_or_gt_of_ne hx with hx|hx <;> rcases lt_or_gt_of_ne hy with hy|hy
  · have h := mul_pos_of_neg_of_neg hx hy
    simp only [bit, if_neg h.not_gt, if_pos hx, if_pos hy]
    decide
  · have h := mul_neg_of_neg_of_pos hx hy
    simp [bit, h, hx, hy.not_gt]
  · have h := mul_neg_of_pos_of_neg hx hy
    simp [bit, h, hx.not_gt, hy]
  · have h := mul_pos hx hy
    simp [bit, h.not_gt, hx.not_gt, hy.not_gt]

def encode (g t : ℝ) : ℝ × ZMod 2 :=
  if g = 0 then (t, 0) else (Real.log |1 + g*t|, bit (1 + g*t))

theorem encode_zero (g : ℝ) : encode g 0 = 0 := by
  by_cases h : g = 0
  · simp [encode,h]
  · simp [encode,h,bit]

theorem encode_add {g u d w : ℝ} (hd : 1 + g*d ≠ 0) (hw : 1 + g*w ≠ 0)
    (h : u = d + w + g*d*w) : encode g u = encode g d + encode g w := by
  by_cases hg : g = 0
  · subst g
    simp [encode,h,Prod.mk_add_mk]
  have hh : 1 + g*u = (1 + g*d)*(1 + g*w) := by rw [h]; ring
  simp only [encode, if_neg hg, hh, abs_mul, Real.log_mul (abs_ne_zero.mpr hd)
    (abs_ne_zero.mpr hw), bit_mul hd hw, Prod.mk_add_mk]

theorem encode_inj {g u v : ℝ} (hu : 1 + g*u ≠ 0) (hv : 1 + g*v ≠ 0)
    (h : encode g u = encode g v) : u = v := by
  by_cases hg : g = 0
  · simpa [encode,hg] using h
  simp only [encode, if_neg hg, Prod.mk.injEq] at h
  have a := Real.log_injOn_pos (show |1 + g*u| ∈ Set.Ioi 0 from abs_pos.mpr hu)
    (show |1 + g*v| ∈ Set.Ioi 0 from abs_pos.mpr hv) h.1
  apply mul_left_cancel₀ hg
  have b := h.2
  rcases lt_or_gt_of_ne hu with h1|h1 <;> rcases lt_or_gt_of_ne hv with h2|h2
  · rw [abs_of_neg h1,abs_of_neg h2] at a
    linarith
  · simp [bit,h1,h2.not_gt] at b
  · simp [bit,h1.not_gt,h2] at b
  · rw [abs_of_pos h1,abs_of_pos h2] at a
    linarith

theorem encode_eq_zero {g u : ℝ} (hu : 1 + g*u ≠ 0) : encode g u = 0 ↔ u = 0 :=
  ⟨fun h => encode_inj hu (by simp) (h.trans (encode_zero g).symm),
   fun h => h.symm ▸ encode_zero g⟩

end
end W24KRows.Coord
end

section
/-! Passing from the affine law to additive coordinates. -/
namespace W24KRows.Coord
open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Paired
open scoped Classical
noncomputable section
variable {X K J V A : N} {p q : Pt}

namespace Frame
variable (f : Frame X K J V A)
variable {a b c : Pt}

theorem unit_ratio {x z g : ℝ} (nx : x ≠ 0) (ng : x + g*z ≠ 0) :
    1 + g*(z/x) ≠ 0 := by
  intro h
  apply ng
  rw [← mul_div_assoc] at h
  have i := (div_eq_iff nx).mp (eq_neg_of_add_eq_zero_right h)
  linarith

theorem unit_k (ak : a ∈ K) : 1 + f.g * f.U a ≠ 0 :=
  unit_ratio (f.kk a ak).2.1 (f.kk a ak).2.2

theorem unit_j (bj : b ∈ J) : 1 + f.g * f.D b ≠ 0 :=
  unit_ratio (f.jj b bj).2.1 (f.jj b bj).2.2

theorem unit_v (cv : c ∈ V) : 1 + f.g * f.U c ≠ 0 := by
  obtain ⟨h,nx,ny,_⟩ := f.vv c cv
  exact unit_ratio ny (by intro e; exact nx (by linarith : f.x c = 0))

include f in
theorem chart (hp : p ∈ V) (hq : q ∈ V) (ne : p ≠ q) :
    Nonempty (Chart X K J V A p q) := by
  refine ⟨⟨fun a => encode f.g (f.U a),fun b => encode f.g (f.D b),fun c => encode f.g (f.U c),
    ?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro u hu v hv eq
    have h := encode_inj (f.unit_k hu) (f.unit_k hv) eq
    exact f.gen.ratio (g:=0) (by simp [(f.kk _ hu).1]) (by simp [(f.kk _ hv).1])
      (f.kk _ hu).2.1 (f.kk _ hv).2.1 h
  · intro u hu v hv eq
    have h := encode_inj (f.unit_j hu) (f.unit_j hv) eq
    exact f.gen.flip.ratio (g:=0) (by simp [(f.jj _ hu).1]) (by simp [(f.jj _ hv).1])
      (f.jj _ hu).2.1 (f.jj _ hv).2.1 h
  · intro u hu v hv eq
    have h := encode_inj (f.unit_v hu) (f.unit_v hv) eq
    exact f.gen.ratioV (f.vv _ hu).1 (f.vv _ hv).1 (f.vv _ hu).2.2.1 (f.vv _ hv).2.2.1 h
  · intro a ak
    rw [encode_eq_zero (f.unit_k ak),U,div_eq_zero_iff]
    rw [or_iff_left (f.kk _ ak).2.1]; exact f.az a (f.ksub ak)
  · intro b bj
    rw [encode_eq_zero (f.unit_j bj),D,div_eq_zero_iff]
    rw [or_iff_left (f.jj _ bj).2.1]; exact f.az b (f.jsub bj)
  · intro c cv
    exact (encode_eq_zero (f.unit_v cv)).not.mpr
      (div_ne_zero (f.vv _ cv).2.2.2 (f.vv _ cv).2.2.1)
  · intro m lm a ak am b bj bm c cv cm
    exact encode_add (f.unit_j bj) (f.unit_v cv) (f.transversal lm ak am bj bm cv cm)
  · intro m lm al a ak am b bj bm
    exact congrArg (encode f.g) (f.spare hp hq ne lm al ak am bj bm)

end Frame
end
end W24KRows.Coord
end

section
/-!
# The projective dictionary in the seven case

Take A as the line at infinity. After scaling the two remaining axes,
the third row has form x+y+g z = 0. The transversal relation
u = d+w+g d w encodes additively both when g = 0 and when g ≠ 0.
In the latter case the logarithm of the absolute value and a sign bit
are both necessary.
-/
namespace W24KRows.SevenCase
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
noncomputable section
variable {X K J V A B : N} {G : Finset F} {R S : F} {x p q : Pt}
variable (d : SevenCase X G R x S V A B)
include d

theorem axes (hk : K ∈ S ∩ R) (hj : J ∈ S ∩ R) (ne : K ≠ J) :
    Disjoint K J ∧ (K ∩ A).Nonempty ∧ (J ∩ A).Nonempty := by
  have eq : S ∩ R = {K,J} := (eq_of_subset_of_card_le
    (insert_subset hk (singleton_subset_iff.mpr hj)) (by rw [d.two,card_pair ne])).symm
  have u : U (S ∩ R) = K ∪ J := by rw [eq,U,biUnion_insert,singleton_biUnion]; rfl
  have lk := d.line (mem_inter.mp hk).2
  have lj := d.line (mem_inter.mp hj).2
  have la := d.line (mem_sdiff.mp d.a).1
  have capk := d.cap _ lk
  have capj := d.cap _ lj
  have full := d.full
  rw [u] at full
  have ij := card_union_add_card_inter K J
  have dis : Disjoint K J := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have hit := d.hit
  rw [u,inter_comm,union_inter_distrib_right] at hit
  have h := card_union_le (K ∩ A) (J ∩ A)
  have k : (K ∩ A).card ≤ 1 := lk.meet la
    (fun e => (mem_sdiff.mp d.a).2 (e ▸ (mem_inter.mp hk).1))
  have j : (J ∩ A).card ≤ 1 := lj.meet la
    (fun e => (mem_sdiff.mp d.a).2 (e ▸ (mem_inter.mp hj).1))
  exact ⟨dis,card_pos.mp (by omega),card_pos.mp (by omega)⟩

theorem chart (hk : K ∈ S ∩ R) (hj : J ∈ S ∩ R) (ne : K ≠ J) (hp : p ∈ V)
    (hq : q ∈ V) (hne : p ≠ q) : Nonempty (Chart X K J V A p q) := by
  obtain ⟨kj,⟨a,ha⟩,⟨b,hb⟩⟩ := d.axes hk hj ne
  have vk : Disjoint V K := d.dv.mono_right fun _ t => memU hk t
  have vj : Disjoint V J := d.dv.mono_right fun _ t => memU hj t
  obtain ⟨f⟩ := Coord.frame (d.line (mem_inter.mp hk).2) (d.line (mem_inter.mp hj).2)
    (d.line (mem_sdiff.mp d.v).1) (d.line (mem_sdiff.mp d.a).1)
    kj vk vj d.da (mem_inter.mp ha).1 (mem_inter.mp ha).2 (mem_inter.mp hb).1
    (mem_inter.mp hb).2 hp
  exact f.chart hp hq hne
end
end W24KRows.SevenCase
end

section
/-! Shared labels from the three pencils of lines. -/
namespace W24KRows
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
noncomputable section
variable {X K J V A B : N} {G : Finset F} {R S : F} {x p q : Pt}

theorem common_labels {T : F} {f g : Pt → ℝ × ZMod 2}
    (hc : 5 ≤ T.card) (kj : Disjoint K J)
    (fi : Set.InjOn f ↑K) (gi : Set.InjOn g ↑J)
    (supp : ∀ m ∈ T, L X m ∧ ∃ a ∈ K, ∃ b ∈ J, a ∈ m ∧ b ∈ m ∧ f a = g b) :
    5 ≤ (K.image f ∩ J.image g).card := by
  have ex : ∀ m ∈ T, ∃ a ∈ K, ∃ b ∈ J, a ∈ m ∧ b ∈ m ∧ f a = g b :=
    fun _ h => (supp _ h).2
  choose! a ha b hb am bm eq using ex
  refine hc.trans (card_le_card_of_injOn (fun m => f (a m)) ?_ ?_)
  · intro m hm
    exact mem_inter.mpr ⟨mem_image_of_mem f (ha m hm),
      mem_image.mpr ⟨b m,hb m hm,(eq m hm).symm⟩⟩
  intro l hl m hm e
  have ea := fi (ha l hl) (ha m hm) e
  have eb := gi (hb l hl) (hb m hm) ((eq l hl).symm.trans (e.trans (eq m hm)))
  by_contra ne
  have ij := (supp l hl).1.meet (supp m hm).1 ne
  have t := card_le_one.mp ij _ (mem_inter.mpr ⟨am l hl,ea.symm ▸ am m hm⟩)
    _ (mem_inter.mpr ⟨bm l hl,eb.symm ▸ bm m hm⟩)
  exact disjoint_left.mp kj (ha l hl) (t.symm ▸ hb l hl)

namespace SevenCase
variable (d : SevenCase X G R x S V A B)
include d

theorem overlap_kj (hk : K ∈ S ∩ R) (hj : J ∈ S ∩ R) (ne : K ≠ J)
    (hp : p ∈ V) (hq : q ∈ V) (hn : p ≠ q) (f : Chart X K J V A p q) :
    5 ≤ ((K \ A).image f.k ∩ (J \ A).image f.l).card := by
  have dis : Disjoint (K \ A) (J \ A) := (d.axes hk hj ne).1.mono sdiff_subset sdiff_subset
  refine common_labels (X:=X) (d.five_lines hp hq hn) dis
    (f.kinj.mono (show ↑(K \ A) ⊆ (↑K : Set Pt) from fun _ h => (mem_sdiff.mp h).1))
    (f.linj.mono (show ↑(J \ A) ⊆ (↑J : Set Pt) from fun _ h => (mem_sdiff.mp h).1)) ?_
  intro m hm
  obtain ⟨lm,ma,_,al,h⟩ := (mem_filter.mp hm).2
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (K ∩ m).card by rw [h _ hk]; decide)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (J ∩ m).card by rw [h _ hj]; decide)
  obtain ⟨ak,am⟩ := mem_inter.mp ha
  obtain ⟨bj,bm⟩ := mem_inter.mp hb
  exact ⟨lm,a,mem_sdiff.mpr ⟨ak,disjoint_left.mp ma am⟩,
    b,mem_sdiff.mpr ⟨bj,disjoint_left.mp ma bm⟩,am,bm,f.spare m lm al a ak am b bj bm⟩

theorem overlap_kv (hk : K ∈ S ∩ R) (hj : J ∈ S ∩ R) (ne : K ≠ J)
    (f : Chart X K J V A p q) :
    5 ≤ ((K \ A).image f.k ∩ V.image f.v).card := by
  obtain ⟨b,hb⟩ := (d.axes hk hj ne).2.2
  obtain ⟨bj,ba⟩ := mem_inter.mp hb
  have dis : Disjoint (K \ A) V := d.dv.symm.mono_left fun _ h => memU hk (mem_sdiff.mp h).1
  refine common_labels (X:=X) (d.cross_five ba (memU hj bj)) dis
    (f.kinj.mono (show ↑(K \ A) ⊆ (↑K : Set Pt) from fun _ h => (mem_sdiff.mp h).1)) f.vinj ?_
  intro m hm
  obtain ⟨pm,t⟩ := mem_filter.mp hm
  obtain ⟨lm,bm,_,h⟩ := mem_pencil.mp pm
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (K ∩ m).card by rw [h _ hk]; decide)
  obtain ⟨ak,am⟩ := mem_inter.mp ha
  obtain ⟨c,cm,cv⟩ := not_disjoint_iff.mp t
  have e := f.tri m lm a ak am b bj bm c cv cm
  rw [(f.lzero b bj).mpr ba,zero_add] at e
  have aa : a ∉ A := fun j => f.vn c cv (e.symm.trans ((f.kzero a ak).mpr j))
  exact ⟨lm,a,mem_sdiff.mpr ⟨ak,aa⟩,c,cv,am,cm,e⟩

theorem overlap_jv (hk : K ∈ S ∩ R) (hj : J ∈ S ∩ R) (ne : K ≠ J)
    (f : Chart X K J V A p q) :
    5 ≤ ((J \ A).image f.l ∩ (V.image f.v).image (fun t => -t)).card := by
  obtain ⟨a,ha⟩ := (d.axes hk hj ne).2.1
  obtain ⟨ak,aa⟩ := mem_inter.mp ha
  have dis : Disjoint (J \ A) V := d.dv.symm.mono_left fun _ h => memU hj (mem_sdiff.mp h).1
  have gi : Set.InjOn (fun t => -f.v t) ↑V :=
    fun _ h _ h' e => f.vinj h h' (neg_injective e)
  rw [image_image]
  refine common_labels (X:=X) (d.cross_five aa (memU hk ak)) dis
    (f.linj.mono (show ↑(J \ A) ⊆ (↑J : Set Pt) from fun _ h => (mem_sdiff.mp h).1)) gi ?_
  intro m hm
  obtain ⟨pm,t⟩ := mem_filter.mp hm
  obtain ⟨lm,am,_,h⟩ := mem_pencil.mp pm
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (J ∩ m).card by rw [h _ hj]; decide)
  obtain ⟨bj,bm⟩ := mem_inter.mp hb
  obtain ⟨c,cm,cv⟩ := not_disjoint_iff.mp t
  have e := f.tri m lm a ak am b bj bm c cv cm
  rw [(f.kzero a ak).mpr aa] at e
  have ba : b ∉ A := by
    intro h'
    rw [(f.lzero b bj).mpr h',zero_add] at e
    exact f.vn c cv e.symm
  exact ⟨lm,b,mem_sdiff.mpr ⟨bj,ba⟩,c,cv,bm,cm,eq_neg_of_add_eq_zero_left e.symm⟩

end SevenCase
end
end W24KRows


/-! Any one of the B matchings gives an equality of the three label sums. -/
namespace W24KRows
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
noncomputable section
variable {X K J V A B : N} {G : Finset F} {R S : F} {x p q : Pt}

theorem labelled_sum {T : F} {D : N} {u : Pt → ℝ × ZMod 2} (ht : Matches T D)
    (hu : Set.InjOn u ↑D) : ∃ f : N → Pt,
      (∀ m ∈ T, f m ∈ D ∧ f m ∈ m) ∧ (∑ z ∈ D.image u, z) = ∑ m ∈ T, u (f m) := by
  have ex : ∀ m ∈ T, ∃ t, t ∈ D ∧ t ∈ m := by
    intro m hm
    obtain ⟨t,h⟩ := card_pos.mp (show 0 < (D ∩ m).card by rw [ht.2.2 m hm]; decide)
    exact ⟨t,mem_inter.mp h⟩
  choose! f hf fm using ex
  have im : T.image f = D := by
    apply Subset.antisymm (image_subset_iff.mpr hf)
    intro a ha
    obtain ⟨m,hm,am⟩ := mem_biUnion.mp (ht.1 ha)
    exact mem_image.mpr ⟨m,hm,card_le_one.mp (ht.2.2 m hm).le _
      (mem_inter.mpr ⟨hf m hm,fm m hm⟩) _ (mem_inter.mpr ⟨ha,am⟩)⟩
  have inj : Set.InjOn f ↑T := card_image_iff.mp (by rw [im,ht.2.1])
  refine ⟨f,fun m hm => ⟨hf m hm,fm m hm⟩,?_⟩
  rw [sum_image hu,← im,sum_image inj]

namespace SevenCase
variable (d : SevenCase X G R x S V A B)
include d

theorem sums (hk : K ∈ S ∩ R) (hj : J ∈ S ∩ R) (f : Chart X K J V A p q) :
    ((K \ A).image f.k).card = 6 ∧ ((J \ A).image f.l).card = 6 ∧ (V.image f.v).card = 6 ∧
    (∑ u ∈ (K \ A).image f.k, u) = (∑ u ∈ (J \ A).image f.l, u) + (∑ u ∈ V.image f.v, u) := by
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < B.card by rw [d.b5]; decide)
  have ob := d.own_small d.b d.xb
  rw [sdiff_eq_self_of_disjoint d.db] at ob
  obtain ⟨T,ct⟩ := d.own_cov (mem_sdiff.mp d.b).1 (ob.symm ▸ hb : b ∈ Own R B)
  obtain ⟨mv,m⟩ := d.triple hb ct
  have mk := m K hk
  have mj := m J hj
  have ki : Set.InjOn f.k ↑(K \ A) := f.kinj.mono fun _ h => (mem_sdiff.mp h).1
  have ji : Set.InjOn f.l ↑(J \ A) := f.linj.mono fun _ h => (mem_sdiff.mp h).1
  have tc := mv.2.1.trans d.v6
  refine ⟨(card_image_of_injOn ki).trans (mk.2.1.symm.trans tc),
    (card_image_of_injOn ji).trans (mj.2.1.symm.trans tc),
    (card_image_of_injOn f.vinj).trans d.v6,?_⟩
  obtain ⟨k,hk',sk⟩ := labelled_sum mk ki
  obtain ⟨j,hj',sj⟩ := labelled_sum mj ji
  obtain ⟨v,hv',sv⟩ := labelled_sum mv f.vinj
  rw [sk,sj,sv,← sum_add_distrib]
  apply sum_congr rfl
  intro l lt
  obtain ⟨ak,al⟩ := hk' _ lt
  obtain ⟨bj,bl⟩ := hj' _ lt
  obtain ⟨cv,cl⟩ := hv' _ lt
  exact f.tri l (ct.2.1 _ (mem_of_mem_erase lt)) _ (mem_sdiff.mp ak).1 al
    _ (mem_sdiff.mp bj).1 bl _ cv cl

end SevenCase
end
end W24KRows
end

section
namespace W25I
noncomputable section
open scoped Classical

abbrev G := ℝ × ZMod 2
abbrev Pattern := List ℤ × List ℤ × List ℤ

def eval (u : ℕ → G) (i : ℤ) : G :=
  if i = 99 then (0,1) else if i < 0 then -u i.natAbs else u i.natAbs

def values (u : ℕ → G) (l : List ℤ) : Finset G :=
  (l.map (eval u)).toFinset

set_option maxHeartbeats 1200000 in
def pats : List Pattern := [
  ([-5,-4,-3,3,4,5],[-5,-4,-3,1,3,4],[-4,-3,2,3,4,5]),
  ([-5,-4,1,2,4,5],[-5,-4,-2,1,4,5],[-5,-4,2,3,4,5]),
  ([-5,-4,1,2,4,5],[-5,-4,-2,2,4,5],[-5,-4,2,3,4,5]),
  ([-5,-4,1,2,4,5],[-5,-4,1,3,4,5],[-5,-4,-3,1,4,5]),
  ([-5,-4,1,2,4,5],[-5,-4,1,3,4,5],[-5,-4,-3,2,4,5]),
  ([-5,-4,1,2,4,5],[-5,-4,1,3,4,5],[-5,-4,-1,1,4,5]),
  ([-5,-4,1,2,4,5],[-5,-4,1,3,4,5],[-5,-4,-1,2,4,5]),
  ([-5,-4,1,4,5,99],[-5,-4,2,4,5,99],[-5,-4,3,4,5,99]),
  ([-4,-3,-2,2,3,4],[-4,-3,-2,1,2,3],[-4,-3,-2,-1,2,4]),
  ([-4,-3,-2,2,3,4],[-4,-3,-2,1,2,3],[-4,-3,-2,2,3,4]),
  ([-4,-3,-2,2,3,4],[-4,-3,-2,1,2,3],[-3,-2,-1,2,3,4]),
  ([-4,-3,-2,2,3,4],[-4,-3,-2,2,3,4],[-4,-3,-2,1,2,3]),
  ([-4,-3,1,2,3,4],[-4,-3,-2,1,2,3],[-4,-3,-2,2,3,4]),
  ([-4,-3,1,2,3,4],[-4,-3,-2,1,2,3],[-4,-3,-1,2,3,4]),
  ([-4,-3,1,2,3,4],[-4,-3,-2,1,2,3],[-3,-2,1,2,3,4]),
  ([-4,-3,1,2,3,4],[-4,-3,-2,1,2,3],[-3,-1,1,2,3,4]),
  ([-4,-3,1,2,3,4],[-4,-3,-2,1,3,4],[-4,-3,-1,1,2,3]),
  ([-4,-3,1,2,3,4],[-4,-3,-2,1,3,4],[-4,-3,-1,2,3,4]),
  ([-4,-3,1,2,3,4],[-4,-3,-2,1,3,4],[-4,-3,1,2,3,4]),
  ([-4,-3,1,2,3,4],[-4,-3,-2,2,3,4],[-4,-3,-2,1,2,3]),
  ([-4,-3,1,2,3,4],[-4,-3,-2,2,3,4],[-4,-3,-2,2,3,4]),
  ([-4,-3,1,2,3,4],[-4,-3,-2,2,3,4],[-4,-3,1,2,3,4]),
  ([-4,-3,1,2,3,4],[-4,-3,1,2,3,4],[-4,-3,-2,1,3,4]),
  ([-4,-3,1,2,3,4],[-4,-3,1,2,3,4],[-4,-3,-2,2,3,4]),
  ([-4,-3,1,3,4,99],[-4,-3,-1,1,3,99],[-3,1,2,3,4,99]),
  ([-4,-3,1,3,4,99],[-4,-3,-1,3,4,99],[-4,-3,1,2,3,99]),
  ([-4,-3,1,3,4,99],[-4,-3,1,2,3,99],[-4,-3,-2,3,4,99]),
  ([-4,-3,1,3,4,99],[-4,-3,1,2,3,99],[-4,-3,-1,3,4,99]),
  ([-4,-3,1,3,4,99],[-4,-3,1,2,3,99],[-3,-2,1,3,4,99]),
  ([-4,-3,1,3,4,99],[-4,-3,1,2,3,99],[-3,-1,1,3,4,99]),
  ([-4,-3,1,3,4,99],[-4,-3,1,3,4,99],[-4,-3,2,3,4,99]),
  ([-4,-3,1,3,4,99],[-4,-3,2,3,4,99],[-4,-3,-2,1,3,99]),
  ([-4,-3,1,3,4,99],[-4,-3,2,3,4,99],[-4,-3,-2,3,4,99]),
  ([-4,-3,1,3,4,99],[-4,-3,2,3,4,99],[-4,-3,1,3,4,99]),
  ([-4,1,2,3,4,99],[-4,-3,1,2,4,99],[-4,-2,1,3,4,99]),
  ([-4,1,2,3,4,99],[-4,-3,1,2,4,99],[-4,-2,2,3,4,99]),
  ([-4,1,2,3,4,99],[-4,-3,1,3,4,99],[-4,-3,1,3,4,99]),
  ([-4,1,2,3,4,99],[-4,-3,1,3,4,99],[-4,-3,2,3,4,99]),
  ([-4,1,2,3,4,99],[-4,-3,1,3,4,99],[-4,-1,1,3,4,99]),
  ([-4,1,2,3,4,99],[-4,-3,1,3,4,99],[-4,-1,2,3,4,99]),
  ([-3,-2,-1,1,2,3],[-3,-2,-1,1,2,3],[-3,-2,-1,1,2,3]),
  ([-3,-2,1,2,3,99],[-3,-2,-1,1,2,99],[-3,-2,-1,1,3,99]),
  ([-3,-2,1,2,3,99],[-3,-2,-1,1,2,99],[-3,-2,1,2,3,99]),
  ([-3,-2,1,2,3,99],[-3,-2,-1,1,2,99],[-2,-1,1,2,3,99]),
  ([-3,-2,1,2,3,99],[-3,-2,-1,2,3,99],[-3,-2,1,2,3,99]),
  ([-3,-2,1,2,3,99],[-3,-2,1,2,3,99],[-3,-2,-1,1,2,99]),
  ([-3,-2,1,2,3,99],[-3,-2,1,2,3,99],[-3,-2,-1,2,3,99]),
  ([-3,-2,1,2,3,99],[-3,-2,1,2,3,99],[-3,-2,1,2,3,99])]

end
end W25I
end

section
namespace W25Q
open Finset
abbrev Cell := ℕ × ℕ × ℕ
def regular (c : Cell) : Prop := c.1 ≠ 0 ∧ c.2.1 ≠ 0 ∧ c.2.2 ≠ 0
def Match (M : Finset Cell) (base : Finset ℕ) : Prop :=
  M.card = base.card ∧ M.image Prod.fst = base ∧ M.image (fun c => c.2.1) = base ∧
  M.image (fun c => c.2.2) = base
def Good (H : Cell → Prop) : Prop :=
  ∃ A : Finset (Finset Cell), A.card = 5 ∧
    (∀ M ∈ A, Match M (range 7) ∧ ∀ c ∈ M, H c ∧ c ≠ (0,0,0)) ∧
    (∀ M ∈ A, ∀ N ∈ A, M ≠ N → ∀ c ∈ M ∩ N, regular c) ∧
    ∃ colour : Cell → ℕ, (∀ M ∈ A, ∀ c ∈ M, regular c → colour c < 5) ∧
    (∀ M ∈ A, ∀ N ∈ A, ∀ c ∈ M, ∀ d ∈ N, regular c → regular d → c ≠ d →
      (M = N ∨ c.1 = d.1 ∨ c.2.1 = d.2.1 ∨ c.2.2 = d.2.2) → colour c ≠ colour d)
def U : ℕ → ℤ
  | 1 => -2
  | 2 => -1
  | 3 => 1
  | 4 => 2
  | 5 => 3
  | 6 => 5
  | _ => 0
def V : ℕ → ℤ
  | 1 => -3
  | 2 => -2
  | 3 => -1
  | 4 => 1
  | 5 => 2
  | 6 => 3
  | _ => 0
def exceptional (c : Cell) : Prop := U c.1 = V c.2.1 + U c.2.2
end W25Q
end

section
namespace W25M
open W25Q Finset

def Many (H : Cell → Prop) : Prop :=
  ∃ B : Finset (Finset Cell), B.card = 5 ∧
    (∀ M ∈ B, Match M (Icc 1 6) ∧ ∀ c ∈ M, H c) ∧
    ∀ c, ∃ M ∈ B, c ∉ M

def axis (c : Cell) (i : ℕ) : ℕ :=
  if i = 0 then c.1 else if i = 1 then c.2.1 else c.2.2

theorem cover {M : Finset Cell} (m : Match M (Icc 1 6)) (i k : ℕ)
    (hi : i < 3) (hk : k ∈ Icc 1 6) : ∃ c ∈ M, axis c i = k := by
  have e : M.image (fun c => axis c i) = Icc 1 6 := by
    interval_cases i
    · exact m.2.1
    · exact m.2.2.1
    · exact m.2.2.2
  exact mem_image.mp (e.symm ▸ hk : k ∈ M.image (fun c => axis c i))

theorem Many.two {H : Cell → Prop} (mb : Many H) (i k : ℕ)
    (hi : i < 3) (hk : k ∈ Icc 1 6) :
    ∃ c d, H c ∧ H d ∧ c ≠ d ∧ axis c i = k ∧ axis d i = k := by
  obtain ⟨B,_,good,avoids⟩ := mb
  obtain ⟨M,hm,_⟩ := avoids (0,0,0)
  obtain ⟨c,hc,hk1⟩ := cover (good M hm).1 i k hi hk
  obtain ⟨N,hn,hcn⟩ := avoids c
  obtain ⟨d,hd,hk2⟩ := cover (good N hn).1 i k hi hk
  exact ⟨c,d,(good M hm).2 c hc,(good N hn).2 d hd,
    fun eq => hcn (eq.symm ▸ hd),hk1,hk2⟩

end W25M
end

section
namespace W25S
open W25I W25Q W25M Finset
noncomputable section
def atLabel (u : ℕ → G) (l : List ℤ) (i : ℕ) : G :=
  ((0::l.map (W25I.eval u))[i]?).getD 0
def Hit (p : Pattern) (u : ℕ → G) (c : Cell) : Prop :=
  c.1<7 ∧ c.2.1<7 ∧ c.2.2<7 ∧ atLabel u p.1 c.1 = atLabel u p.2.1 c.2.1 + atLabel u p.2.2 c.2.2
structure Realised (p : Pattern) (u : ℕ → G) : Prop where
  inj : ∀ l ∈ [p.1,p.2.1,p.2.2], Set.InjOn (atLabel u l) ↑(range 7)
  sum : (p.1.map (W25I.eval u)).sum = (p.2.1.map (W25I.eval u)).sum + (p.2.2.map (W25I.eval u)).sum
  five : Many (fun c => regular c ∧ Hit p u c)
  stars : Good (Hit p u)
end
end W25S
end

section
namespace W25I
noncomputable section
open scoped Classical

def short : List Pattern := [
  ([-5,-4,1,2,4,5],[-5,-4,1,3,4,5],[-5,-4,-3,2,4,5]),
  ([-5,-4,1,4,5,99],[-5,-4,2,4,5,99],[-5,-4,3,4,5,99]),
  ([-4,-3,1,2,3,4],[-4,-3,-2,1,2,3],[-3,-1,1,2,3,4]),
  ([-4,-3,1,3,4,99],[-4,-3,-1,3,4,99],[-4,-3,1,2,3,99]),
  ([-4,-3,1,3,4,99],[-4,-3,1,2,3,99],[-4,-3,-1,3,4,99]),
  ([-4,1,2,3,4,99],[-4,-3,1,2,4,99],[-4,-2,1,3,4,99]),
  ([-4,1,2,3,4,99],[-4,-3,1,3,4,99],[-4,-3,1,3,4,99]),
  ([-3,-2,1,2,3,99],[-3,-2,-1,1,2,99],[-3,-2,-1,1,3,99])]

end
end W25I
end

section
/-! Relabelling of the table with the identity at index zero. -/
namespace W24KRows.Coord
open Finset W25S W25I
open scoped Classical
noncomputable section

theorem shape (p : Pattern) (hp : p ∈ short) :
    p.1.length = 6 ∧ p.2.1.length = 6 ∧ p.2.2.length = 6 := by
  have h : ∀ r ∈ short, r.1.length = 6 ∧ r.2.1.length = 6 ∧ r.2.2.length = 6 := by decide
  exact h p hp

theorem atIndex (u : ℕ → G) (l : List ℤ) (len : l.length = 6) :
    (Icc 1 6).image (atLabel u l) = values u l := by
  let t := l.map (W25I.eval u)
  have nt : t.length = 6 := by simp [t,len]
  have idx (i : ℕ) (hi : i < t.length) : atLabel u l (i+1) = t[i] := by
    change ((0::t)[i+1]?).getD 0 = t[i]
    simp [hi]
  ext a
  rw [mem_image,values,List.mem_toFinset]
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨lb,ub⟩ := mem_Icc.mp hi
    cases i with
    | zero => omega
    | succ i =>
      rw [idx i (by omega)]
      exact List.getElem_mem (l:=t) _
  intro ha
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp (show a ∈ t from ha)
  exact ⟨i+1,mem_Icc.mpr ⟨by omega,by omega⟩,(idx i hi).trans e⟩

theorem atLabels (u : ℕ → G) (l : List ℤ) (len : l.length = 6) {Y : Finset G}
    (eq : Y = values u l) (size : Y.card = 6) (nz : 0 ∉ Y) :
    (Icc 1 6).image (atLabel u l) = Y ∧ Set.InjOn (atLabel u l) ↑(range 7) ∧
      (l.map (W25I.eval u)).sum = ∑ y ∈ Y, y := by
  have img := (atIndex u l len).trans eq.symm
  refine ⟨img,?_,?_⟩
  · refine card_image_iff.mp ?_
    have e : range 7 = insert 0 (Icc 1 6) := by decide
    rw [card_range,e,image_insert,img,show atLabel u l 0 = 0 by rfl,card_insert_of_notMem nz,size]
  · let t := l.map (W25I.eval u)
    have h : t.toFinset.card = t.length := by
      change (values u l).card = (l.map (W25I.eval u)).length
      rw [← eq,size,List.length_map,len]
    have nd : t.Nodup := (Multiset.toFinset_card_eq_card_iff_nodup (m:=(t : Multiset G))).mp h
    rw [eq,values,List.sum_toFinset (fun a => a) nd]
    simp [t,Function.comp_def]

end
end W24KRows.Coord

namespace W24KRows
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
noncomputable section
variable {X K J V A B : N} {G : Finset F} {R S : F} {x p q : Pt}

def Classifies : Prop := ∀ {U D W : Finset W25I.G}, U.card=6 → D.card=6 → W.card=6 →
  0∉U → 0∉D → 0∉W → 5≤(U∩D).card → 5≤(U∩W).card → 5≤(D∩W.image (fun q => -q)).card →
  (∑ x ∈ U, x) = (∑ x ∈ D, x) + (∑ x ∈ W, x) →
  ∃ t ∈ W25I.short, ∃ u : ℕ → W25I.G, U = W25I.values u t.1 ∧
    D = W25I.values u t.2.1 ∧ W = W25I.values u t.2.2

def MatchRows (X K J V A : N) (p q : Pt) (a : Chart X K J V A p q) : Prop :=
  ∀ (f g h : ℕ → ℝ × ZMod 2), f 0=0 → g 0=0 → h 0=0 →
    (Icc 1 6).image f=(K \ A).image a.k → (Icc 1 6).image g=(J \ A).image a.l →
    (Icc 1 6).image h=V.image a.v →
    W25Q.Good (fun c => c.1<7 ∧ c.2.1<7 ∧ c.2.2<7 ∧ f c.1 = g c.2.1 + h c.2.2) ∧
    W25M.Many (fun c=> W25Q.regular c ∧ c.1<7 ∧ c.2.1<7 ∧ c.2.2<7 ∧ f c.1 = g c.2.1 + h c.2.2)


namespace SevenCase
variable (d : SevenCase X G R x S V A B)
include d

theorem realised_if (normal : Classifies)
    (matchall : ∀ {K J : N} {p q : Pt}, K ∈ S ∩ R → J ∈ S ∩ R → K ≠ J →
      p ∈ V → q ∈ V → p ≠ q → ∀ a : Chart X K J V A p q, MatchRows X K J V A p q a) :
    ∃ t ∈ W25I.short, ∃ u, W25S.Realised t u := by
  obtain ⟨K,hk,J,hj,ne⟩ := one_lt_card.mp (show 1 < (S∩R).card by rw [d.two]; decide)
  obtain ⟨p,hp,q,hq,hn⟩ := one_lt_card.mp (show 1 < V.card by rw [d.v6]; decide)
  obtain ⟨a⟩ := d.chart hk hj ne hp hq hn
  have u0 : 0 ∉ (K \ A).image a.k := by
    intro h
    obtain ⟨s,hs,e⟩ := mem_image.mp h
    exact (mem_sdiff.mp hs).2 ((a.kzero s (mem_sdiff.mp hs).1).mp e)
  have d0 : 0 ∉ (J \ A).image a.l := by
    intro h
    obtain ⟨s,hs,e⟩ := mem_image.mp h
    exact (mem_sdiff.mp hs).2 ((a.lzero s (mem_sdiff.mp hs).1).mp e)
  have w0 : 0 ∉ V.image a.v := by
    intro h
    obtain ⟨s,hs,e⟩ := mem_image.mp h
    exact a.vn s hs e
  obtain ⟨uk,dj,wv,sum⟩ := d.sums hk hj a
  obtain ⟨t,ht,u,tk,tj,tv⟩ := normal uk dj wv u0 d0 w0 (d.overlap_kj hk hj ne hp hq hn a)
    (d.overlap_kv hk hj ne a) (d.overlap_jv hk hj ne a) sum
  obtain ⟨sk,sj,sv⟩ := Coord.shape t ht
  obtain ⟨ik,ak,zk⟩ := Coord.atLabels _ _ sk tk uk u0
  obtain ⟨ij,aj,zj⟩ := Coord.atLabels _ _ sj tj dj d0
  obtain ⟨iv,av,zv⟩ := Coord.atLabels _ _ sv tv wv w0
  obtain ⟨stars,five⟩ := matchall hk hj ne hp hq hn a (W25S.atLabel u t.1)
    (W25S.atLabel u t.2.1) (W25S.atLabel u t.2.2) rfl rfl rfl ik ij iv
  refine ⟨t,ht,u,?_,?_,five,stars⟩
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl
    · exact ak
    · exact aj
    · exact av
  rw [zk,zj,zv]
  exact sum

end SevenCase
end
end W24KRows
end

section
namespace W25I
noncomputable section
open Finset
open scoped Classical

def j : G := (0,1)
def sym (T : Finset G) : Prop := ∀ a ∈ T, -a ∈ T
def bare (A : Finset G) : Prop := ∀ a ∈ A, -a ∉ A
def hit (n : ℕ) (A B : Finset G) : Prop := n ≤ (A ∩ B.image (fun q => -q)).card

variable {A B C D W T U : Finset G} {a b p q x y : G} {n : ℕ}

theorem j_neg : -j = j := by
  apply Prod.ext
  · exact neg_zero
  · change -(1 : ZMod 2) = 1
    decide

theorem only_j (nz : x ≠ 0) (eq : -x = x) : x = j := by
  obtain ⟨r,s⟩ := x
  have r0 : -r = r := congrArg Prod.fst eq
  have zr : r = 0 := by linarith
  subst r
  have s0 : s ≠ 0 := fun h => nz (by rw [h]; rfl)
  have : ∀ v : ZMod 2, v ≠ 0 → v = 1 := by decide
  rw [this _ s0]
  rfl

theorem core_data (C : Finset G) :
    ∃ T A : Finset G, sym T ∧ bare A ∧ Disjoint T A ∧ C = T ∪ A := by
  let T := C.filter fun a => -a ∈ C
  refine ⟨T,C \ T,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨c,d⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨d,by rwa [neg_neg]⟩
  · intro x hx hy
    obtain ⟨c,d⟩ := mem_sdiff.mp hx
    exact d (mem_filter.mpr ⟨c,(mem_sdiff.mp hy).1⟩)
  · exact disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h
  · exact (union_sdiff_of_subset (filter_subset ..)).symm

theorem hit.peel (h : hit n (T ∪ A) (T ∪ B)) (t : sym T) : hit (n-T.card) A B := by
  have sub : (T ∪ A) ∩ (T ∪ B).image (fun q => -q) ⊆ T ∪ (A ∩ B.image (fun q => -q)) := by
    intro z hz
    obtain ⟨za,zb⟩ := mem_inter.mp hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp zb
    rcases mem_union.mp za with h₁|h₁
    · exact mem_union_left _ h₁
    rcases mem_union.mp hw with h₂|h₂
    · exact mem_union_left _ (t _ h₂)
    exact mem_union_right _ (mem_inter.mpr ⟨h₁,mem_image_of_mem _ h₂⟩)
  unfold hit at *
  have e := (h.trans (card_le_card sub)).trans (card_union_le ..)
  omega

theorem hit.left (h : hit n (insert a A) B) : hit (n-1) A B := by
  have sub : insert a A ∩ B.image (fun q => -q) ⊆ insert a (A ∩ B.image (fun q => -q)) := by
    intro z hz
    obtain ⟨za,zb⟩ := mem_inter.mp hz
    rcases mem_insert.mp za with rfl|k
    · exact mem_insert_self ..
    exact mem_insert_of_mem (mem_inter.mpr ⟨k,zb⟩)
  unfold hit at *
  have e := (h.trans (card_le_card sub)).trans (card_insert_le ..)
  omega

theorem hit.right (h : hit n A (insert b B)) : hit (n-1) A B := by
  have sub : A ∩ (insert b B).image (fun q => -q) ⊆ insert (-b) (A ∩ B.image (fun q => -q)) := by
    intro z hz
    obtain ⟨za,zb⟩ := mem_inter.mp hz
    rw [image_insert] at zb
    rcases mem_insert.mp zb with rfl|k
    · exact mem_insert_self ..
    exact mem_insert_of_mem (mem_inter.mpr ⟨za,k⟩)
  unfold hit at *
  have e := (h.trans (card_le_card sub)).trans (card_insert_le ..)
  omega

theorem hit.some (h : hit n A B) (e : 0 < n) : ∃ x ∈ A, ∃ y ∈ B, x = -y := by
  obtain ⟨v,hv⟩ := card_pos.mp (e.trans_le h)
  obtain ⟨va,vb⟩ := mem_inter.mp hv
  obtain ⟨w,hw,eq⟩ := mem_image.mp vb
  exact ⟨v,va,w,hw,eq.symm⟩

theorem hit.void (h : hit n A A) (f : bare A) : n = 0 := by
  by_contra! hn
  obtain ⟨u,hu,v,hv,e⟩ := h.some (by omega)
  exact f v hv (e ▸ hu)

theorem hit.extra (h : hit 1 (insert x A) (insert y A)) (f : bare A) :
    x = -y ∨ -x ∈ A ∨ -y ∈ A := by
  obtain ⟨u,hu,v,hv,e⟩ := h.some (by decide)
  rcases mem_insert.mp hu with rfl|ha <;> rcases mem_insert.mp hv with rfl|hb
  · exact Or.inl e
  · exact Or.inr (Or.inl (by rwa [e,neg_neg]))
  · exact Or.inr (Or.inr (e ▸ ha))
  · exact (f _ hb (e ▸ ha)).elim

theorem hit.first (h : hit 1 (insert x A) A) (f : bare A) : -x ∈ A := by
  obtain ⟨u,hu,v,hv,e⟩ := h.some (by decide)
  rcases mem_insert.mp hu with rfl|ha
  · rwa [e,neg_neg]
  exact (f _ hv (e ▸ ha)).elim

theorem hit.last (h : hit 1 A (insert x A)) (f : bare A) : -x ∈ A := by
  obtain ⟨u,hu,v,hv,e⟩ := h.some (by decide)
  rcases mem_insert.mp hv with rfl|ha
  · exact e ▸ hu
  exact (f _ ha (e ▸ hu)).elim

end
end W25I
end

section
namespace W25I
noncomputable section
open Finset
open scoped Classical

variable {A B C D W T U : Finset G} {a b p q x y : G} {n : ℕ}

theorem sym.residual (h : sym T) (nz : (0 : G) ∉ T) (size : 1 < T.card) :
    ∃ a : G, ∃ S : Finset G, sym S ∧ 0 ∉ S ∧ T = insert a (insert (-a) S) ∧
      S.card = T.card - 2 ∧ (∑ z ∈ T, z) = ∑ z ∈ S, z := by
  have witness : ∃ a ∈ T, -a ≠ a := by
    by_contra! bad
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp size
    have xj := only_j (x:=x) (fun e => nz (e ▸ hx)) (bad _ hx)
    have yj := only_j (x:=y) (fun e => nz (e ▸ hy)) (bad _ hy)
    exact ne (xj.trans yj.symm)
  obtain ⟨b,hb,nb⟩ := witness
  have hn : -b ∈ T.erase b := mem_erase.mpr ⟨nb,h _ hb⟩
  refine ⟨b,(T.erase b).erase (-b),?_,?_,?_,?_,?_⟩
  · intro v hv
    obtain ⟨hnv,hv'⟩ := mem_erase.mp hv
    obtain ⟨hbv,vt⟩ := mem_erase.mp hv'
    exact mem_erase.mpr ⟨fun e => hbv (neg_injective e),
      mem_erase.mpr ⟨fun e => hnv (neg_eq_iff_eq_neg.mp e),h _ vt⟩⟩
  · exact notMem_mono ((erase_subset ..).trans (erase_subset ..)) nz
  · rw [insert_erase hn,insert_erase hb]
  · rw [card_erase_of_mem hn,card_erase_of_mem hb]; omega
  · rw [← sum_erase_add _ _ hb,← sum_erase_add _ _ hn]
    simp

theorem sym.one (h : sym T) (nz : (0 : G) ∉ T) (size : T.card = 1) :
    T = {j} ∧ (∑ z ∈ T, z) = j := by
  obtain ⟨x,rfl⟩ := card_eq_one.mp size
  have e := only_j (x := x) (fun e => nz (by rw [e]; exact mem_singleton_self _))
    (mem_singleton.mp (h x (mem_singleton_self _)))
  simp [e]

theorem sym.two (h : sym T) (nz : (0 : G) ∉ T) (size : T.card = 2) :
    ∃ a : G, T = {a,-a} ∧ (∑ z ∈ T, z) = 0 := by
  obtain ⟨a,S,_,_,eq,sz,sm⟩ := h.residual nz (by omega)
  have e : S = ∅ := card_eq_zero.mp (by omega)
  exact ⟨a,by rw [eq,e];rfl,by rw [sm,e,sum_empty]⟩

theorem sym.three (h : sym T) (nz : (0 : G) ∉ T) (size : T.card = 3) :
    ∃ a : G, T = {a,-a,j} ∧ (∑ z ∈ T, z) = j := by
  obtain ⟨a,S,s,n,eq,sz,sm⟩ := h.residual nz (by omega)
  obtain ⟨e,ss⟩ := s.one n (by omega)
  exact ⟨a,by rw [eq,e],sm.trans ss⟩

theorem sym.four (h : sym T) (nz : (0 : G) ∉ T) (size : T.card = 4) :
    ∃ a b : G, T = {a,-a,b,-b} ∧ (∑ z ∈ T, z) = 0 := by
  obtain ⟨a,S,s,n,eq,sz,sm⟩ := h.residual nz (by omega)
  obtain ⟨b,e,ss⟩ := s.two n (by omega)
  exact ⟨a,b,by rw [eq,e],sm.trans ss⟩

theorem sym.five (h : sym T) (nz : (0 : G) ∉ T) (size : T.card = 5) :
    ∃ a b : G, T = {a,-a,b,-b,j} := by
  obtain ⟨a,S,s,n,eq,sz,_⟩ := h.residual nz (by omega)
  obtain ⟨b,e,_⟩ := s.three n (by omega)
  exact ⟨a,b,by rw [eq,e]⟩

theorem pad (su : U.card = 6) (sd : D.card = 6) (h : 5 ≤ (U ∩ D).card) :
    ∃ p ∈ U, ∃ x : G, D = insert x (U.erase p) := by
  have e : ∃ p ∈ U, U.erase p ⊆ D := by
    by_cases g : (U \ D).Nonempty
    · obtain ⟨q,hq⟩ := g
      refine ⟨q,(mem_sdiff.mp hq).1,?_⟩
      intro t ht
      obtain ⟨tq,tu⟩ := mem_erase.mp ht
      have a := card_sdiff_add_card_inter U D
      have l : (U \ D).card ≤ 1 := by omega
      exact Classical.byContradiction fun nt => tq (card_le_one.mp l t (mem_sdiff.mpr ⟨tu,nt⟩) q hq)
    · obtain ⟨q,hq⟩ := card_pos.mp (show 0 < U.card by omega)
      refine ⟨q,hq,?_⟩
      intro t ht
      exact Classical.byContradiction fun nt => g ⟨t,mem_sdiff.mpr ⟨(mem_erase.mp ht).2,nt⟩⟩
  obtain ⟨p,hp,k⟩ := e
  have d : (D \ U.erase p).card = 1 := by
    rw [card_sdiff_of_subset k,card_erase_of_mem hp,su,sd]
  obtain ⟨x,hx⟩ := card_eq_one.mp d
  refine ⟨p,hp,x,?_⟩
  rw [← singleton_union,← hx,sdiff_union_of_subset k]

theorem insert_fresh (size : (insert x C).card = 6) (small : C.card ≤ 5) : x ∉ C := by
  intro hx
  rw [insert_eq_of_mem hx] at size
  omega

end
end W25I


namespace W25I
noncomputable section
open Finset
open scoped Classical

def Normal (U D W : Finset G) :=
  ∃ p ∈ short, ∃ u : ℕ → G, U = values u p.1 ∧ D = values u p.2.1 ∧ W = values u p.2.2

def put (a b c d e : G) : ℕ → G
  | 1 => a
  | 2 => b
  | 3 => c
  | 4 => d
  | 5 => e
  | _ => 0

theorem form4 (a b c d e : G) :
    Normal {-e,-d,a,b,d,e} {-e,-d,a,c,d,e} {-e,-d,-c,b,d,e} := by
  refine ⟨([-5,-4,1,2,4,5],[-5,-4,1,3,4,5],[-5,-4,-3,2,4,5]), by decide, put a b c d e, ?_, ?_, ?_⟩ <;>
    simp [values,eval,put]

theorem form7 (a b c d e : G) :
    Normal {-e,-d,a,d,e,j} {-e,-d,b,d,e,j} {-e,-d,c,d,e,j} := by
  refine ⟨([-5,-4,1,4,5,99],[-5,-4,2,4,5,99],[-5,-4,3,4,5,99]), by decide, put a b c d e, ?_, ?_, ?_⟩ <;>
    simp [values,eval,put,j]

theorem form15 (a b c d : G) :
    Normal {-d,-c,a,b,c,d} {-d,-c,-b,a,b,c} {-c,-a,a,b,c,d} := by
  refine ⟨([-4,-3,1,2,3,4],[-4,-3,-2,1,2,3],[-3,-1,1,2,3,4]), by decide, put a b c d 0, ?_, ?_, ?_⟩ <;>
    simp [values,eval,put]

theorem form25 (a b c d : G) :
    Normal {-d,-c,a,c,d,j} {-d,-c,-a,c,d,j} {-d,-c,a,b,c,j} := by
  refine ⟨([-4,-3,1,3,4,99],[-4,-3,-1,3,4,99],[-4,-3,1,2,3,99]), by decide, put a b c d 0, ?_, ?_, ?_⟩ <;>
    simp [values,eval,put,j]

theorem form27 (a b c d : G) :
    Normal {-d,-c,a,c,d,j} {-d,-c,a,b,c,j} {-d,-c,-a,c,d,j} := by
  refine ⟨([-4,-3,1,3,4,99],[-4,-3,1,2,3,99],[-4,-3,-1,3,4,99]), by decide, put a b c d 0, ?_, ?_, ?_⟩ <;>
    simp [values,eval,put,j]

theorem form34 (a b c d : G) :
    Normal {-d,a,b,c,d,j} {-d,-c,a,b,d,j} {-d,-b,a,c,d,j} := by
  refine ⟨([-4,1,2,3,4,99],[-4,-3,1,2,4,99],[-4,-2,1,3,4,99]), by decide, put a b c d 0, ?_, ?_, ?_⟩ <;>
    simp [values,eval,put,j]

theorem form36 (a b c d : G) :
    Normal {-d,a,b,c,d,j} {-d,-c,a,c,d,j} {-d,-c,a,c,d,j} := by
  refine ⟨([-4,1,2,3,4,99],[-4,-3,1,3,4,99],[-4,-3,1,3,4,99]), by decide, put a b c d 0, ?_, ?_, ?_⟩ <;>
    simp [values,eval,put,j]

theorem form41 (a b c : G) :
    Normal {-c,-b,a,b,c,j} {-c,-b,-a,a,b,j} {-c,-b,-a,a,c,j} := by
  refine ⟨([-3,-2,1,2,3,99],[-3,-2,-1,1,2,99],[-3,-2,-1,1,3,99]), by decide, put a b c 0 0, ?_, ?_, ?_⟩ <;>
    simp [values,eval,put,j]

end
end W25I
end

section
namespace W25I
noncomputable section
open Finset
open scoped Classical

variable {A B C D W T U : Finset G} {a b p q x y : G} {n : ℕ}

theorem Normal.move {L M N : Finset G} (h : Normal L M N)
    (s : U = L) (t : D = M) (v : W = N) : Normal U D W := by
  rwa [s,t,v]

theorem same (sc : C.card = 5) (nz : (0:G) ∉ C) (hp : p ∉ C)
    (hd : hit 5 (insert x C) (insert y C)) (hs : p = x + y + ∑ z ∈ C, z) :
    Normal (insert p C) (insert x C) (insert y C) := by
  obtain ⟨T,A,sy,ba,ds,rfl⟩ := core_data C
  rw [card_union_of_disjoint ds] at sc
  rw [← union_insert,← union_insert] at hd
  rw [sum_union ds] at hs
  have nt := notMem_mono subset_union_left nz
  have h := hd.peel sy
  have lower := h.left.right.void ba
  have modes : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
  rcases modes with a0|a1|a2
  · obtain ⟨a,b,e⟩ := sy.five nt (by omega)
    rw [card_eq_zero.mp a0,union_empty,e]
    apply (form7 p x y a b).move <;> ext <;> simp [or_assoc,or_left_comm,or_comm]
  · have m : hit 1 (insert x A) (insert y A) := by
      rwa [show 5-T.card = 1 by omega] at h
    obtain ⟨a,b,e,s⟩ := sy.four nt (by omega)
    obtain ⟨c,rfl⟩ := card_eq_one.mp a1
    rw [s,sum_singleton,zero_add] at hs
    rw [e]
    have opt := m.extra ba
    simp only [mem_singleton,neg_eq_iff_eq_neg] at opt
    rcases opt with xy|xc|yc
    · rw [xy,neg_add_cancel,zero_add] at hs
      rw [hs,xy]
      apply (form4 c c (-y) a b).move <;> ext <;> simp [or_assoc,or_left_comm,or_comm]
    · rw [xc] at hs
      have ey : p = y := hs.trans (by abel)
      rw [ey,xc]
      apply (form4 c y (-c) a b).move <;> ext <;> simp [or_assoc,or_left_comm,or_comm]
    · rw [yc] at hs
      have ex : p = x := hs.trans (by abel)
      rw [ex,yc]
      apply (form4 x c c a b).move <;> ext <;> simp [or_assoc,or_left_comm,or_comm]
  · have m : hit 2 (insert x A) (insert y A) := by
      rwa [show 5-T.card = 2 by omega] at h
    obtain ⟨a,e,s⟩ := sy.three nt (by omega)
    obtain ⟨c,d,cd,rfl⟩ := card_eq_two.mp a2
    have mx : -x ∈ ({c,d} : Finset G) := hit.first m.right ba
    have my : -y ∈ ({c,d} : Finset G) := hit.last m.left ba
    rw [s,sum_pair cd] at hs
    rw [e]
    have pj : p ≠ j := fun eq => hp (mem_union_left _ (by rw [eq,e];simp))
    simp only [mem_insert,mem_singleton,neg_eq_iff_eq_neg] at mx my
    rcases mx with xc|xd <;> rcases my with yc|yd
    · rw [xc,yc]
      apply (form36 d p c a).move <;> ext <;> simp [or_assoc,or_left_comm,or_comm]
    · rw [xc,yd] at hs
      exact (pj (hs.trans (by abel))).elim
    · rw [xd,yc] at hs
      exact (pj (hs.trans (by abel))).elim
    · rw [xd,yd]
      apply (form36 c p d a).move <;> ext <;> simp [or_assoc,or_left_comm,or_comm]

theorem bare.no_j (h : bare A) : j ∉ A := by
  intro hj
  exact h _ hj (by rwa [j_neg])

theorem tiny {c : G} (m : hit 2 ({q,x,c} : Finset G) {p,y,c}) (s : sym T)
    (nt : 0 ∉ T) (st : T.card = 3) (ba : bare {c})
    (xj : x ≠ j) (yj : y ≠ j) (pq : p ≠ q) (hs : x + y + (j+c) = 0) :
    Normal (insert p (insert q (T ∪ {c}))) (insert q (insert x (T ∪ {c})))
      (insert p (insert y (T ∪ {c}))) := by
  obtain ⟨a,e,_⟩ := s.three nt st
  have xy : x ≠ -y := by
    intro v
    rw [v,neg_add_cancel,zero_add] at hs
    exact ba.no_j (mem_singleton.mpr ((eq_neg_of_add_eq_zero_right hs).trans j_neg).symm)
  have xc : x ≠ -c := by
    intro v
    rw [v] at hs
    have h : y+j = 0 := by rw [← hs];abel
    exact yj ((eq_neg_of_add_eq_zero_left h).trans j_neg)
  have cy : c ≠ -y := by
    intro v
    rw [v] at hs
    have h : x+j = 0 := by rw [← hs];abel
    exact xj ((eq_neg_of_add_eq_zero_left h).trans j_neg)
  have cc : c ≠ -c := fun eq => ba _ (mem_singleton_self _) (mem_singleton.mpr eq.symm)
  have blocked : ∀ u ∈ ({x,c} : Finset G), ∀ v ∈ ({y,c} : Finset G), u ≠ -v := by
    intro u hu v hv
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with h|h <;> rcases hv with k|k <;> rw [h,k] <;> assumption
  have hp : p = -x ∨ p = -c := by
    obtain ⟨u,hu,v,hv,o⟩ := m.left.some (by decide)
    rcases mem_insert.mp hv with vp|vr
    · have pu : p = -u := by rw [o,vp,neg_neg]
      rw [pu]
      simp only [mem_insert,mem_singleton] at hu
      exact hu.imp (congrArg Neg.neg) (congrArg Neg.neg)
    exact (blocked _ hu _ vr o).elim
  have hq : q = -y ∨ q = -c := by
    obtain ⟨u,hu,v,hv,o⟩ := m.right.some (by decide)
    rcases mem_insert.mp hu with uq|ur
    · rw [← uq,o]
      simp only [mem_insert,mem_singleton] at hv
      exact hv.imp (congrArg Neg.neg) (congrArg Neg.neg)
    exact (blocked _ ur _ hv o).elim
  rw [e]
  rcases hp with px|pc <;> rcases hq with qy|qc
  · rw [px,qy]
    apply (form34 c (-y) (-x) a).move <;> ext <;> simp [or_assoc,or_left_comm,or_comm]
  · rw [px,qc]
    apply (form25 (-x) y a (-c)).move <;> ext <;> simp [or_assoc,or_left_comm,or_comm]
  · rw [pc,qy]
    apply (form27 (-y) x a (-c)).move <;> ext <;> simp [or_assoc,or_left_comm,or_comm]
  · exact (pq (pc.trans qc.symm)).elim

theorem middle (m : hit 3 (insert q (insert x A)) (insert p (insert y A)))
    (s : sym T) (nt : 0 ∉ T) (st : T.card = 2)
    (sa : A.card = 2) (ba : bare A) (qx : q ≠ x) (py : p ≠ y)
    (hs : x+y+(∑ z ∈ A,z) = 0) :
    Normal (insert p (insert q (T ∪ A))) (insert q (insert x (T ∪ A)))
      (insert p (insert y (T ∪ A))) := by
  obtain ⟨a,e,_⟩ := s.two nt st
  have shape : A = {-x,-y} := by
    have u : x = -y ∨ -x ∈ A ∨ -y ∈ A := hit.extra m.left.right ba
    obtain ⟨c,d,cd,rfl⟩ := card_eq_two.mp sa
    rw [sum_pair cd] at hs
    simp only [mem_insert,mem_singleton] at u
    rcases u with xy|(xc|xd)|(yc|yd)
    · rw [xy,neg_add_cancel,zero_add] at hs
      exact (ba d (by simp) (by rw [← eq_neg_of_add_eq_zero_left hs];simp)).elim
    · rw [← xc] at hs
      have t : d + y = 0 := by rw [← hs];abel
      rw [xc,← eq_neg_of_add_eq_zero_left t]
    · rw [← xd] at hs
      have t : c + y = 0 := by rw [← hs];abel
      rw [xd,← eq_neg_of_add_eq_zero_left t,pair_comm]
    · rw [← yc] at hs
      have t : d + x = 0 := by rw [← hs];abel
      rw [yc,← eq_neg_of_add_eq_zero_left t,pair_comm]
    · rw [← yd] at hs
      have t : c + x = 0 := by rw [← hs];abel
      rw [yd,← eq_neg_of_add_eq_zero_left t]
  rw [insert_comm q x,insert_comm p y] at m
  have o : q = -p ∨ -q ∈ A ∨ -p ∈ A := hit.extra m.left.right ba
  rw [shape] at o
  rw [e,shape]
  simp only [mem_insert,mem_singleton,neg_inj] at o
  rcases o with qp|(qe|qy)|(px|pe)
  · rw [qp]
    apply (form15 (-y) (-x) a p).move <;> ext <;> simp [or_assoc,or_left_comm,or_comm]
  · exact (qx qe).elim
  · rw [qy]
    apply (form4 (-x) p x a y).move <;> ext <;> simp [or_assoc,or_left_comm,or_comm]
  · rw [px]
    apply (form4 q (-y) (-y) a x).move <;> ext <;> simp [or_assoc,or_left_comm,or_comm]
  · exact (py pe).elim

end
end W25I
end

section
namespace W25I
noncomputable section
open Finset
open scoped Classical
variable {A B C D W T U : Finset G} {a b p q x y : G} {n : ℕ}

theorem large (m : hit 4 (insert q (insert x A)) (insert p (insert y A)))
    (s : sym T) (nt : 0 ∉ T) (st : T.card = 1) (sa : A.card = 3)
    (ba : bare A) (qx : q ≠ x) (py : p ≠ y) (pq : p ≠ q)
    (hs : x+y+(j+∑ z ∈ A,z) = 0) :
    Normal (insert p (insert q (T ∪ A))) (insert q (insert x (T ∪ A)))
      (insert p (insert y (T ∪ A))) := by
  obtain ⟨e,_⟩ := s.one nt st
  have xa : -x ∈ A := hit.first m.left.right.right ba
  have ya : -y ∈ A := hit.last m.right.left.left ba
  rw [insert_comm q x,insert_comm p y] at m
  have qa : -q ∈ A := hit.first m.left.right.right ba
  have pa : -p ∈ A := hit.last m.right.left.left ba
  have xy : x = y := by
    by_contra ne
    have ym : -y ∈ A.erase (-x) := mem_erase.mpr ⟨fun h => ne (neg_injective h.symm),ya⟩
    have one : ((A.erase (-x)).erase (-y)).card = 1 := by
      rw [card_erase_of_mem ym,card_erase_of_mem xa,sa]
    obtain ⟨z,hz⟩ := card_eq_one.mp one
    have za : z ∈ A :=
      ((erase_subset _ _).trans (erase_subset _ _)) (show z ∈ (A.erase (-x)).erase (-y) by rw [hz];simp)
    rw [← sum_erase_add _ _ xa,← sum_erase_add _ _ ym,hz,sum_singleton] at hs
    have t : z+j = 0 := by rw [← hs];abel
    exact ba.no_j (((eq_neg_of_add_eq_zero_left t).trans j_neg) ▸ za)
  have shape : A = {-x,-p,-q} := by
    have sub : ({-x,-p,-q} : Finset G) ⊆ A := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl <;> assumption
    rw [← xy] at py
    have n : ({-x,-p,-q} : Finset G).card = 3 :=
      card_eq_three.mpr ⟨-x,-p,-q,fun h => py (neg_injective h.symm),
        fun h => qx (neg_injective h.symm),fun h => pq (neg_injective h),rfl⟩
    exact (eq_of_subset_of_card_le sub (by omega)).symm
  rw [e,shape,← xy]
  apply (form41 (-x) q p).move <;> ext <;> simp [or_assoc,or_left_comm,or_comm]

theorem different (sc : C.card = 4) (nz : (0:G) ∉ C)
    (xc : x ∉ C) (yc : y ∉ C) (qx : q ≠ x) (py : p ≠ y) (pq : p ≠ q)
    (hd : hit 5 (insert q (insert x C)) (insert p (insert y C)))
    (hs : x + y + (∑ z ∈ C,z) = 0) :
    Normal (insert p (insert q C)) (insert q (insert x C)) (insert p (insert y C)) := by
  obtain ⟨T,A,sy,ba,ds,rfl⟩ := core_data C
  rw [card_union_of_disjoint ds] at sc
  simp only [← union_insert] at hd
  rw [sum_union ds] at hs
  have nt := notMem_mono subset_union_left nz
  have h := hd.peel sy
  have lower := h.left.left.right.right.void ba
  have modes : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 ∨ A.card = 3 := by omega
  rcases modes with a0|a1|a2|a3
  · obtain ⟨a,b,e,s⟩ := sy.four nt (by omega)
    rw [s,card_eq_zero.mp a0,sum_empty,zero_add,add_zero] at hs
    have yx := eq_neg_of_add_eq_zero_right hs
    rw [card_eq_zero.mp a0,union_empty,e,yx]
    apply (form4 q p x a b).move <;> ext <;> simp [or_assoc,or_left_comm,or_comm]
  · have st : T.card = 3 := by omega
    obtain ⟨a,e,s⟩ := sy.three nt st
    obtain ⟨c,rfl⟩ := card_eq_one.mp a1
    rw [s,sum_singleton] at hs
    rw [st] at h
    exact tiny h sy nt st ba
      (fun v => xc (mem_union_left _ (by rw [v,e];simp)))
      (fun v => yc (mem_union_left _ (by rw [v,e];simp))) pq hs
  · have st : T.card = 2 := by omega
    obtain ⟨_,_,s⟩ := sy.two nt st
    rw [s,zero_add] at hs
    rw [st] at h
    exact middle h sy nt st a2 ba qx py hs
  · have st : T.card = 1 := by omega
    rw [(sy.one nt st).2] at hs
    rw [st] at h
    exact large h sy nt st a3 ba qx py pq hs

theorem same_eval (sz : C.card = 5) (hp : p ∉ C) (nz : (0:G) ∉ C)
    (rd : (insert x C).card = 6) (rw' : (insert y C).card = 6)
    (h : hit 5 (insert x C) (insert y C))
    (hs : (∑ z ∈ insert p C,z) = (∑ z ∈ insert x C,z) + (∑ z ∈ insert y C,z)) :
    Normal (insert p C) (insert x C) (insert y C) := by
  rw [sum_insert hp,sum_insert (insert_fresh rd sz.le),sum_insert (insert_fresh rw' sz.le)] at hs
  apply same sz nz hp h
  calc
    p = (x+(∑ z ∈ C,z)+(y+(∑ z ∈ C,z)))-(∑ z ∈ C,z) := by rw [← hs,add_sub_cancel_right]
    _ = _ := by abel

theorem different_eval (sz : C.card = 4) (hp : p ∉ C) (hq : q ∉ C) (pq : p ≠ q)
    (nz : (0:G) ∉ C) (rd : (insert x (insert q C)).card = 6) (rw' : (insert y (insert p C)).card = 6)
    (h : hit 5 (insert x (insert q C)) (insert y (insert p C)))
    (hs : (∑ z ∈ insert p (insert q C),z) =
           (∑ z ∈ insert x (insert q C),z) + (∑ z ∈ insert y (insert p C),z)) :
    Normal (insert p (insert q C)) (insert x (insert q C)) (insert y (insert p C)) := by
  have fx := insert_fresh rd (by rw [card_insert_of_notMem hq,sz])
  have fy := insert_fresh rw' (by rw [card_insert_of_notMem hp,sz])
  have np : p ∉ insert q C := by simp [pq,hp]
  rw [sum_insert np,sum_insert fx,sum_insert fy,sum_insert hq,sum_insert hp] at hs
  rw [insert_comm x q,insert_comm y p] at h ⊢
  apply different sz nz (fun k => fx (mem_insert_of_mem k)) (fun k => fy (mem_insert_of_mem k))
    (fun k => fx (mem_insert.mpr (Or.inl k.symm))) (fun k => fy (mem_insert.mpr (Or.inl k.symm))) pq h
  calc
    _ = (x+(q+(∑ z ∈ C,z)) + (y+(p+(∑ z ∈ C,z)))) - (p+(q+(∑ z ∈ C,z))) := by abel
    _ = 0 := by rw [hs,sub_self]

theorem normal_sum {U D W : Finset G} (hU : U.card = 6) (hD : D.card = 6) (hW : W.card = 6)
    (u0 : 0 ∉ U) (_d0 : 0 ∉ D) (_w0 : 0 ∉ W) (ud : 5 ≤ (U ∩ D).card) (uw : 5 ≤ (U ∩ W).card)
    (dw : 5 ≤ (D ∩ W.image (fun q => -q)).card)
    (hsum : (∑ x ∈ U, x) = (∑ x ∈ D, x) + (∑ x ∈ W, x)) :
    ∃ p ∈ short, ∃ u : ℕ → G, U = values u p.1 ∧ D = values u p.2.1 ∧ W = values u p.2.2 := by
  obtain ⟨p,hp,x,ed⟩ := pad hU hD ud
  obtain ⟨q,hq,y,ew⟩ := pad hU hW uw
  change hit 5 D W at dw
  change Normal U D W
  by_cases e : p = q
  · subst q
    let C := U.erase p
    have ue : U = insert p C := (insert_erase hp).symm
    have ds : D = insert x C := ed
    have ws : W = insert y C := ew
    rw [ue,ds,ws] at hsum ⊢
    rw [ds] at hD
    rw [ws] at hW
    rw [ds,ws] at dw
    exact same_eval (by unfold C;rw [card_erase_of_mem hp,hU]) (notMem_erase _ _)
      (notMem_mono (erase_subset ..) u0) hD hW dw hsum
  · let C := (U.erase p).erase q
    have qm : q ∈ U.erase p := mem_erase.mpr ⟨Ne.symm e,hq⟩
    have pm : p ∈ U.erase q := mem_erase.mpr ⟨e,hp⟩
    have ep : U.erase p = insert q C := (insert_erase qm).symm
    have eq : U.erase q = insert p C := by unfold C; rw [erase_right_comm,insert_erase pm]
    have ue : U = insert p (insert q C) := by rw [← ep,insert_erase hp]
    have ds : D = insert x (insert q C) := by rw [ed,ep]
    have ws : W = insert y (insert p C) := by rw [ew,eq]
    rw [ue,ds,ws] at hsum ⊢
    rw [ds] at hD
    rw [ws] at hW
    rw [ds,ws] at dw
    exact different_eval (by unfold C;rw [card_erase_of_mem qm,card_erase_of_mem hp,hU])
      (notMem_mono (erase_subset ..) (notMem_erase _ _)) (notMem_erase _ _) e
      (notMem_mono ((erase_subset ..).trans (erase_subset ..)) u0) hD hW dw hsum


end
end W25I
end

section
namespace W24KRows
noncomputable section
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
namespace SevenCase
variable {X K J V A B D D' m n t : N} {R S T T' : F} {G : Finset F}
  {x y z p q : Pt}

abbrev Values := ℝ × ZMod 2

def ptOn (D m : N) : Pt :=
  if g : (D ∩ m).Nonempty then g.choose else 0

theorem ptOn_mem (one : (D∩m).card = 1) : ptOn D m ∈ D ∩ m := by
  have h := card_pos.mp (show 0 < (D∩m).card by omega)
  rw [ptOn,dif_pos h]
  exact h.choose_spec

theorem ptOn_eq (one : (D∩m).card = 1) (yD : y ∈ D) (ym : y ∈ m) : ptOn D m = y :=
  card_le_one.mp one.le _ (ptOn_mem one) _ (mem_inter.mpr ⟨yD,ym⟩)

theorem mark_unique (one : Matches T D) (hm : m ∈ T) (hn : n ∈ T)
    (yD : y ∈ D) (ym : y ∈ m) (yn : y ∈ n) : m = n := by
  have eq : T.image (ptOn D) = D := by
    refine Subset.antisymm ?_ ?_
    · intro u hu
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hu
      exact (mem_inter.mp (ptOn_mem (one.2.2 k hk))).1
    intro u hu
    obtain ⟨k,hk,uk⟩ := mem_biUnion.mp (one.1 hu)
    exact mem_image.mpr ⟨k,hk,ptOn_eq (one.2.2 _ hk) hu uk⟩
  have hi := card_image_iff.mp (show (T.image (ptOn D)).card = T.card by rw [eq,one.2.1])
  exact hi hm hn ((ptOn_eq (one.2.2 _ hm) yD ym).trans (ptOn_eq (one.2.2 _ hn) yD yn).symm)

theorem cov_diff (hy : y ∈ X) (cy : Cov X y T) (cz : Cov X z T')
    (eq : T = T') : y = z := by
  by_contra ne
  have w : y ∈ U T' := cz.2.2.symm ▸ mem_erase.mpr ⟨ne,hy⟩
  rw [← eq,cy.2.2] at w
  exact (notMem_erase y X) w

def indexOf (f : ℕ → Values) (z : Values) : ℕ :=
  if h : ∃ i ∈ Icc 1 6, f i = z then h.choose else 0

structure Axis (D A : N) (u : Pt → Values) (f : ℕ → Values) : Prop where
  inj : Set.InjOn u ↑D
  zero : ∀ p ∈ D, u p = 0 ↔ p ∈ A
  start : f 0 = 0
  vals : (Icc 1 6).image f = (D \ A).image u

variable {f g h : ℕ → Values} {u : Pt → Values}

theorem Axis.num (a : Axis D A u f) (hy : y ∈ D) :
    let i := indexOf f (u y)
    i < 7 ∧ f i = u y ∧ (i = 0 ↔ y ∈ A) := by
  dsimp only [indexOf]
  split
  next hn =>
    have hh := hn.choose_spec
    obtain ⟨p,hp,eq⟩ := mem_image.mp (a.vals ▸ mem_image.mpr
      ⟨hn.choose,hh.1,hh.2⟩ : u y ∈ (D \ A).image u)
    have yn : y ∉ A := a.inj (mem_sdiff.mp hp).1 hy eq ▸ (mem_sdiff.mp hp).2
    have := mem_Icc.mp hh.1
    exact ⟨by omega,hh.2,iff_of_false (by omega) yn⟩
  next hn =>
    have yA : y ∈ A := by
      by_contra yA
      have ht : u y ∈ (D \ A).image u := mem_image_of_mem _ (mem_sdiff.mpr ⟨hy,yA⟩)
      rw [← a.vals] at ht
      exact hn (mem_image.mp ht)
    exact ⟨by decide,a.start.trans ((a.zero y hy).mpr yA).symm,iff_of_true rfl yA⟩

theorem Axis.injnum (a : Axis D A u f) (hy : y ∈ D) (hz : z ∈ D)
    (eq : indexOf f (u y) = indexOf f (u z)) : y = z :=
  a.inj hy hz ((a.num hy).2.1.symm.trans ((congrArg f eq).trans (a.num hz).2.1))

theorem Axis.all (a : Axis D A u f) (size : D.card = 7) :
    D.image (fun y => indexOf f (u y)) = range 7 := by
  refine eq_of_subset_of_card_le (fun i hi => ?_) ?_
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (a.num hy).1
  rw [card_range,card_image_of_injOn (fun _ hy _ hz eq => a.injnum hy hz eq),size]

theorem Axis.pos (a : Axis D A u f) (size : (D \ A).card = 6) :
    (D \ A).image (fun y => indexOf f (u y)) = Icc 1 6 := by
  refine eq_of_subset_of_card_le (fun i hi => ?_) ?_
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    obtain ⟨yd,ya⟩ := mem_sdiff.mp hy
    have := (a.num yd).1
    have := ((a.num yd).2.2.not).mpr ya
    exact mem_Icc.mpr (by omega)
  rw [card_image_of_injOn (fun _ hy _ hz eq =>
    a.injnum (mem_sdiff.mp hy).1 (mem_sdiff.mp hz).1 eq),size]
  decide

theorem image_marks {α : Type} [DecidableEq α] {r : Pt → α} {j : N → α}
    (one : Matches T D') (sub : D' ⊆ D)
    (val : ∀ m ∈ T, ∀ p ∈ D, p ∈ m → j m = r p) :
    T.image j = D'.image r := by
  ext a
  rw [mem_image,mem_image]
  constructor
  · rintro ⟨l,hl,rfl⟩
    obtain ⟨k,kl⟩ := card_pos.mp ((show 0 < 1 by decide).trans_eq (one.2.2 l hl).symm)
    obtain ⟨kd,km⟩ := mem_inter.mp kl
    exact ⟨k,kd,(val l hl _ (sub kd) km).symm⟩
  rintro ⟨p,hp,rfl⟩
  obtain ⟨l,hl,pl⟩ := mem_biUnion.mp (one.1 hp)
  exact ⟨l,hl,val l hl _ (sub hp) pl⟩


end SevenCase
end
end W24KRows


namespace W24KRows
noncomputable section
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
namespace SevenCase
variable {X K J V A B D D' m n t : N} {R S T T' : F} {G : Finset F}
  {x y z p q : Pt}

structure Slot (X K J V A : N) (p q : Pt) (m : N) : Prop where
  line : L X m
  onK : (K ∩ m).card = 1
  mj : (J ∩ m).card = 1
  va : (V ∩ m).card = 1 ∨ (Disjoint m V ∧ Disjoint m A ∧ aligned X A p q m)
  am : A ≠ m

theorem same_line {u v : Pt} (hl : L X m) (ht : L X t) (ne : u ≠ v)
    (um : u ∈ m) (vm : v ∈ m) (ut : u ∈ t) (vt : v ∈ t) : m = t := by
  by_contra diff
  exact ne (card_le_one.mp (hl.meet ht diff) _
    (mem_inter.mpr ⟨um,ut⟩) _ (mem_inter.mpr ⟨vm,vt⟩))

theorem erase_sub_match {l : N} (cy : Cov X y T) (lt : l ∈ T) (hd : D ⊆ X)
    (miss : y ∉ D) (no : Disjoint l D) (sub : D ⊆ D') (line : L X D')
    (notin : D' ∉ T) (size : D.card = 6) : Matches (T.erase l) D := by
  refine match_of_cover ?_ (by rw [card_erase_of_mem lt,cy.1,size]) ?_
  · intro u hu
    have hh : u ∈ U T := cy.2.2.symm ▸ mem_erase.mpr ⟨fun e => miss (e ▸ hu),hd hu⟩
    obtain ⟨m,hm,um⟩ := mem_biUnion.mp hh
    exact memU (mem_erase.mpr ⟨fun e => disjoint_right.mp no hu (e ▸ um),hm⟩) um
  intro m hm
  have inT := mem_of_mem_erase hm
  exact (card_le_card (inter_subset_inter_right sub)).trans
    (line.meet (cy.2.1 _ inT) (fun e => notin (e.symm ▸ inT)))

variable (d : SevenCase X G R x S V A B)
include d

theorem pair_shape (hk : K ∈ S ∩ R) (hj : J ∈ S ∩ R) (ne : K ≠ J) :
    S ∩ R = {K,J} ∧ K.card = 7 ∧ J.card = 7 ∧ Disjoint K J := by
  have eq : S ∩ R = {K,J} := (eq_of_subset_of_card_le
    (insert_subset hk (singleton_subset_iff.mpr hj)) (by rw [d.two,card_pair ne])).symm
  have size : (K ∪ J).card = 14 := by
    have t := d.full
    rw [eq,U,biUnion_insert,singleton_biUnion] at t
    exact t
  have a := d.cap _ (d.line (mem_inter.mp hk).2)
  have b := d.cap _ (d.line (mem_inter.mp hj).2)
  have n := card_union_add_card_inter K J
  exact ⟨eq,by omega,by omega,disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))⟩

theorem inB : grid (S∩R) x B = B := by
  rw [grid,sdiff_eq_self_of_disjoint d.db,erase_eq_of_notMem d.xb]

theorem available {D : N} (hd : D ∈ R \ S) (dv : D ≠ V)
    (hy : y ∈ grid (S∩R) x D) : ∃ T, Cov X y T :=
  d.own_cov (mem_sdiff.mp hd).1 ((d.private_eq d.v d.xv hd dv).symm ▸ hy)

theorem not_row {D : N} (hd : D ∈ R \ S) (hy : y ∈ grid (S∩R) x D)
    (ct : Cov X y T) (mt : m ∈ T) (am : A ≠ m) : m ∉ R := by
  intro mr
  obtain ⟨yd,ym,yx⟩ := mem_grid.mp hy
  have cov := d.cond.2.2 y (memU (mem_sdiff.mp hd).1 yd) ym yx.symm T ct
  have sz := (cov.2.2 _ (mem_inter.mpr ⟨mt,mr⟩)).1
  rw [d.eq,mem_insert,mem_insert,mem_insert] at mr
  rcases mr with rfl | eq | rfl | m'
  · rw [d.b5] at sz; contradiction
  · exact am eq.symm
  · rw [d.v6] at sz; contradiction
  · exact disjoint_left.mp cov.1 mt m'

theorem full_axes (hk : K ∈ S ∩ R) (hj : J ∈ S ∩ R) (ne : K ≠ J)
    (hy : y ∈ grid (S∩R) x A) (ct : Cov X y T) : Matches T K ∧ Matches T J := by
  obtain ⟨_,ks,js,_⟩ := d.pair_shape hk hj ne
  obtain ⟨ya,yd,yx⟩ := mem_grid.mp hy
  have hit := (d.cond.2.2 y (memU (mem_sdiff.mp d.a).1 ya) yd yx.symm T ct).2.1
  have full {D} (hd : D ∈ S ∩ R) (sz : D.card = 7) : Matches T D := by
    refine ⟨?_,ct.1.trans sz.symm,fun l h => hit l h _ hd⟩
    intro t ht
    rw [ct.2.2]
    exact mem_erase.mpr ⟨fun e => yd (memU hd (e ▸ ht)),(d.line (mem_inter.mp hd).2).sub ht⟩
  exact ⟨full hk ks,full hj js⟩

theorem spare_match (hp : p ∈ V) (hq : q ∈ V) (hn : p ≠ q)
    (hy : y ∈ grid (S∩R) x A) (ct : Cov X y T) :
    ∃ l ∈ T, aligned X A p q l ∧ Disjoint l V ∧ Disjoint l A ∧
      Matches (T.erase l) V ∧ Matches (T.erase l) (A.erase y) := by
  obtain ⟨m,hm,_,T',ct',mt⟩ := d.pick hp hq hn hy
  have ya := (mem_grid.mp hy).1
  have ar := (mem_sdiff.mp d.a).1
  have vr := (mem_sdiff.mp d.v).1
  have yx := (d.line ar).sub ya
  have same := supports_eq d.gc yx ct ct'
  rw [← same] at mt
  obtain ⟨_,ma,mv,al,_⟩ := (mem_filter.mp hm).2
  have nv : V ∉ T := (d.cond.1 V vr d.xv).2.2 y (memU ar ya) T ct
  refine ⟨m,mt,al,mv,ma,?_,?_⟩
  · exact erase_sub_match ct mt (d.line vr).sub (disjoint_left.mp d.da ya) mv
      Subset.rfl (d.line vr) nv d.v6
  · exact erase_sub_match ct mt ((erase_subset _ _).trans (d.line ar).sub)
      (notMem_erase _ _) (ma.mono_right (erase_subset _ _)) (erase_subset _ _) (d.line ar)
      (fun e => ct.avoid e ya) (by rw [card_erase_of_mem ya,d.size])

theorem slotsA (hk : K ∈ S ∩ R) (hj : J ∈ S ∩ R) (ne : K ≠ J)
    (hp : p ∈ V) (hq : q ∈ V) (hn : p ≠ q)
    (hy : y ∈ grid (S∩R) x A) (ct : Cov X y T) (mt : m ∈ T) :
    Slot X K J V A p q m := by
  obtain ⟨a,b⟩ := d.full_axes hk hj ne hy ct
  obtain ⟨l,hl,al,lv,la,r,_⟩ := d.spare_match hp hq hn hy ct
  refine ⟨ct.2.1 _ mt,a.2.2 _ mt,b.2.2 _ mt,?_,fun e => ct.avoid (e.symm ▸ mt) (mem_grid.mp hy).1⟩
  by_cases eq : m = l
  · exact Or.inr (eq.symm ▸ show Disjoint l V ∧ Disjoint l A ∧ aligned X A p q l from ⟨lv,la,al⟩)
  exact Or.inl (r.2.2 _ (mem_erase.mpr ⟨eq,mt⟩))

theorem slotsB (hk : K ∈ S ∩ R) (hj : J ∈ S ∩ R)
    (hy : y ∈ B) (ct : Cov X y T) (mt : m ∈ T.erase A) :
    Slot X K J V A p q m := by
  obtain ⟨mv,_⟩ := d.triple hy ct
  have ym := memU (mem_sdiff.mp d.b).1 hy
  have hit := (d.cond.2.2 _ ym (disjoint_left.mp d.db hy) (fun e => d.xb (e.symm ▸ hy)) _ ct).2.1
    _ (mem_of_mem_erase mt)
  exact ⟨ct.2.1 _ (mem_of_mem_erase mt),hit _ hk,hit _ hj,Or.inl (mv.2.2 _ mt),
    (mem_erase.mp mt).1.symm⟩

theorem shareA (hy : y ∈ grid (S∩R) x A) (ct : Cov X y T)
    (hz : z ∈ grid (S∩R) x A) (ct' : Cov X z T') (yz : y ≠ z)
    (mt : m ∈ T) (mt' : m ∈ T') : ∃ u ∈ grid (S∩R) x A, u ∈ m := by
  have no := d.not_row d.a hy ct mt (fun e => ct.avoid (e.symm ▸ mt) (mem_grid.mp hy).1)
  have h := (d.shared_AA d.v d.xv d.a d.av hy hz yz ct ct' (mem_inter.mpr ⟨mt,mt'⟩) no).1
  obtain ⟨u,um,ug⟩ := not_disjoint_iff.mp h
  exact ⟨u,ug,um⟩

theorem not_allB (P : Pt → F) (cov : ∀ y ∈ B, Cov X y (P y)) (m : N) :
    ¬ ∀ y ∈ B, m ∈ (P y).erase A := by
  intro all
  obtain ⟨y,hy,z,hz,yz⟩ := one_lt_card.mp (show 1 < B.card by rw [d.b5];decide)
  have yg : y ∈ grid (S∩R) x B := d.inB.symm ▸ hy
  have zg : z ∈ grid (S∩R) x B := d.inB.symm ▸ hz
  obtain ⟨am,mt⟩ := mem_erase.mp (all _ hy)
  have no := d.not_row d.b yg (cov y hy) mt am.symm
  have h := (d.shared_AA d.v d.xv d.b d.bv yg zg yz (cov _ hy) (cov _ hz)
    (mem_inter.mpr ⟨mt,mem_of_mem_erase (all _ hz)⟩) no).1
  rw [d.inB] at h
  obtain ⟨u,um,ub⟩ := not_disjoint_iff.mp h
  exact (cov _ ub).avoid (mem_of_mem_erase (all _ ub)) um


end SevenCase
end
end W24KRows

namespace W24KRows
noncomputable section
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
namespace SevenCase
variable {X K J V A B D D' m n t : N} {R S T T' : F} {G : Finset F}
  {x y z p q : Pt}

open W25Q

structure Bins (a : Chart X K J V A p q) (f g h : ℕ → Values) : Prop where
  left : Axis K A a.k f
  right : Axis J A a.l g
  last : Axis V ∅ a.v h
  dis : Disjoint K J
  va : Disjoint V A

variable {a : Chart X K J V A p q} {f g h : ℕ → Values}

def mkCell (a : Chart X K J V A p q) (f g h : ℕ → Values) (m : N) : Cell :=
  (indexOf f (a.k (ptOn K m)), indexOf g (a.l (ptOn J m)),
    if (V ∩ m).Nonempty then indexOf h (a.v (ptOn V m)) else 0)

def Law (f g h : ℕ → Values) (c : Cell) : Prop :=
  c.1 < 7 ∧ c.2.1 < 7 ∧ c.2.2 < 7 ∧ f c.1 = g c.2.1 + h c.2.2

namespace Bins
variable (b : Bins a f g h)
include b

theorem cell_law (s : Slot X K J V A p q m) :
    Law f g h (mkCell a f g h m) ∧ mkCell a f g h m ≠ (0,0,0) := by
  obtain ⟨pk,pm⟩ := mem_inter.mp (ptOn_mem s.onK)
  obtain ⟨qj,qm⟩ := mem_inter.mp (ptOn_mem s.mj)
  obtain ⟨kf,ke,kz⟩ := b.left.num pk
  obtain ⟨jg,je,_⟩ := b.right.num qj
  constructor
  · refine ⟨kf,jg,?_⟩
    simp only [mkCell,ke,je]
    rcases s.va with v | ⟨mv,_,al⟩
    · have hv := ptOn_mem v
      rw [if_pos (show (V ∩ m).Nonempty from ⟨_,hv⟩)]
      obtain ⟨c,d⟩ := mem_inter.mp hv
      have val := b.last.num c
      exact ⟨val.1,by rw [val.2.1]; exact a.tri _ s.line _ pk pm _ qj qm _ c d⟩
    have empty : ¬ (V ∩ m).Nonempty := fun ⟨_,u⟩ =>
      disjoint_right.mp mv (mem_inter.mp u).1 (mem_inter.mp u).2
    rw [if_neg empty,b.last.start,add_zero]
    exact ⟨by decide,a.spare _ s.line al _ pk pm _ qj qm⟩
  intro eq
  have km := kz.mp (congrArg Prod.fst eq)
  
  rcases s.va with v | ⟨_,ma,_⟩
  · have hv := ptOn_mem v
    have ev := congrArg (fun c : Cell => c.2.2) eq
    simp only [mkCell,if_pos (show (V ∩ m).Nonempty from ⟨_,hv⟩)] at ev
    exact notMem_empty _ (((b.last.num (mem_inter.mp hv).1).2.2).mp ev)
  exact disjoint_left.mp ma pm km

theorem cell_inj (sm : Slot X K J V A p q m) (sn : Slot X K J V A p q n)
    (eq : mkCell a f g h m = mkCell a f g h n) : m = n := by
  obtain ⟨pk,pm⟩ := mem_inter.mp (ptOn_mem sm.onK)
  obtain ⟨qj,qm⟩ := mem_inter.mp (ptOn_mem sm.mj)
  obtain ⟨pk',pn⟩ := mem_inter.mp (ptOn_mem sn.onK)
  obtain ⟨qj',qn⟩ := mem_inter.mp (ptOn_mem sn.mj)
  have e := b.left.injnum pk pk' (congrArg Prod.fst eq)
  have f' := b.right.injnum qj qj' (congrArg (fun c : Cell => c.2.1) eq)
  have diff : ptOn K m ≠ ptOn J m := fun r => disjoint_left.mp b.dis pk (r.symm ▸ qj)
  exact same_line sm.line sn.line diff
    pm qm (e.symm ▸ pn) (f'.symm ▸ qn)

omit b in
theorem exists_hit (sm : Slot X K J V A p q m) (reg : regular (mkCell a f g h m)) :
    (V ∩ m).card = 1 := by
  rcases sm.va with v | ⟨mv,_,_⟩
  · exact v
  have empty : ¬ (V ∩ m).Nonempty := fun ⟨_,u⟩ =>
    disjoint_right.mp mv (mem_inter.mp u).1 (mem_inter.mp u).2
  exact False.elim (reg.2.2 (by simp only [mkCell,if_neg empty]))

theorem regular_of (s : Slot X K J V A p q m) (pk : ptOn K m ∉ A)
    (qj : ptOn J m ∉ A) (v : (V ∩ m).card = 1) : regular (mkCell a f g h m) := by
  refine ⟨((b.left.num (mem_inter.mp (ptOn_mem s.onK)).1).2.2.not).mpr pk,
    ((b.right.num (mem_inter.mp (ptOn_mem s.mj)).1).2.2.not).mpr qj,?_⟩
  have hv := ptOn_mem v
  simp only [mkCell,if_pos (show (V ∩ m).Nonempty from ⟨_,hv⟩)]
  exact ((b.last.num (mem_inter.mp hv).1).2.2.not).mpr (notMem_empty _)

theorem through_grid (la : L X A) (hk : K ∈ S ∩ R) (hj : J ∈ S ∩ R)
    (s : Slot X K J V A p q m) (hy : y ∈ grid (S∩R) x A) (ym : y ∈ m) :
    regular (mkCell a f g h m) := by
  obtain ⟨ya,yd,_⟩ := mem_grid.mp hy
  have ag {u} (um : u ∈ m) (ud : u ∈ U (S∩R)) : u ∉ A := by
    intro ua
    have eq := card_le_one.mp (la.meet s.line s.am) u (mem_inter.mpr ⟨ua,um⟩)
      y (mem_inter.mpr ⟨ya,ym⟩)
    exact yd (eq ▸ ud)
  refine b.regular_of s ?_ ?_ ?_
  · obtain ⟨pk,pm⟩ := mem_inter.mp (ptOn_mem s.onK)
    exact ag pm (memU hk pk)
  · obtain ⟨qj,qm⟩ := mem_inter.mp (ptOn_mem s.mj)
    exact ag qm (memU hj qj)
  exact s.va.resolve_right fun e => disjoint_left.mp e.2.1 ym ya

theorem common_hit (sm : Slot X K J V A p q m) (sn : Slot X K J V A p q n)
    (rm : regular (mkCell a f g h m)) (rn : regular (mkCell a f g h n))
    (eq : (mkCell a f g h m).1 = (mkCell a f g h n).1 ∨
      (mkCell a f g h m).2.1 = (mkCell a f g h n).2.1 ∨
      (mkCell a f g h m).2.2 = (mkCell a f g h n).2.2) :
    ∃ u ∈ m, u ∈ n ∧ u ∉ A := by
  rcases eq with x | x | x
  · obtain ⟨pk,pm⟩ := mem_inter.mp (ptOn_mem sm.onK)
    obtain ⟨pk',pn⟩ := mem_inter.mp (ptOn_mem sn.onK)
    exact ⟨_,pm,(b.left.injnum pk pk' x).symm ▸ pn,fun e => rm.1 ((b.left.num pk).2.2.mpr e)⟩
  · obtain ⟨qj,qm⟩ := mem_inter.mp (ptOn_mem sm.mj)
    obtain ⟨qj',qn⟩ := mem_inter.mp (ptOn_mem sn.mj)
    exact ⟨_,qm,(b.right.injnum qj qj' x).symm ▸ qn,fun e => rm.2.1 ((b.right.num qj).2.2.mpr e)⟩
  have hv := ptOn_mem (Bins.exists_hit sm rm)
  have hw := ptOn_mem (Bins.exists_hit sn rn)
  obtain ⟨pv,pm⟩ := mem_inter.mp hv
  obtain ⟨pv',pn⟩ := mem_inter.mp hw
  simp only [mkCell,if_pos (show (V ∩ m).Nonempty from ⟨_,hv⟩),
    if_pos (show (V ∩ n).Nonempty from ⟨_,hw⟩)] at x
  refine ⟨_,pm,(b.last.injnum pv pv' x).symm ▸ pn,?_⟩
  exact disjoint_left.mp b.va pv

end Bins

end SevenCase
end
end W24KRows

namespace W24KRows
noncomputable section
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
namespace SevenCase
variable {X K J V A B D D' m n t : N} {R S T T' : F} {G : Finset F}
  {x y z p q : Pt}

open W25Q
variable {a : Chart X K J V A p q} {f g h : ℕ → Values}

theorem project_K (s : Slot X K J V A p q m) (yk : y ∈ K) (ym : y ∈ m) :
    (mkCell a f g h m).1 = indexOf f (a.k y) := by
  simp only [mkCell,ptOn_eq s.onK yk ym]

theorem project_J (s : Slot X K J V A p q m) (yj : y ∈ J) (ym : y ∈ m) :
    (mkCell a f g h m).2.1 = indexOf g (a.l y) := by
  simp only [mkCell,ptOn_eq s.mj yj ym]

theorem project_V (s : (V ∩ m).card = 1) (yv : y ∈ V) (ym : y ∈ m) :
    (mkCell a f g h m).2.2 = indexOf h (a.v y) := by
  simp only [mkCell,if_pos (show (V ∩ m).Nonempty from ⟨y,mem_inter.mpr ⟨yv,ym⟩⟩),
    ptOn_eq s yv ym]

theorem card_image_cell (b : Bins a f g h) (slots : ∀ m ∈ T, Slot X K J V A p q m) :
    (T.image (mkCell a f g h)).card = T.card :=
  card_image_of_injOn fun _ hx _ hy eq => b.cell_inj (slots _ hx) (slots _ hy) eq

theorem image_cell_eq (b : Bins a f g h)
    (slots : ∀ m ∈ T, Slot X K J V A p q m)
    (slots' : ∀ m ∈ T', Slot X K J V A p q m)
    (eq : T.image (mkCell a f g h) = T'.image (mkCell a f g h)) : T = T' := by
  ext m
  constructor
  · intro hm
    have mem := mem_image_of_mem (mkCell a f g h) hm
    rw [eq] at mem
    obtain ⟨n,hn,nm⟩ := mem_image.mp mem
    exact b.cell_inj (slots' _ hn) (slots _ hm) nm ▸ hn
  intro hm
  have mem := mem_image_of_mem (mkCell a f g h) hm
  rw [← eq] at mem
  obtain ⟨n,hn,nm⟩ := mem_image.mp mem
  exact b.cell_inj (slots _ hn) (slots' _ hm) nm ▸ hn

theorem matchV (b : Bins a f g h) (size : V.card = 6) (one : Matches T V) :
    T.image (fun m => (mkCell a f g h m).2.2) = Icc 1 6 := by
  have r := b.last.pos (by rw [sdiff_empty,size])
  rw [sdiff_empty] at r
  exact (image_marks (r := fun y => indexOf h (a.v y)) one (Subset.refl V)
    (fun m hm _ yv ym => project_V (one.2.2 _ hm) yv ym)).trans r

variable (d : SevenCase X G R x S V A B)
include d

theorem matchA (hk : K ∈ S ∩ R) (hj : J ∈ S ∩ R) (ne : K ≠ J)
    (hp : p ∈ V) (hq : q ∈ V) (hn : p ≠ q) (b : Bins a f g h)
    (hy : y ∈ grid (S∩R) x A) (ct : Cov X y T) :
    Match (T.image (mkCell a f g h)) (range 7) := by
  obtain ⟨_,ks,js,_⟩ := d.pair_shape hk hj ne
  have sl := fun m hm => d.slotsA hk hj ne hp hq hn hy ct (m := m) hm
  obtain ⟨mk,mj⟩ := d.full_axes hk hj ne hy ct
  refine ⟨by rw [card_image_cell b sl,ct.1,card_range],?_,?_,?_⟩
  · rw [image_image]
    exact (image_marks (r := fun y => indexOf f (a.k y)) mk (Subset.refl K)
      (fun m hm _ yk ym => project_K (sl _ hm) yk ym)).trans (b.left.all ks)
  · rw [image_image]
    exact (image_marks (r := fun y => indexOf g (a.l y)) mj (Subset.refl J)
      (fun m hm _ yj ym => project_J (sl _ hm) yj ym)).trans (b.right.all js)
  rw [image_image]
  obtain ⟨l,hl,_,lv,_,one,_⟩ := d.spare_match hp hq hn hy ct
  have add : T = insert l (T.erase l) := (insert_erase hl).symm
  have miss : ¬ (V ∩ l).Nonempty := fun ⟨_,u⟩ =>
    disjoint_right.mp lv (mem_inter.mp u).1 (mem_inter.mp u).2
  change T.image (fun m => (mkCell a f g h m).2.2) = _
  rw [add,image_insert,matchV b d.v6 one,show (mkCell a f g h l).2.2 = 0 by
    simp only [mkCell,if_neg miss]]
  decide


theorem matchB (hk : K ∈ S ∩ R) (hj : J ∈ S ∩ R) (b : Bins a f g h)
    (hy : y ∈ B) (ct : Cov X y T) :
    Match ((T.erase A).image (mkCell a f g h)) (Icc 1 6) ∧
      ∀ m ∈ T.erase A, regular (mkCell a f g h m) := by
  obtain ⟨mv,all'⟩ := d.triple hy ct
  have sl := fun m hm => d.slotsB (p := p) (q := q) hk hj hy ct (m := m) hm
  have mk := all' K hk
  have mj := all' J hj
  have sz := mv.2.1.trans d.v6
  refine ⟨⟨by rw [card_image_cell b sl,sz];decide,?_,?_,?_⟩,?_⟩
  · rw [image_image]
    exact (image_marks (r := fun y => indexOf f (a.k y)) mk (show K \ A ⊆ K from sdiff_subset)
      (fun m hm _ yk ym => project_K (sl _ hm) yk ym)).trans (b.left.pos (mk.2.1.symm.trans sz))
  · rw [image_image]
    exact (image_marks (r := fun y => indexOf g (a.l y)) mj (show J \ A ⊆ J from sdiff_subset)
      (fun m hm _ yj ym => project_J (sl _ hm) yj ym)).trans (b.right.pos (mj.2.1.symm.trans sz))
  · rw [image_image]
    exact matchV b d.v6 mv
  intro m hm
  refine b.regular_of (sl m hm) ?_ ?_ (mv.2.2 _ hm)
  · obtain ⟨u,hu⟩ := card_pos.mp (show 0 < ((K \ A) ∩ m).card by rw [mk.2.2 _ hm];decide)
    obtain ⟨uk,um⟩ := mem_inter.mp hu
    obtain ⟨uk,ua⟩ := mem_sdiff.mp uk
    rw [ptOn_eq (sl _ hm).onK uk um]
    exact ua
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < ((J \ A) ∩ m).card by rw [mj.2.2 _ hm];decide)
  obtain ⟨uj,um⟩ := mem_inter.mp hu
  obtain ⟨uj,ua⟩ := mem_sdiff.mp uj
  rw [ptOn_eq (sl _ hm).mj uj um]
  exact ua

theorem a_mark (hk : K ∈ S ∩ R) (hj : J ∈ S ∩ R) (ne : K ≠ J)
    (hp : p ∈ V) (hq : q ∈ V) (hn : p ≠ q) (b : Bins a f g h)
    (hy : y ∈ grid (S∩R) x A) (ct : Cov X y T) (hm : m ∈ T)
    (reg : regular (mkCell a f g h m)) :
    ptOn A m ∈ grid (S∩R) x A ∧ ptOn A m ∈ m := by
  obtain ⟨l,hl,_,lv,_,_,ma⟩ := d.spare_match hp hq hn hy ct
  have s := d.slotsA hk hj ne hp hq hn hy ct hm
  have hv := ptOn_mem (Bins.exists_hit s reg)
  have ml : m ≠ l := fun e =>
    disjoint_right.mp lv (mem_inter.mp hv).1 (e ▸ (mem_inter.mp hv).2)
  have one := ma.2.2 _ (mem_erase.mpr ⟨ml,hm⟩)
  have am : (A ∩ m).card = 1 := by
    have lo := card_le_card (show A.erase y ∩ m ⊆ A ∩ m from inter_subset_inter_right (erase_subset y A))
    have hi := (d.line (mem_sdiff.mp d.a).1).meet s.line s.am
    omega
  obtain ⟨ta,tm⟩ := mem_inter.mp (ptOn_mem am)
  obtain ⟨eq,_,_,_⟩ := d.pair_shape hk hj ne
  refine ⟨mem_grid.mpr ⟨ta,?_,fun e => d.xa (e ▸ ta)⟩,tm⟩
  rw [eq,U,biUnion_insert,singleton_biUnion,mem_union]
  rintro (tk|tj)
  · exact reg.1 ((b.left.num (mem_inter.mp (ptOn_mem s.onK)).1).2.2.mpr
      ((ptOn_eq s.onK tk tm).symm ▸ ta))
  exact reg.2.1 ((b.right.num (mem_inter.mp (ptOn_mem s.mj)).1).2.2.mpr
    ((ptOn_eq s.mj tj tm).symm ▸ ta))

theorem same_cover (hp : p ∈ V) (hq : q ∈ V) (hn : p ≠ q)
    (hy : y ∈ grid (S∩R) x A) (ct : Cov X y T)
    (hm : m ∈ T) (hn' : n ∈ T) (za : z ∈ A) (zm : z ∈ m) (zn : z ∈ n) : m = n := by
  obtain ⟨l,hl,_,_,la,_,ma⟩ := d.spare_match hp hq hn hy ct
  have ml : m ≠ l := fun e => disjoint_right.mp la za (e ▸ zm)
  have nl : n ≠ l := fun e => disjoint_right.mp la za (e ▸ zn)
  have zy : z ≠ y := fun e => ct.avoid hm (e ▸ zm)
  exact mark_unique ma (mem_erase.mpr ⟨ml,hm⟩) (mem_erase.mpr ⟨nl,hn'⟩)
    (mem_erase.mpr ⟨zy,za⟩) zm zn


end SevenCase
end
end W24KRows

namespace W24KRows
noncomputable section
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
namespace SevenCase
variable {X K J V A B D D' m n t : N} {R S T T' : F} {G : Finset F}
  {x y z p q : Pt}

open W25Q
variable {a : Chart X K J V A p q} {f g h : ℕ → Values}

def mark_index (D : N) (y : Pt) : ℕ :=
  if h : y ∈ D then ((Fintype.equivFin ↥D) ⟨y,h⟩).val else 0

theorem mark_bound (hy : y ∈ D) : mark_index D y < D.card := by
  rw [mark_index,dif_pos hy]
  simpa using ((Fintype.equivFin ↥D) ⟨y,hy⟩).isLt

theorem mark_inj (hy : y ∈ D) (hz : z ∈ D) (eq : mark_index D y = mark_index D z) :
    y = z := by
  rw [mark_index,dif_pos hy,mark_index,dif_pos hz] at eq
  exact congrArg Subtype.val ((Fintype.equivFin ↥D).injective (Fin.ext eq))

def recover (a : Chart X K J V A p q) (f g h : ℕ → Values) (c : Cell) : N :=
  if r : ∃ m, Slot X K J V A p q m ∧ mkCell a f g h m = c then r.choose else ∅

theorem recovers (b : Bins a f g h) (sm : Slot X K J V A p q m) :
    recover a f g h (mkCell a f g h m) = m := by
  have r : ∃ n, Slot X K J V A p q n ∧ mkCell a f g h n = mkCell a f g h m := ⟨m,sm,rfl⟩
  rw [recover,dif_pos r]
  exact b.cell_inj r.choose_spec.1 sm r.choose_spec.2

theorem recover_mem {c : Cell} (b : Bins a f g h)
    (sl : ∀ m ∈ T, Slot X K J V A p q m) (hc : c ∈ T.image (mkCell a f g h)) :
    recover a f g h c ∈ T := by
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hc
  rw [recovers b (sl l hl)]
  exact hl

variable (d : SevenCase X G R x S V A B)
include d

theorem many (hk : K ∈ S ∩ R) (hj : J ∈ S ∩ R) (b : Bins a f g h) :
    W25M.Many (fun c => regular c ∧ Law f g h c) := by
  choose! P cov using fun y (hy : y ∈ B) =>
    d.available d.b d.bv (y := y) (by rw [d.inB];exact hy)
  let row := fun y => ((P y).erase A).image (mkCell a f g h)
  have slots (y) (hy : y ∈ B) (m) (hm : m ∈ (P y).erase A) : Slot X K J V A p q m :=
    d.slotsB hk hj hy (cov y hy) hm
  have inj : Set.InjOn row ↑B := by
    intro y hy z hz eq
    have e := image_cell_eq b (slots _ hy) (slots _ hz) eq
    have xx : B ⊆ X := (d.line (mem_sdiff.mp d.b).1).sub
    have ay := (d.users y (xx hy) _ (cov y hy)).mpr (mem_union_left _ hy)
    have az := (d.users z (xx hz) _ (cov z hz)).mpr (mem_union_left _ hz)
    have e' := congrArg (insert A) e
    rw [insert_erase ay,insert_erase az] at e'
    exact cov_diff (xx hy) (cov _ hy) (cov _ hz) e'
  refine ⟨B.image row,by rw [card_image_of_injOn inj,d.b5],?_,?_⟩
  · intro C hC
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hC
    obtain ⟨match',reg⟩ := d.matchB hk hj b hy (cov _ hy)
    refine ⟨match',?_⟩
    intro c hc
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hc
    exact ⟨reg l hl,(b.cell_law (slots _ hy l hl)).1⟩
  intro c
  by_contra! all
  exact d.not_allB P cov (recover a f g h c) fun y hy =>
    recover_mem b (slots _ hy) (all _ (mem_image_of_mem row hy))

theorem colour_diff (hk : K ∈ S ∩ R) (hj : J ∈ S ∩ R) (ne : K ≠ J)
    (hp : p ∈ V) (hq : q ∈ V) (hn : p ≠ q) (b : Bins a f g h)
    (hy : y ∈ grid (S∩R) x A) (ct : Cov X y T) (hm : m ∈ T)
    (hz : z ∈ grid (S∩R) x A) (ct' : Cov X z T') (hn' : n ∈ T')
    (rm : regular (mkCell a f g h m)) (rn : regular (mkCell a f g h n))
    (dif : mkCell a f g h m ≠ mkCell a f g h n)
    (eq : T = T' ∨ (mkCell a f g h m).1 = (mkCell a f g h n).1 ∨
      (mkCell a f g h m).2.1 = (mkCell a f g h n).2.1 ∨
      (mkCell a f g h m).2.2 = (mkCell a f g h n).2.2) :
    mark_index (grid (S∩R) x A) (ptOn A m) ≠ mark_index (grid (S∩R) x A) (ptOn A n) := by
  intro same
  obtain ⟨mg,mm⟩ := d.a_mark hk hj ne hp hq hn b hy ct hm rm
  obtain ⟨ng,nn⟩ := d.a_mark hk hj ne hp hq hn b hz ct' hn' rn
  have mn := mark_inj mg ng same
  have un : ptOn A m ∈ n := mn.symm ▸ nn
  have ua := (mem_grid.mp mg).1
  apply dif
  apply congrArg (mkCell a f g h)
  rcases eq with e|e
  · exact d.same_cover hp hq hn hy ct hm (e.symm ▸ hn') ua mm un
  have s := d.slotsA hk hj ne hp hq hn hy ct hm
  have t := d.slotsA hk hj ne hp hq hn hz ct' hn'
  obtain ⟨v,vm,vn,va⟩ := b.common_hit s t rm rn e
  have diffPt : ptOn A m ≠ v := fun e => va (e ▸ ua)
  exact same_line s.line t.line diffPt mm vm un vn


theorem good (hk : K ∈ S ∩ R) (hj : J ∈ S ∩ R) (ne : K ≠ J)
    (hp : p ∈ V) (hq : q ∈ V) (hn : p ≠ q) (b : Bins a f g h) :
    Good (Law f g h) := by
  let D := grid (S∩R) x A
  choose! P cov using fun y (hy : y ∈ D) => d.available d.a d.av hy
  let row := fun y => (P y).image (mkCell a f g h)
  have sz : D.card = 5 := d.grid_size d.a
  have slots (y) (hy : y ∈ D) (m) (hm : m ∈ P y) : Slot X K J V A p q m :=
    d.slotsA hk hj ne hp hq hn hy (cov y hy) hm
  have inj : Set.InjOn row ↑D := by
    intro y hy z hz eq
    have e := image_cell_eq b (slots _ hy) (slots _ hz) eq
    exact cov_diff ((d.line (mem_sdiff.mp d.a).1).sub (mem_grid.mp hy).1) (cov _ hy) (cov _ hz) e
  refine ⟨D.image row,by rw [card_image_of_injOn inj,sz],?_,?_,?_⟩
  · intro C hC
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hC
    refine ⟨d.matchA hk hj ne hp hq hn b hy (cov _ hy),?_⟩
    intro c hc
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hc
    exact b.cell_law (slots _ hy _ hl)
  · intro C hC C' hC' diff c hc
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hC
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hC'
    obtain ⟨cm,cn⟩ := mem_inter.mp hc
    obtain ⟨l,hl,rfl⟩ := mem_image.mp cm
    have ln : l ∈ P z := by
      have w := recover_mem b (slots _ hz) cn
      rw [recovers b (slots _ hy _ hl)] at w
      exact w
    obtain ⟨u,ug,ul⟩ := d.shareA hy (cov _ hy) hz (cov _ hz) (fun e => diff (congrArg row e)) hl ln
    exact b.through_grid (d.line (mem_sdiff.mp d.a).1) hk hj (slots _ hy l hl) ug ul

  refine ⟨fun c => mark_index D (ptOn A (recover a f g h c)),?_,?_⟩
  · intro C hC c hc reg
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hC
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hc
    change mark_index D (ptOn A (recover a f g h (mkCell a f g h m))) < 5
    rw [recovers b (slots _ hy _ hm),← sz]
    exact mark_bound (d.a_mark hk hj ne hp hq hn b hy (cov _ hy) hm reg).1
  intro C hC C' hC' c hc c' hc' rc rc' diff alt
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hC
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hC'
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hc
  obtain ⟨n,hz',rfl⟩ := mem_image.mp hc'
  change mark_index D (ptOn A (recover a f g h (mkCell a f g h m))) ≠
    mark_index D (ptOn A (recover a f g h (mkCell a f g h n)))
  rw [recovers b (slots _ hy _ hm),recovers b (slots _ hz _ hz')]
  exact d.colour_diff hk hj ne hp hq hn b hy (cov _ hy) hm hz (cov _ hz) hz' rc rc' diff
    (alt.imp_left (fun eq => image_cell_eq b (slots _ hy) (slots _ hz) eq))

theorem «matches» (hk : K ∈ S ∩ R) (hj : J ∈ S ∩ R) (ne : K ≠ J)
    (hp : p ∈ V) (hq : q ∈ V) (hn : p ≠ q)
    (a : Chart X K J V A p q) (f g h : ℕ → ℝ × ZMod 2) (fz : f 0 = 0) (gz : g 0 = 0)
    (hz : h 0 = 0) (fi : (Icc 1 6).image f = (K \ A).image a.k)
    (gi : (Icc 1 6).image g = (J \ A).image a.l) (hi : (Icc 1 6).image h = V.image a.v) :
    W25Q.Good (fun c => c.1 < 7 ∧ c.2.1 < 7 ∧ c.2.2 < 7 ∧ f c.1 = g c.2.1 + h c.2.2) ∧
    W25M.Many (fun c => W25Q.regular c ∧ c.1 < 7 ∧ c.2.1 < 7 ∧ c.2.2 < 7 ∧
      f c.1 = g c.2.1 + h c.2.2) := by
  have axis : Axis V ∅ a.v h := ⟨a.vinj,fun y hy =>
    iff_of_false (a.vn y hy) (notMem_empty _),hz,by rw [sdiff_empty,hi]⟩
  have bins : Bins a f g h :=
    ⟨⟨a.kinj,a.kzero,fz,fi⟩,⟨a.linj,a.lzero,gz,gi⟩,axis,(d.pair_shape hk hj ne).2.2.2,d.da.symm⟩
  exact ⟨d.good hk hj ne hp hq hn bins,d.many hk hj bins⟩


end SevenCase
end
end W24KRows
end

section
/-! Eight finite patterns suffice for the full seven-case geometry. -/
namespace W24KRows.SevenCase
open Finset
variable {X V A B : N} {G : Finset F} {R S : F} {x : Pt}

theorem realised (d : SevenCase X G R x S V A B) :
    ∃ t ∈ W25I.short, ∃ u, W25S.Realised t u := by
  apply d.realised_if
  · intro U D W su sd sw u0 d0 w0 ud uw dw sm
    exact W25I.normal_sum su sd sw u0 d0 w0 ud uw dw sm
  intro K J p q hk hj ne hp hq hn a
  exact d.«matches» hk hj ne hp hq hn a

end W24KRows.SevenCase
end

section
namespace W25Q
open Finset

def optionRow (i : ℕ) : List Cell :=
  (List.range 7).flatMap fun j =>
    ((List.range 7).filter fun k =>
      decide (U i = V j + U k) && !(i == 0 && j == 0 && k == 0)).map (fun k => (i,j,k))

def rowTest (x y : Cell) : Bool := x.2.1 != y.2.1 && x.2.2 != y.2.2

def rows : List ℕ → List (List Cell)
  | [] => [[]]
  | i :: is => (rows is).flatMap fun r =>
    ((optionRow i).filter fun x => r.all (rowTest x)).map (fun x => x :: r)

def regTest (x : Cell) : Bool := x.1 != 0 && x.2.1 != 0 && x.2.2 != 0

def ok (m n : List Cell) : Bool := m.all fun x => regTest x || !n.contains x

def families : List (List Cell) → List (List (List Cell))
  | [] => [[]]
  | m :: ms =>
     let t := families ms
     t ++ ((t.filter fun A => A.all (ok m)).map fun A => m :: A)

def witnesses : List (List Cell) := [
  [(1,3,2),(2,4,1),(3,6,1),(4,1,6),(5,4,4),(6,5,5)],
  [(1,1,3),(4,1,6),(4,3,5),(5,2,6),(6,5,5),(6,6,4)],
  [(3,2,5),(3,5,2),(4,1,6),(5,5,3),(6,5,5),(6,6,4)],
  [(3,6,1),(4,1,6),(5,2,6),(5,4,4),(6,5,5),(6,6,4)],
  [(2,2,3),(3,2,5),(4,1,6),(5,2,6),(5,5,3),(6,6,4)],
  [(1,1,3),(1,3,2),(2,4,1),(4,3,5),(5,2,6),(6,6,4)]]

def edge (A : List (List Cell)) (x y : Cell) : Bool :=
  x != y && (x.1 == y.1 || x.2.1 == y.2.1 || x.2.2 == y.2.2 ||
    A.any fun m => m.contains x && m.contains y)

def clique (A : List (List Cell)) : List Cell → Bool
  | [] => true
  | x :: xs => regTest x && (A.any fun m => m.contains x) &&
      xs.all (edge A x) && clique A xs

def found (A : List (List Cell)) : Bool :=
  A.length != 5 || witnesses.any (fun w => w.length == 6 && clique A w)

def order : List ℕ := [2,1,0,3,4,5,6]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem checked : (families (rows order)).all found = true := by
  decide +kernel

end W25Q
end

section
namespace W25Q
open Finset

theorem regTest_iff {x : Cell} : regTest x = true ↔ regular x := by
  simp [regTest,regular,and_assoc]

theorem Match.small {M : Finset Cell} (m : Match M (range 7))
    {x : Cell} (hx : x ∈ M) : x.1 < 7 ∧ x.2.1 < 7 ∧ x.2.2 < 7 := by
  obtain ⟨_,a,b,c⟩ := m
  refine ⟨mem_range.mp ?_,mem_range.mp ?_,mem_range.mp ?_⟩
  · rw [← a]; exact mem_image_of_mem Prod.fst hx
  · rw [← b]; exact mem_image_of_mem (fun t => t.2.1) hx
  · rw [← c]; exact mem_image_of_mem (fun t => t.2.2) hx

theorem Match.inj {M : Finset Cell} (m : Match M (range 7)) :
    Set.InjOn Prod.fst (M : Set Cell) ∧ Set.InjOn (fun t => t.2.1) (M : Set Cell) ∧
    Set.InjOn (fun t => t.2.2) (M : Set Cell) := by
  obtain ⟨sz,a,b,c⟩ := m
  exact ⟨card_image_iff.mp (by rw [a,sz]), card_image_iff.mp (by rw [b,sz]),
      card_image_iff.mp (by rw [c,sz])⟩

theorem rows_complete {M : Finset Cell} (m : Match M (range 7))
    (good : ∀ x ∈ M, exceptional x ∧ x ≠ (0,0,0))
    (is : List ℕ) (nd : is.Nodup) (small : ∀ i ∈ is, i < 7) :
    ∃ r ∈ rows is, ∀ x, x ∈ r ↔ x ∈ M ∧ x.1 ∈ is := by
  induction is with
  | nil => exact ⟨[],by simp [rows],by simp⟩
  | cons i is ih =>
    obtain ⟨ni,no⟩ := List.nodup_cons.mp nd
    obtain ⟨r,hr,h⟩ := ih no (fun j hj => small j (List.mem_cons_of_mem _ hj))
    have hm : i ∈ M.image Prod.fst := by
      rw [m.2.1]; exact mem_range.mpr (small i (by simp))
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    have opt : x ∈ optionRow x.1 := by
      obtain ⟨_,hb,hc⟩ := m.small hx
      obtain ⟨eq,ne⟩ := good x hx
      unfold exceptional at eq
      have ex : ¬(x.1 = 0 ∧ x.2.1 = 0 ∧ x.2.2 = 0) := by
        rintro ⟨a,b,c⟩
        exact ne (Prod.ext a (Prod.ext b c))
      refine List.mem_flatMap.mpr ⟨x.2.1,List.mem_range.mpr hb,?_⟩
      refine List.mem_map.mpr ⟨x.2.2,List.mem_filter.mpr ⟨List.mem_range.mpr hc,?_⟩,rfl⟩
      simp [eq]
      tauto
    have okx : r.all (rowTest x) = true := by
      apply List.all_eq_true.mpr
      intro y hy
      obtain ⟨ym,yi⟩ := (h y).mp hy
      have ne : x ≠ y := fun e => ni (e.symm ▸ yi)
      have nb : x.2.1 ≠ y.2.1 := fun eq => ne (m.inj.2.1 hx ym eq)
      have nc : x.2.2 ≠ y.2.2 := fun eq => ne (m.inj.2.2 hx ym eq)
      simp [rowTest,nb,nc]
    refine ⟨x::r,List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨x,
      List.mem_filter.mpr ⟨opt,okx⟩,rfl⟩⟩,?_⟩
    intro y
    simp only [List.mem_cons,h]
    constructor
    · rintro (rfl | ⟨hm,hi⟩)
      · exact ⟨hx,Or.inl rfl⟩
      · exact ⟨hm,Or.inr hi⟩
    · rintro ⟨hm,e | hi⟩
      · exact Or.inl (m.inj.1 hm hx e)
      · exact Or.inr ⟨hm,hi⟩

theorem Match.listed {M : Finset Cell} (m : Match M (range 7))
    (good : ∀ x ∈ M, exceptional x ∧ x ≠ (0,0,0)) :
    ∃ r ∈ rows order, r.toFinset = M := by
  have mem (i : ℕ) : i ∈ order ↔ i < 7 := by
    simp [order]; omega
  obtain ⟨r,hr,h⟩ := rows_complete m good order (by decide) (fun i => (mem i).mp)
  refine ⟨r,hr,?_⟩
  ext x
  rw [List.mem_toFinset,h,mem]
  exact and_iff_left_of_imp (fun hx => (m.small hx).1)

theorem families_complete (pool : List (List Cell)) (A : Finset (Finset Cell))
    (cover : ∀ M ∈ A, ∃ m ∈ pool, m.toFinset = M)
    (dis : ∀ M ∈ A, ∀ N ∈ A, M ≠ N → ∀ x ∈ M ∩ N, regular x) :
    ∃ s ∈ families pool, s.length = A.card ∧ ∀ m ∈ s, m.toFinset ∈ A := by
  induction pool generalizing A with
  | nil =>
    have emp : A = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro M hM
      obtain ⟨m,h,_⟩ := cover M hM
      simp at h
    exact ⟨[],by simp [families],by simp [emp]⟩
  | cons m ms ih =>
    by_cases hm : m.toFinset ∈ A
    · have cov : ∀ N ∈ A.erase m.toFinset, ∃ n ∈ ms, n.toFinset = N := by
        intro N hN
        obtain ⟨ne,nA⟩ := mem_erase.mp hN
        obtain ⟨n,hn,rfl⟩ := cover N nA
        exact ⟨n,(List.mem_cons.mp hn).resolve_left (fun e => ne (congrArg _ e)),rfl⟩
      obtain ⟨s,hs,len,sub⟩ := ih (A.erase m.toFinset) cov
        (fun M hM N hN => dis M (mem_of_mem_erase hM) N (mem_of_mem_erase hN))
      have test : s.all (ok m) = true := by
        apply List.all_eq_true.mpr
        intro n hn
        obtain ⟨ne,hN⟩ := mem_erase.mp (sub n hn)
        apply List.all_eq_true.mpr
        intro x hx
        by_cases hx' : x ∈ n
        · have rx := dis _ hm _ hN ne.symm x (mem_inter.mpr
              ⟨List.mem_toFinset.mpr hx,List.mem_toFinset.mpr hx'⟩)
          simp [regTest_iff.mpr rx]
        · simp [hx']
      refine ⟨m::s,?_,?_,?_⟩
      · rw [families]
        exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨s,
          List.mem_filter.mpr ⟨hs,test⟩,rfl⟩))
      · rw [List.length_cons,len,card_erase_of_mem hm]
        have := card_pos.mpr (show A.Nonempty from ⟨_,hm⟩)
        omega
      · intro n hn
        rcases List.mem_cons.mp hn with rfl | ns
        · exact hm
        · exact mem_of_mem_erase (sub _ ns)
    · have cov : ∀ N ∈ A, ∃ n ∈ ms, n.toFinset = N := by
        intro N hN
        obtain ⟨n,hn,rfl⟩ := cover N hN
        exact ⟨n,(List.mem_cons.mp hn).resolve_left (fun e => hm (e ▸ hN)),rfl⟩
      obtain ⟨s,hs,h⟩ := ih A cov dis
      exact ⟨s,by rw [families]; exact List.mem_append.mpr (Or.inl hs),h⟩

end W25Q
end

section
namespace W25Q
open Finset

theorem clique_mem {s : List (List Cell)} {w : List Cell} (hit : clique s w = true) :
    ∀ x ∈ w, regular x ∧ ∃ m ∈ s, x ∈ m := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    simp only [clique,Bool.and_eq_true,regTest_iff,List.any_eq_true,List.contains_iff_mem] at hit
    intro y hy
    rcases List.mem_cons.mp hy with rfl | ys
    · exact hit.1.1
    · exact ih hit.2 y ys

theorem clique_distinct {s : List (List Cell)} {w : List Cell} (hit : clique s w = true)
    (colour : Cell → ℕ)
    (apart : ∀ m ∈ s, ∀ n ∈ s, ∀ x ∈ m, ∀ y ∈ n, regular x → regular y → x ≠ y →
      (m = n ∨ x.1 = y.1 ∨ x.2.1 = y.2.1 ∨ x.2.2 = y.2.2) → colour x ≠ colour y) :
    (w.map colour).Nodup := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨rx,m,ms,xm⟩ := clique_mem hit x (by simp)
    simp only [clique,Bool.and_eq_true,List.all_eq_true] at hit
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih hit.2⟩
    intro hx
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp hx
    obtain ⟨ry,n,ns,yn⟩ := clique_mem hit.2 y hy
    have a := hit.1.2 y hy
    simp only [edge,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,
      List.any_eq_true,List.contains_iff_mem] at a
    rcases a with ⟨ne,((e|e)|e)|⟨k,ks,xk,yk⟩⟩
    · exact apart m ms n ns x xm y yn rx ry ne (Or.inr (Or.inl e)) eq.symm
    · exact apart m ms n ns x xm y yn rx ry ne (Or.inr (Or.inr (Or.inl e))) eq.symm
    · exact apart m ms n ns x xm y yn rx ry ne (Or.inr (Or.inr (Or.inr e))) eq.symm
    · exact apart k ks k ks x xk y yk rx ry ne (Or.inl rfl) eq.symm

theorem noexceptional : ¬ Good exceptional := by
  rintro ⟨A,card,matchA,dis,colour,small,apart⟩
  obtain ⟨s,hs,len,sub⟩ := families_complete (rows order) A
    (fun M hM => (matchA M hM).1.listed (matchA M hM).2) dis
  have f := List.all_eq_true.mp checked s hs
  simp only [found,Bool.or_eq_true,bne_iff_ne,List.any_eq_true,Bool.and_eq_true,
    beq_iff_eq] at f
  obtain ⟨w,_,six,hit⟩ := f.resolve_left (not_not.mpr (len.trans card))
  have nd := clique_distinct hit colour (by
    intro m hm n hn x hx y hy rx ry ne edge
    refine apart _ (sub m hm) _ (sub n hn) x (List.mem_toFinset.mpr hx) y
      (List.mem_toFinset.mpr hy) rx ry ne ?_
    exact edge.imp_left (fun eq => by rw [eq]))
  have bound : (w.map colour).toFinset ⊆ range 5 := by
    intro c hc
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    obtain ⟨rx,m,hm,xm⟩ := clique_mem hit x hx
    exact mem_range.mpr (small _ (sub m hm) x (List.mem_toFinset.mpr xm) rx)
  have h := card_le_card bound
  rw [List.toFinset_card_of_nodup nd,List.length_map,six,card_range] at h
  omega

def clash (x y : Cell) : Prop :=
  x.1 = y.1 ∨ x.2.1 = y.2.1 ∨ x.2.2 = y.2.2

structure Rename (R : Cell → Cell) : Prop where
  inj : Function.Injective R
  zero : R (0,0,0) = (0,0,0)
  reg : ∀ x, regular (R x) ↔ regular x
  reflect : ∀ x y, clash (R x) (R y) → clash x y
  image : ∀ M, Match M (range 7) → Match (M.image R) (range 7)

theorem Good.relabel {H G : Cell → Prop} (A : Good H)
    {R : Cell → Cell} (r : Rename R) (maps : ∀ x, H x → G (R x)) : Good G := by
  obtain ⟨A,size,rows,dis,colour,bound,diff⟩ := A
  let S := Function.invFun R
  have back (x) : S (R x) = x := Function.leftInverse_invFun r.inj x
  have inj : Function.Injective (fun M : Finset Cell => M.image R) := by
    apply Function.LeftInverse.injective (g := fun N => N.image S)
    intro M
    change (M.image R).image S = M
    rw [Finset.image_image]
    exact image_congr (g := id) (fun x _ => back x) |>.trans image_id
  refine ⟨A.image (fun m => m.image R),by rw [card_image_of_injective _ inj,size],?_,?_,
    colour ∘ S,?_,?_⟩
  · intro M hM
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hM
    refine ⟨r.image _ (rows _ hm).1,?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have h := (rows _ hm).2 y hy
    exact ⟨maps y h.1, fun e => h.2 (r.inj (e.trans r.zero.symm))⟩
  · intro M hM N hN ne x hx
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hM
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hN
    obtain ⟨xm,xn⟩ := mem_inter.mp hx
    obtain ⟨y,ym,rfl⟩ := mem_image.mp xm
    obtain ⟨z,zn,e⟩ := mem_image.mp xn
    apply (r.reg y).mpr
    exact dis _ hm _ hn (fun e => ne (by rw [e])) y
      (mem_inter.mpr ⟨ym,r.inj e ▸ zn⟩)
  · intro M hM x hx reg
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hM
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [Function.comp_apply,back]
    exact bound _ hm _ hy ((r.reg y).mp reg)
  · intro M hM N hN x hx y hy rx ry ne contact
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hM
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hN
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    rw [Function.comp_apply,Function.comp_apply,back,back]
    refine diff m hm n hn u hu v hv ((r.reg u).mp rx) ((r.reg v).mp ry)
      (fun e => ne (by rw [e])) ?_
    exact contact.imp (fun e => inj e) (r.reflect u v)

def atCol (i : ℕ) (x : Cell) : ℕ :=
  if i = 0 then x.1 else if i = 1 then x.2.1 else x.2.2

def readC (ls : List ℕ) (i : ℕ) := (ls[i]?).getD 0

def remap (c : List ℕ) (j x : ℕ) : ℕ :=
  if x < 7 then readC c (3 + 7*j + x) else x

def move (c : List ℕ) (x : Cell) : Cell :=
  (remap c 0 (atCol (readC c 0) x),remap c 1 (atCol (readC c 1) x),
    remap c 2 (atCol (readC c 2) x))

def permTest (f : ℕ → ℕ) : Bool :=
  f 0 == 0 && (List.range 7).all fun i => decide (f i < 7) &&
    (List.range 7).all (fun j => f i != f j || i == j)

def renTest (c : List ℕ) : Bool :=
  (List.range 3).all fun j =>
    decide (readC c j < 3) && ((List.range 3).any fun i => readC c i == j) &&
    permTest (remap c j)

def cert (ℓ : List Cell) (c : List ℕ) : Bool :=
  renTest c && ℓ.all fun x =>
    let y := move c x
    decide (U y.1 = V y.2.1 + U y.2.2)

theorem permTest_use {c : List ℕ} {j : ℕ} (h : permTest (remap c j) = true) :
    remap c j 0 = 0 ∧ Function.Injective (remap c j) ∧
    (range 7).image (remap c j) = range 7 := by
  simp only [permTest,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range,
    decide_eq_true_eq,Bool.or_eq_true,bne_iff_ne] at h
  have inj : Function.Injective (remap c j) := by
    intro x y eq
    by_cases hx : x < 7
    · by_cases hy : y < 7
      · exact ((h.2 x hx).2 y hy).resolve_left (not_not.mpr eq)
      have b := (h.2 x hx).1
      rw [eq,remap,if_neg hy] at b
      exact (hy b).elim
    · by_cases hy : y < 7
      · have b := (h.2 y hy).1
        rw [← eq,remap,if_neg hx] at b
        exact (hx b).elim
      simpa [remap,hx,hy] using eq
  refine ⟨h.1, inj, eq_of_subset_of_card_le (image_subset_iff.mpr ?_) ?_⟩
  · intro i hi
    exact mem_range.mpr (h.2 i (mem_range.mp hi)).1
  · rw [card_image_of_injective _ inj]

theorem atCol_ext {x y : Cell} (h : ∀ i, i < 3 → atCol i x = atCol i y) : x = y :=
  Prod.ext (h 0 (by decide)) (Prod.ext (h 1 (by decide)) (h 2 (by decide)))

theorem reg_col (x : Cell) : regular x ↔ ∀ i, i < 3 → atCol i x ≠ 0 := by
  constructor
  · rintro ⟨p,q,r⟩ i hi
    interval_cases i
    · exact p
    · exact q
    · exact r
  · intro f
    exact ⟨f 0 (by decide),f 1 (by decide),f 2 (by decide)⟩

theorem clash_col (x y : Cell) : clash x y ↔ ∃ i, i < 3 ∧ atCol i x = atCol i y := by
  constructor
  · rintro (p|q|r)
    · exact ⟨0,by decide,p⟩
    · exact ⟨1,by decide,q⟩
    · exact ⟨2,by decide,r⟩
  · rintro ⟨i,hi,h⟩
    interval_cases i
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

theorem Match.col {M : Finset Cell} (h : Match M (range 7)) (i : ℕ) (hi : i < 3) :
    M.image (atCol i) = range 7 := by
  interval_cases i
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

theorem move_col (c : List ℕ) (x : Cell) (i : ℕ) (hi : i < 3) :
    atCol i (move c x) = remap c i (atCol (readC c i) x) := by
  interval_cases i <;> rfl

theorem renTest_use {c : List ℕ} (h : renTest c = true) : Rename (move c) := by
  simp only [renTest,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
    List.any_eq_true,beq_iff_eq] at h
  have inj : Function.Injective (move c) := by
    intro x y eq
    apply atCol_ext
    intro j hj
    obtain ⟨i,hi,rfl⟩ := (h j hj).1.2
    apply (permTest_use (h i hi).2).2.1
    rw [← move_col c x i hi,← move_col c y i hi,eq]
  have eq0 (i) (hi : i < 3) (x : Cell) :
      atCol i (move c x) = 0 ↔ atCol (readC c i) x = 0 := by
    obtain ⟨zero,one,_⟩ := permTest_use (h i hi).2
    rw [move_col c x i hi]
    exact ⟨fun e => one (e.trans zero.symm),fun e => by rw [e,zero]⟩
  refine ⟨inj,?_,?_,?_,?_⟩
  · apply atCol_ext
    intro i hi
    have h0 (j) : atCol j (0,0,0) = 0 := by simp [atCol]
    rw [h0,eq0 i hi,h0]
  · intro x
    rw [reg_col,reg_col]
    constructor
    · intro f j hj
      obtain ⟨i,hi,rfl⟩ := (h j hj).1.2
      exact fun z => f i hi ((eq0 i hi x).mpr z)
    · intro f i hi
      exact fun z => f _ (h i hi).1.1 ((eq0 i hi x).mp z)
  · intro x y contact
    obtain ⟨i,hi,eq⟩ := (clash_col _ _).mp contact
    rw [move_col c x i hi,move_col c y i hi] at eq
    exact (clash_col _ _).mpr
      ⟨_,(h i hi).1.1,(permTest_use (h i hi).2).2.1 eq⟩
  · intro M good
    have proj (i : ℕ) (hi : i < 3) : (M.image (move c)).image (atCol i) = range 7 := by
      have eq : atCol i ∘ move c = remap c i ∘ atCol (readC c i) :=
        funext fun x => move_col c x i hi
      rw [image_image,eq,← image_image,good.col _ (h i hi).1.1]
      exact (permTest_use (h i hi).2).2.2
    exact ⟨by rw [card_image_of_injective _ inj,good.1],
      proj 0 (by decide), proj 1 (by decide), proj 2 (by decide)⟩

theorem cert_sound {H : Cell → Prop} (ℓ : List Cell) (c : List ℕ)
    (hc : cert ℓ c = true) (sub : ∀ x, H x → x ∈ ℓ) : ¬ Good H := by
  intro good
  simp only [cert,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hc
  obtain ⟨ren,ok⟩ := hc
  apply noexceptional
  apply good.relabel (renTest_use ren)
  intro x hx
  exact ok x (sub x hx)

end W25Q
end

section
namespace W25Q
open W25I W25S W25M Finset
noncomputable section

def lift3 (e : ℕ → ℕ) (x : Cell) : Cell := (e x.1,e x.2.1,e x.2.2)

structure Perm7 (e : ℕ → ℕ) : Prop where
  zero : e 0 = 0
  inj : Function.Injective e
  onto : (range 7).image e = range 7

theorem Perm7.maps {e : ℕ → ℕ} (p : Perm7 e) {i : ℕ} (hi : i < 7) : e i < 7 := by
  apply mem_range.mp
  rw [← p.onto]
  exact mem_image_of_mem e (mem_range.mpr hi)

theorem Perm7.onto6 {e : ℕ → ℕ} (p : Perm7 e) : (Icc 1 6).image e = Icc 1 6 := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨a,b⟩ := mem_Icc.mp hi
    have upper := p.maps (i := i) (by omega)
    have nz : e i ≠ 0 := fun h => (show i ≠ 0 by omega) (p.inj (h.trans p.zero.symm))
    exact mem_Icc.mpr (by omega)
  · rw [card_image_of_injective _ p.inj]

theorem Perm7.lift_inj {e : ℕ → ℕ} (p : Perm7 e) : Function.Injective (lift3 e) := by
  intro x y eq
  exact Prod.ext (p.inj (congrArg Prod.fst eq))
    (Prod.ext (p.inj (congrArg (fun t => t.2.1) eq))
      (p.inj (congrArg (fun t => t.2.2) eq)))

theorem Perm7.mapMatch {e : ℕ → ℕ} (p : Perm7 e)
    {base : Finset ℕ} (onto : base.image e = base)
    {M : Finset Cell} (h : Match M base) : Match (M.image (lift3 e)) base := by
  have left : Prod.fst ∘ lift3 e = e ∘ Prod.fst := rfl
  have mid : (fun t => t.2.1) ∘ lift3 e = e ∘ (fun t => t.2.1) := rfl
  have last : (fun t => t.2.2) ∘ lift3 e = e ∘ (fun t => t.2.2) := rfl
  refine ⟨by rw [card_image_of_injective _ p.lift_inj,h.1],?_,?_,?_⟩
  · rw [image_image,left,← image_image,h.2.1,onto]
  · rw [image_image,mid,← image_image,h.2.2.1,onto]
  · rw [image_image,last,← image_image,h.2.2.2,onto]

theorem Perm7.rename {e : ℕ → ℕ} (p : Perm7 e) : Rename (lift3 e) := by
  have ne (i : ℕ) : e i ≠ 0 ↔ i ≠ 0 :=
    ⟨fun g h => g (h ▸ p.zero),fun g h => g (p.inj (h.trans p.zero.symm))⟩
  refine ⟨p.lift_inj, by simp [lift3,p.zero], ?_, ?_,fun M h => p.mapMatch p.onto h⟩
  · intro x
    simp only [regular,lift3,ne]
  · intro x y h
    rcases h with a|b|c
    · exact Or.inl (p.inj a)
    · exact Or.inr (Or.inl (p.inj b))
    · exact Or.inr (Or.inr (p.inj c))

theorem Perm7.transfer {e : ℕ → ℕ} (p : Perm7 e) {H G : Cell → Prop}
    (h : Many H) (maps : ∀ x, H x → G (lift3 e x)) : Many G := by
  obtain ⟨B,card,rows,avoid⟩ := h
  have inj : Function.Injective (fun M : Finset Cell => M.image (lift3 e)) := by
    apply Function.LeftInverse.injective (g := fun N => N.image (Function.invFun (lift3 e)))
    intro M
    change (M.image (lift3 e)).image (Function.invFun (lift3 e)) = M
    rw [Finset.image_image]
    exact (image_congr (g := id)
      (fun x _ => Function.leftInverse_invFun p.lift_inj x)).trans image_id
  refine ⟨B.image (fun m => m.image (lift3 e)),by rw [card_image_of_injective _ inj,card],?_,?_⟩
  · intro M hM
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hM
    refine ⟨p.mapMatch p.onto6 (rows _ hm).1,?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact maps y ((rows _ hm).2 y hy)
  · intro x
    by_cases h : ∃ y, lift3 e y = x
    · obtain ⟨y,rfl⟩ := h
      obtain ⟨m,hm,miss⟩ := avoid y
      refine ⟨_,mem_image_of_mem _ hm,?_⟩
      intro mem
      obtain ⟨z,hz,eq⟩ := mem_image.mp mem
      exact miss (p.lift_inj eq ▸ hz)
    · obtain ⟨m,hm,_⟩ := avoid x
      refine ⟨_,mem_image_of_mem _ hm,?_⟩
      intro mem
      obtain ⟨z,_,eq⟩ := mem_image.mp mem
      exact h ⟨z,eq⟩

theorem Perm7.change {e : ℕ → ℕ} (p : Perm7 e)
    {r : Pattern} {u v : ℕ → G} (h : Realised r u)
    (he : ∀ l ∈ [r.1,r.2.1,r.2.2], ∀ i, i < 7 → atLabel v l (e i) = atLabel u l i)
    (sum : (r.1.map (W25I.eval v)).sum =
      (r.2.1.map (W25I.eval v)).sum + (r.2.2.map (W25I.eval v)).sum) : Realised r v := by
  have ah : ∀ x, Hit r u x → Hit r v (lift3 e x) := by
    intro x hx
    obtain ⟨a,b,c,d⟩ := hx
    refine ⟨p.maps a,p.maps b,p.maps c,?_⟩
    simp only [lift3,he r.1 (by simp) _ a,he r.2.1 (by simp) _ b,he r.2.2 (by simp) _ c,d]
  refine ⟨?_,sum,p.transfer h.five (fun x hx => ⟨(p.rename.reg x).mpr hx.1,ah x hx.2⟩),
    h.stars.relabel p.rename ah⟩
  intro l hl i hi j hj eq
  obtain ⟨a,ha,rfl⟩ := mem_image.mp (p.onto.symm ▸ hi : i ∈ (range 7).image e)
  obtain ⟨b,hb,rfl⟩ := mem_image.mp (p.onto.symm ▸ hj : j ∈ (range 7).image e)
  rw [he l hl a (mem_range.mp ha),he l hl b (mem_range.mp hb)] at eq
  exact congrArg e (h.inj l hl ha hb eq)

end
end W25Q

namespace W25Q
open W25I W25S W25M Finset

def p4 : Pattern := ([-5,-4,1,2,4,5],[-5,-4,1,3,4,5],[-5,-4,-3,2,4,5])
def first₄ : List Cell := [(2,1,1),(3,1,1),(3,1,2)]

abbrev Switch := List ℕ × ℤ × ℤ

def sigma (s : Switch) : ℕ → ℕ := remap (0::1::2::s.1) 0

def code4 (l : List ℤ) (i : ℕ) : ℤ := ((0::l)[i]?).getD 0

def rename4 (s : Switch) (z : ℤ) : ℤ :=
  if z = 4 then s.2.1 else if z = -4 then -s.2.1 else
  if z = 5 then s.2.2 else if z = -5 then -s.2.2 else z

def signed4 (s : Switch) : Bool :=
  permTest (sigma s) && decide (s.2.1 ∈ ([4,-4,5,-5] : List ℤ)) &&
    decide (s.2.2 ∈ ([4,-4,5,-5] : List ℤ)) &&
    [p4.1,p4.2.1,p4.2.2].all (fun l => (List.range 7).all fun i =>
      rename4 s (code4 l (sigma s i)) == code4 l i)

def orbits4 : List Switch := [
  ([0,1,2,3,4,5,6],4,5),
  ([0,6,2,3,4,5,1],4,-5),
  ([0,1,5,3,4,2,6],-4,5),
  ([0,6,5,3,4,2,1],-4,-5),
  ([0,2,1,3,4,6,5],5,4),
  ([0,2,6,3,4,1,5],5,-4),
  ([0,5,1,3,4,6,2],-5,4),
  ([0,5,6,3,4,1,2],-5,-4)]

def signed (i : ℕ) : Prop := i = 1 ∨ i = 2 ∨ i = 5 ∨ i = 6

def owned (i : ℕ) : Bool := i == 1 || i == 2 || i == 5 || i == 6
theorem owned_iff (i : ℕ) : owned i = true ↔ signed i := by simp [owned,signed,or_assoc]

def eligible (i j k : ℕ) : Bool :=
  owned j && owned k && j+k != 7 &&
    (i == 3 || owned i && j == k && i != j && i+j != 7)

set_option maxRecDepth 4096 in
theorem computed4 :
    (List.range 7).all (fun i => (List.range 7).all fun j => (List.range 7).all fun k =>
      !eligible i j k || orbits4.any fun s =>
        signed4 s && first₄.contains (lift3 (sigma s) (i,j,k))) = true := by
  decide +kernel

noncomputable section
def generate (u : ℕ → G) (s : Switch) (i : ℕ) : G :=
  if i = 4 then W25I.eval u s.2.1 else if i = 5 then W25I.eval u s.2.2 else u i

def lookup4 (u : ℕ → G) (z : ℤ) : G :=
  if z = 0 then 0 else W25I.eval u z

theorem neg4 (u : ℕ → G) (z : ℤ) (h : z ∈ ([4,-4,5,-5] : List ℤ)) :
    W25I.eval u (-z) = -W25I.eval u z := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> norm_num [W25I.eval]

theorem eval4 (u : ℕ → G) (s : Switch)
    (a : s.2.1 ∈ ([4,-4,5,-5] : List ℤ)) (b : s.2.2 ∈ ([4,-4,5,-5] : List ℤ))
    (z : ℤ) (hz : -5 ≤ z ∧ z ≤ 5) :
    lookup4 (generate u s) z = lookup4 u (rename4 s z) := by
  have na : s.2.1 ≠ 0 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at a
    omega
  have nb : s.2.2 ≠ 0 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at b
    omega
  obtain ⟨lo,hi⟩ := hz
  interval_cases z <;> norm_num [lookup4,rename4,na,nb]
  all_goals first
    | exact (neg4 u _ b).symm
    | exact (neg4 u _ a).symm
    | rfl

theorem label4 (u : ℕ → G) (l : List ℤ) (hl : l ∈ [p4.1,p4.2.1,p4.2.2])
    (i : ℕ) (hi : i < 7) :
    atLabel u l i = lookup4 u (code4 l i) ∧ -5 ≤ code4 l i ∧ code4 l i ≤ 5 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl <;> interval_cases i <;> exact ⟨rfl,by decide⟩

theorem perm4 (u : ℕ → G) (s : Switch) (h : signed4 s = true) (g : Realised p4 u) :
    Realised p4 (generate u s) ∧ ∀ x, Hit p4 u x → Hit p4 (generate u s) (lift3 (sigma s) x) := by
  simp only [signed4,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨⟨⟨hp,a⟩,b⟩,code⟩ := h
  obtain ⟨z,inj,on⟩ := permTest_use (c := 0::1::2::s.1) (j := 0) hp
  have e : Perm7 (sigma s) := ⟨z,inj,on⟩
  have corr : ∀ l ∈ [p4.1,p4.2.1,p4.2.2], ∀ i, i < 7 →
      atLabel (generate u s) l (sigma s i) = atLabel u l i := by
    intro l hl i hi
    obtain ⟨new,bounds⟩ := label4 (generate u s) l hl _ (e.maps hi)
    rw [new,eval4 u s a b _ bounds,code l hl i hi,(label4 u l hl i hi).1]
  refine ⟨e.change g corr ?_,?_⟩
  · norm_num [p4,W25I.eval]
    abel
  · intro x hx
    obtain ⟨i,j,k,H⟩ := hx
    refine ⟨e.maps i,e.maps j,e.maps k,?_⟩
    simp only [lift3,corr p4.1 (by simp) _ i,corr p4.2.1 (by simp) _ j,
      corr p4.2.2 (by simp) _ k,H]

def marks (M : Finset Cell) (f : Cell → ℕ) : Finset Cell :=
  M.filter (fun x => f x = 3 ∨ f x = 4)

theorem mark_card {M : Finset Cell} (six : M.card = 6)
    {f : Cell → ℕ} (map : M.image f = Icc 1 6) : (marks M f).card ≤ 2 := by
  have inj : Set.InjOn f (M : Set Cell) :=
    card_image_iff.mp (by rw [map,six];decide)
  have sub : (marks M f).image f ⊆ ({3,4} : Finset ℕ) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    simpa only [mem_insert,mem_singleton] using (mem_filter.mp hx).2
  have bound := card_le_card sub
  rw [card_image_of_injOn (inj.mono (show ↑(marks M f) ⊆ (M : Set Cell) from
    fun _ hx => (mem_filter.mp hx).1))] at bound
  exact bound.trans (by decide)

theorem match4 {u : ℕ → G} (g : Realised p4 u) :
    ∃ i j k, (i = 3 ∨ signed i) ∧ signed j ∧ signed k ∧ Hit p4 u (i,j,k) := by
  obtain ⟨B,_,all,avoid⟩ := g.five
  obtain ⟨M,hm,_⟩ := avoid (0,0,0)
  obtain ⟨matchM,regularM⟩ := all _ hm
  have size : M.card = 6 := matchM.1.trans (by decide)
  let X := marks M Prod.fst
  let Y := marks M (fun t => t.2.1)
  let Z := marks M (fun t => t.2.2)
  have a : X.card ≤ 2 := mark_card size matchM.2.1
  have b : Y.card ≤ 2 := mark_card size matchM.2.2.1
  have c : Z.card ≤ 2 := mark_card size matchM.2.2.2
  have valid (t : Cell) (ht : t ∈ M) :
      (t ∉ X → signed t.1) ∧ (t ∉ Y → signed t.2.1) ∧ (t ∉ Z → signed t.2.2) := by
    obtain ⟨⟨x,y,z⟩,x',y',z',_⟩ := regularM t ht
    simp only [X,Y,Z,marks,mem_filter,ht,true_and,signed]
    omega
  by_cases sub : M ⊆ X ∪ (Y ∪ Z)
  · obtain ⟨t,ht,eq⟩ := W25M.cover matchM 0 3 (by decide) (by decide)
    change t.1 = 3 at eq
    have xt : t ∈ X := mem_filter.mpr ⟨ht,Or.inl eq⟩
    have yz : t ∉ Y ∪ Z := by
      intro h
      have pos := card_pos.mpr
        (show (X ∩ (Y ∪ Z)).Nonempty from ⟨_,mem_inter.mpr ⟨xt,h⟩⟩)
      have := card_union_add_card_inter X (Y ∪ Z)
      have := card_union_le Y Z
      have := card_le_card sub
      omega
    exact ⟨t.1,t.2.1,t.2.2,Or.inl eq,
      (valid t ht).2.1 (fun h => yz (mem_union_left _ h)),
      (valid t ht).2.2 (fun h => yz (mem_union_right _ h)),(regularM _ ht).2⟩
  · obtain ⟨t,ht,nt⟩ := not_subset.mp sub
    simp only [mem_union,not_or] at nt
    obtain ⟨x,y,z⟩ := valid t ht
    exact ⟨t.1,t.2.1,t.2.2,Or.inr (x nt.1),y nt.2.1,z nt.2.2,(regularM _ ht).2⟩

theorem signed.bound {i : ℕ} (h : signed i) : i < 7 ∧ i ≠ 0 := by
  unfold signed at h
  omega

abbrev lab4 (u : ℕ → G) (i : ℕ) := atLabel u p4.1 i

theorem signed.second {i : ℕ} (h : signed i) (u : ℕ → G) :
    atLabel u p4.2.1 i = lab4 u i := by
  rcases h with rfl|rfl|rfl|rfl <;> rfl

theorem signed.third {i : ℕ} (h : signed i) (u : ℕ → G) :
    atLabel u p4.2.2 i = lab4 u i := by
  rcases h with rfl|rfl|rfl|rfl <;> rfl

theorem lab_ne {u : ℕ → G} (g : Realised p4 u) {i : ℕ} (hi : i < 7) (nz : i ≠ 0) :
    lab4 u i ≠ 0 :=
  fun h => nz (g.inj p4.1 (by simp) (mem_range.mpr hi) (show 0 ∈ range 7 by decide) h)

theorem signed.opposite {i : ℕ} (hi : signed i) (u : ℕ → G) {j : ℕ} (h : i + j = 7) :
    lab4 u i + lab4 u j = 0 := by
  rcases hi with rfl|rfl|rfl|rfl
  · have : j = 6 := by omega
    subst j; exact neg_add_cancel (u 5)
  · have : j = 5 := by omega
    subst j; exact neg_add_cancel (u 4)
  · have : j = 2 := by omega
    subst j; exact add_neg_cancel (u 4)
  · have : j = 1 := by omega
    subst j; exact add_neg_cancel (u 5)

theorem triple_zero {x : G} (h : x + x + x = 0) : x = 0 := by
  have p := congrArg Prod.fst h
  have q := congrArg Prod.snd h
  simp only [Prod.fst_add,Prod.fst_zero] at p
  simp only [Prod.snd_add,Prod.snd_zero] at q
  exact Prod.ext (show x.1 = 0 by linarith)
    ((by decide : ∀ t : ZMod 2, t + t + t = 0 → t = 0) x.2 q)

theorem canonical₄ (u : ℕ → G) (h : Realised p4 u) :
    ∃ v, Realised p4 v ∧ ∃ x ∈ first₄, Hit p4 v x := by
  have use (i j k : ℕ) (a : i < 7) (b : signed j) (c : signed k)
      (eq : lab4 u i = lab4 u j + lab4 u k)
      (test : eligible i j k = true) : ∃ v, Realised p4 v ∧ ∃ x ∈ first₄, Hit p4 v x := by
    have hit : Hit p4 u (i,j,k) := by
      refine ⟨a,b.bound.1,c.bound.1,?_⟩
      change lab4 u i = atLabel u p4.2.1 j + atLabel u p4.2.2 k
      rw [b.second,c.third,eq]
    have q := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp computed4 i
      (List.mem_range.mpr a)) j (List.mem_range.mpr b.bound.1)) k (List.mem_range.mpr c.bound.1)
    simp only [test,Bool.not_true,Bool.false_or,List.any_eq_true,Bool.and_eq_true,
       List.contains_iff_mem] at q
    obtain ⟨s,_,vs,fc⟩ := q
    obtain ⟨v,link⟩ := perm4 u s vs h
    exact ⟨_,v,_,fc,link _ hit⟩
  have dbl (i j : ℕ) (a : signed i) (b : signed j)
      (eq : lab4 u i = lab4 u j + lab4 u j) :
      ∃ v, Realised p4 v ∧ ∃ x ∈ first₄, Hit p4 v x := by
    have nz := lab_ne h b.bound.1 b.bound.2
    have ne : i ≠ j := by
      rintro rfl
      exact nz (add_eq_left.mp eq.symm)
    have opp : i + j ≠ 7 := by
      intro bad
      have q := a.opposite u bad
      rw [eq] at q
      exact nz (triple_zero q)
    apply use i j j a.bound.1 b b eq
    simp only [eligible,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,owned_iff]
    exact ⟨⟨⟨b,b⟩,by omega⟩,Or.inr ⟨⟨⟨a,True.intro⟩,ne⟩,opp⟩⟩
  obtain ⟨i,j,k,a,b,c,hi,hj,hk,eq⟩ := match4 h
  change i < 7 at hi
  change lab4 u i = atLabel u p4.2.1 j + atLabel u p4.2.2 k at eq
  rw [b.second,c.third] at eq
  have non : j + k ≠ 7 := by
    intro bad
    have nz : i ≠ 0 := a.elim (by omega) (fun f => f.bound.2)
    exact lab_ne h hi nz (eq.trans (b.opposite u bad))
  rcases a with e|a
  · apply use i j k hi b c eq
    simp only [eligible,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,owned_iff]
    exact ⟨⟨⟨b,c⟩,non⟩,Or.inl e⟩
  have ij : i ≠ j := by
    rintro rfl
    exact lab_ne h c.bound.1 c.bound.2 (add_eq_left.mp eq.symm)
  have ik : i ≠ k := by
    rintro rfl
    exact lab_ne h b.bound.1 b.bound.2 (add_eq_right.mp eq.symm)
  have cases : j = k ∨ i + j = 7 ∨ i + k = 7 := by
    unfold signed at a b c
    omega
  rcases cases with rfl|j'|k'
  · exact dbl i j a b eq
  · apply dbl k i c a
    calc
      _ = lab4 u i + (lab4 u j + lab4 u k) := by rw [← add_assoc,a.opposite u j',zero_add]
      _ = lab4 u i + lab4 u i := by rw [← eq]
  · apply dbl j i b a
    calc
      _ = (lab4 u j + lab4 u k) + lab4 u i := by
        rw [add_assoc,add_comm (lab4 u k),a.opposite u k',add_zero]
      _ = lab4 u i + lab4 u i := by rw [← eq]

end
end W25Q
end

section
namespace W25Q
open W25S W25I W25M Finset

theorem renPerm {c : List ℕ} (h : renTest c = true) (i : ℕ) (hi : i < 3) :
    readC c i < 3 ∧ Perm7 (remap c i) := by
  simp only [renTest,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
    List.any_eq_true,beq_iff_eq] at h
  obtain ⟨z,a,b⟩ := permTest_use (h i hi).2
  exact ⟨(h i hi).1.1,z,a,b⟩

theorem smallmatch {c : List ℕ} (h : renTest c = true) {M : Finset Cell}
    (m : Match M (Icc 1 6)) : Match (M.image (move c)) (Icc 1 6) := by
  have proj (i : ℕ) (hi : i < 3) :
      (M.image (move c)).image (atCol i) = Icc 1 6 := by
    obtain ⟨hj,perm⟩ := renPerm h i hi
    have source (j : ℕ) (hj : j < 3) : M.image (atCol j) = Icc 1 6 := by
      interval_cases j
      · exact m.2.1
      · exact m.2.2.1
      · exact m.2.2.2
    have eq : atCol i ∘ move c = remap c i ∘ atCol (readC c i) :=
      funext fun x => move_col c x i hi
    rw [image_image,eq,← image_image,source _ hj,perm.onto6]
  exact ⟨by rw [card_image_of_injective _ (renTest_use h).inj,m.1],
    proj 0 (by decide), proj 1 (by decide), proj 2 (by decide)⟩

theorem renMany {c : List ℕ} (hr : renTest c = true)
    {H G : Cell → Prop} (h : Many H) (maps : ∀ x, H x → G (move c x)) : Many G := by
  obtain ⟨B,card,rows,avoid⟩ := h
  have lin := (renTest_use hr).inj
  have inj : Function.Injective (fun M : Finset Cell => M.image (move c)) := by
    apply Function.LeftInverse.injective (g := fun N => N.image (Function.invFun (move c)))
    intro M
    change (M.image (move c)).image (Function.invFun (move c)) = M
    rw [Finset.image_image]
    exact (image_congr (g := id)
      (fun x _ => Function.leftInverse_invFun lin x)).trans image_id
  refine ⟨B.image (fun m => m.image (move c)),by rw [card_image_of_injective _ inj,card],?_,?_⟩
  · intro M hM
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hM
    refine ⟨smallmatch hr (rows _ hm).1,?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact maps y ((rows _ hm).2 y hy)
  · intro x
    by_cases h : ∃ y, move c y = x
    · obtain ⟨y,rfl⟩ := h
      obtain ⟨m,hm,miss⟩ := avoid y
      refine ⟨_,mem_image_of_mem _ hm,?_⟩
      intro mem
      obtain ⟨z,hz,eq⟩ := mem_image.mp mem
      exact miss (lin eq ▸ hz)
    · obtain ⟨m,hm,_⟩ := avoid x
      refine ⟨_,mem_image_of_mem _ hm,?_⟩
      intro mem
      obtain ⟨z,_,eq⟩ := mem_image.mp mem
      exact h ⟨z,eq⟩

def axisCode (p : Pattern) (i j : ℕ) : ℤ :=
  if i = 0 then -code4 p.1 j else if i = 1 then code4 p.2.1 j else code4 p.2.2 j

def prog (f : List ℤ) (j : ℕ) : ℤ := (f[j]?).getD 0

def renameC (f : List ℤ) (z : ℤ) : ℤ :=
  if z = 0 then 0 else if z < 0 then -prog f z.natAbs else prog f z.natAbs

def cyclic (c : List ℕ) : Bool :=
  let r := (readC c 0,readC c 1,readC c 2)
  r == (0,1,2) || r == (1,2,0) || r == (2,0,1)

def validC (p : Pattern) (f : List ℤ) (c : List ℕ) : Bool :=
  renTest c && cyclic c &&
  ((List.range 6).all fun j => decide (-5 ≤ prog f j ∧ prog f j ≤ 5)) &&
  (List.range 3).all (fun i => (List.range 7).all fun j =>
    renameC f (axisCode p i (remap c i j)) == axisCode p (readC c i) j)

noncomputable section

structure Chart (p : Pattern) : Prop where
  lab : ∀ (u : ℕ → W25I.G) l, l ∈ [p.1,p.2.1,p.2.2] → ∀ i, i < 7 →
    atLabel u l i = lookup4 u (code4 l i) ∧ -5 ≤ code4 l i ∧ code4 l i ≤ 5
  sum : ∀ u : ℕ → W25I.G, (p.1.map (W25I.eval u)).sum =
    (p.2.1.map (W25I.eval u)).sum + (p.2.2.map (W25I.eval u)).sum

variable {p : Pattern} {u : ℕ → W25I.G} {c : List ℕ} {f : List ℤ}

theorem negVal (u : ℕ → W25I.G) (z : ℤ) (h : -5 ≤ z ∧ z ≤ 5) :
    lookup4 u (-z) = -lookup4 u z := by
  obtain ⟨_,_⟩ := h
  interval_cases z <;> norm_num [lookup4,W25I.eval]

def makeU (u : ℕ → W25I.G) (f : List ℤ) (i : ℕ) := lookup4 u (prog f i)

theorem readVal (u : ℕ → W25I.G) (f : List ℤ)
    (b : ∀ i, i < 6 → -5 ≤ prog f i ∧ prog f i ≤ 5) (z : ℤ)
    (h : -5 ≤ z ∧ z ≤ 5) :
    lookup4 (makeU u f) z = lookup4 u (renameC f z) := by
  obtain ⟨_,_⟩ := h
  interval_cases z <;> first
    | exact (negVal u _ (b 5 (by decide))).symm
    | exact (negVal u _ (b 4 (by decide))).symm
    | exact (negVal u _ (b 3 (by decide))).symm
    | exact (negVal u _ (b 2 (by decide))).symm
    | exact (negVal u _ (b 1 (by decide))).symm
    | rfl

def look (p : Pattern) (u : ℕ → W25I.G) (i j : ℕ) := lookup4 u (axisCode p i j)

theorem Chart.bounds (hp : Chart p) {i j : ℕ} (hi : i < 3) (hj : j < 7) :
    -5 ≤ axisCode p i j ∧ axisCode p i j ≤ 5 := by
  have s := hp.lab (fun _ => 0)
  interval_cases i
  · have a := (s _ (List.mem_cons_self) _ hj).2
    change -5 ≤ -code4 p.1 j ∧ -code4 p.1 j ≤ 5
    omega
  · exact (s p.2.1 (by simp) _ hj).2
  · exact (s p.2.2 (by simp) _ hj).2

theorem Chart.main0 (hp : Chart p) (u : ℕ → W25I.G) {j} (hj : j < 7) :
    look p u 0 j = -atLabel u p.1 j := by
  obtain ⟨e,b⟩ := hp.lab u p.1 (by simp) j hj
  rw [e]
  exact negVal _ _ b

theorem Chart.main1 (hp : Chart p) (u : ℕ → W25I.G) {j} (hj : j < 7) :
    look p u 1 j = atLabel u p.2.1 j :=
  (hp.lab u p.2.1 (by simp) j hj).1.symm

theorem Chart.main2 (hp : Chart p) (u : ℕ → W25I.G) {j} (hj : j < 7) :
    look p u 2 j = atLabel u p.2.2 j :=
  (hp.lab u p.2.2 (by simp) j hj).1.symm

theorem Chart.one (hp : Chart p) (h : Realised p u) (i : ℕ) (hi : i < 3) :
    Set.InjOn (look p u i) ↑(range 7) := by
  intro j hj k hk eq
  interval_cases i
  · rw [hp.main0 _ (mem_range.mp hj),hp.main0 _ (mem_range.mp hk),neg_inj] at eq
    exact h.inj _ (by simp) hj hk eq
  · rw [hp.main1 _ (mem_range.mp hj),hp.main1 _ (mem_range.mp hk)] at eq
    exact h.inj _ (by simp) hj hk eq
  · rw [hp.main2 _ (mem_range.mp hj),hp.main2 _ (mem_range.mp hk)] at eq
    exact h.inj _ (by simp) hj hk eq

def total (p : Pattern) (u : ℕ → W25I.G) (x : Cell) :=
  look p u 0 x.1 + look p u 1 x.2.1 + look p u 2 x.2.2

theorem Chart.eq (hp : Chart p) (u : ℕ → W25I.G) (x : Cell)
    (a : x.1 < 7) (b : x.2.1 < 7) (d : x.2.2 < 7) :
    Hit p u x ↔ total p u x = 0 := by
  simp only [Hit,a,b,d,true_and,total,hp.main0 u a,hp.main1 u b,hp.main2 u d,add_assoc]
  constructor
  · intro eq
    rw [← eq,neg_add_cancel]
  · intro eq
    symm
    apply add_left_cancel (a := -atLabel u p.1 x.1)
    rw [eq,neg_add_cancel]

theorem Chart.change (hp : Chart p) (hu : Realised p u) (ok : validC p f c = true) :
    Realised p (makeU u f) := by
  simp only [validC,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq,
    beq_iff_eq] at ok
  obtain ⟨⟨⟨r,cy⟩,small⟩,agree⟩ := ok
  have map (i) (hi : i < 3) (j) (hj : j < 7) :
      look p (makeU u f) i (remap c i j) = look p u (readC c i) j := by
    unfold look
    rw [readVal u f small _ (hp.bounds hi ((renPerm r i hi).2.maps hj)),agree i hi j hj]
  have inj (i) (hi : i < 3) : Set.InjOn (look p (makeU u f) i) ↑(range 7) := by
    intro j hj k hk eq
    obtain ⟨si,m⟩ := renPerm r i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (m.onto.symm ▸ hj : j ∈ (range 7).image (remap c i))
    obtain ⟨b,hb,rfl⟩ := mem_image.mp (m.onto.symm ▸ hk : k ∈ (range 7).image (remap c i))
    rw [map i hi a (mem_range.mp ha),map i hi b (mem_range.mp hb)] at eq
    exact congrArg _ (hp.one hu _ si ha hb eq)
  have edges (x) (hx : Hit p u x) : Hit p (makeU u f) (move c x) := by
    have from_col (i : ℕ) (hi : i < 3) : atCol (readC c i) x < 7 := by
      have bound := (renPerm r i hi).1
      generalize readC c i = j at *
      interval_cases j
      · exact hx.1
      · exact hx.2.1
      · exact hx.2.2.1
    have smallmove (i : ℕ) (hi : i < 3) :
        atCol i (move c x) < 7 := by
      rw [move_col _ _ i hi]
      exact (renPerm r i hi).2.maps (from_col i hi)
    apply (hp.eq _ _ (smallmove 0 (by decide)) (smallmove 1 (by decide))
      (smallmove 2 (by decide))).mpr
    have s := (hp.eq _ _ hx.1 hx.2.1 hx.2.2.1).mp hx
    unfold total at s ⊢
    simp only [move,map 0 (by decide) _ (from_col 0 (by decide)),
      map 1 (by decide) _ (from_col 1 (by decide)),map 2 (by decide) _ (from_col 2 (by decide))]
    simp only [cyclic,Bool.or_eq_true,beq_iff_eq,Prod.mk.injEq] at cy
    rcases cy with ((⟨i,j,k⟩|⟨i,j,k⟩)|⟨i,j,k⟩) <;> rw [i,j,k]
    · exact s
    · change look p u 1 x.2.1 + look p u 2 x.2.2 + look p u 0 x.1 = 0
      rwa [add_comm,← add_assoc]
    · change look p u 2 x.2.2 + look p u 0 x.1 + look p u 1 x.2.1 = 0
      rwa [add_assoc,add_comm]
  refine ⟨?_,hp.sum _,renMany r hu.five (fun x hx =>
    ⟨((renTest_use r).reg x).mpr hx.1,edges x hx.2⟩),hu.stars.relabel (renTest_use r) edges⟩
  intro l hl j hj k hk eq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl
  · apply inj 0 (by decide) hj hk
    rw [hp.main0 _ (mem_range.mp hj),hp.main0 _ (mem_range.mp hk),eq]
  · apply inj 1 (by decide) hj hk
    rw [hp.main1 _ (mem_range.mp hj),hp.main1 _ (mem_range.mp hk),eq]
  · apply inj 2 (by decide) hj hk
    rw [hp.main2 _ (mem_range.mp hj),hp.main2 _ (mem_range.mp hk),eq]

end
end W25Q
end

section
namespace W25Q
open W25I W25S W25M Finset

def p15 : Pattern := ([-4,-3,1,2,3,4],[-4,-3,-2,1,2,3],[-3,-1,1,2,3,4])
def first₁₅ : List Cell := [(1,2,6),(2,5,5),(1,6,2),(1,3,5)]

def actions15 : List (List ℤ × List ℕ) := [
  ([0,1,2,3,4],[0,1,2,0,1,2,3,4,5,6,0,1,2,3,4,5,6,0,1,2,3,4,5,6]),
  ([0,1,2,-3,4],[0,1,2,0,1,5,3,4,2,6,0,1,6,3,4,5,2,0,5,2,3,4,1,6]),
  ([0,4,-1,3,-2],[1,2,0,0,3,5,1,4,6,2,0,2,5,3,1,6,4,0,3,5,4,6,1,2]),
  ([0,4,-1,-3,-2],[1,2,0,0,3,2,1,4,6,5,0,6,5,3,1,2,4,0,3,1,4,6,5,2]),
  ([0,-2,-4,3,1],[2,0,1,0,5,6,1,3,2,4,0,3,6,1,4,2,5,0,4,1,3,6,2,5]),
  ([0,-2,-4,-3,1],[2,0,1,0,2,6,1,3,5,4,0,3,2,1,4,6,5,0,4,5,3,6,2,1])]

abbrev Triple := ℤ × ℤ × ℤ

def terms (p : Pattern) (x : Cell) : Triple :=
  (axisCode p 0 x.1,axisCode p 1 x.2.1,axisCode p 2 x.2.2)

def xyz (a : ℤ → ℤ) (s : Triple) : Triple := (a s.1,a s.2.1,a s.2.2)

def bad3 (s : Triple) : Bool :=
  let (x,y,z) := s
  x == -y || x == -z || y == -z || (x == y && y == z)

def perm3 (a b : Triple) : Bool :=
  let (x,y,z) := a
  b == (x,y,z) || b == (x,z,y) || b == (y,x,z) || b == (y,z,x) ||
    b == (z,x,y) || b == (z,y,x)

def fit3 (p : Pattern) (f : List ℤ) (x y : Cell) : Bool :=
  let v := xyz (renameC f) (terms p y)
  perm3 (terms p x) v || perm3 (xyz Neg.neg (terms p x)) v

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
theorem reduce15 :
    ([1,2,3,4,5,6] : List ℕ).all (fun j => ([1,2,3,4,5,6] : List ℕ).all fun k =>
      let x := (2,j,k)
      bad3 (terms p15 x) || actions15.any fun a =>
        validC p15 a.1 a.2 && first₁₅.any (fit3 p15 a.1 x)) = true := by
  decide +kernel

theorem chart15 : Chart p15 := by
  constructor
  · intro u l hl i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl <;> interval_cases i <;> exact ⟨rfl,by decide⟩
  · intro u
    norm_num [p15,W25I.eval]
    abel

noncomputable section
variable {p : Pattern} {u : ℕ → G} {f : List ℤ} {c : List ℕ}

def trival (u : ℕ → G) (s : Triple) : G :=
  lookup4 u s.1 + lookup4 u s.2.1 + lookup4 u s.2.2

theorem perm3_zero {a b : Triple} (ok : perm3 a b = true) (zero : trival u a = 0) :
    trival u b = 0 := by
  obtain ⟨x,y,z⟩ := a
  simp only [perm3,Bool.or_eq_true,beq_iff_eq] at ok
  unfold trival at zero ⊢
  dsimp only at zero
  rcases ok with ((((rfl|rfl)|rfl)|rfl)|rfl)|rfl <;>
    dsimp only <;> exact Eq.trans (by abel) zero

theorem Chart.fit (chart : Chart p) (valid : validC p f c = true) (x y : Cell)
    (h : Hit p u x) (small : y.1 < 7 ∧ y.2.1 < 7 ∧ y.2.2 < 7)
    (ok : fit3 p f x y = true) : Hit p (makeU u f) y := by
  obtain ⟨s,t,r⟩ := small
  have bounds : ∀ j, j < 6 → -5 ≤ prog f j ∧ prog f j ≤ 5 := by
    simp only [validC,Bool.and_eq_true,List.all_eq_true,List.mem_range,
      decide_eq_true_eq] at valid
    exact valid.1.2
  have zero := (chart.eq u x h.1 h.2.1 h.2.2.1).mp h
  apply (chart.eq _ y s t r).mpr
  unfold total look
  rw [readVal u f bounds _ (chart.bounds (by decide : 0 < 3) s),
    readVal u f bounds _ (chart.bounds (by decide : 1 < 3) t),
    readVal u f bounds _ (chart.bounds (by decide : 2 < 3) r)]
  simp only [fit3,Bool.or_eq_true] at ok
  rcases ok with a|b
  · exact perm3_zero (u := u) a zero
  · apply perm3_zero (u := u) b
    simp only [trival,xyz,terms,negVal u _ (chart.bounds (by decide : 0 < 3) h.1),
      negVal u _ (chart.bounds (by decide : 1 < 3) h.2.1),
      negVal u _ (chart.bounds (by decide : 2 < 3) h.2.2.1)]
    unfold total look at zero
    exact Eq.trans (by abel) ((congrArg Neg.neg zero).trans neg_zero)

theorem Chart.reject (chart : Chart p) (g : Realised p u) {x : Cell}
    (h : Hit p u x) (reg : regular x) (bad : bad3 (terms p x) = true) : False := by
  have nz {i j : ℕ} (hi : i < 3) (hj : j < 7) (ne : j ≠ 0) :
      look p u i j ≠ 0 := by
    intro z
    apply ne
    apply chart.one g i hi (mem_range.mpr hj) (show 0 ∈ range 7 by decide)
    rw [z]
    interval_cases i <;> rfl
  have X := nz (by decide : 0 < 3) h.1 reg.1
  have Y := nz (by decide : 1 < 3) h.2.1 reg.2.1
  have Z := nz (by decide : 2 < 3) h.2.2.1 reg.2.2
  have zero := (chart.eq u x h.1 h.2.1 h.2.2.1).mp h
  unfold total look at zero
  simp only [bad3,terms,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at bad
  rcases bad with ((e|e)|e)|⟨a,b⟩
  · rw [e,negVal u _ (chart.bounds (by decide : 1 < 3) h.2.1),neg_add_cancel,zero_add] at zero
    exact Z zero
  · rw [e,negVal u _ (chart.bounds (by decide : 2 < 3) h.2.2.1),add_comm (-_),
      add_assoc,neg_add_cancel,add_zero] at zero
    exact Y zero
  · rw [e,negVal u _ (chart.bounds (by decide : 2 < 3) h.2.2.1),add_assoc,
      neg_add_cancel,add_zero] at zero
    exact X zero
  · rw [a,b] at zero
    exact Z (triple_zero zero)

theorem canonical₁₅ (u : ℕ → G) (h : Realised p15 u) :
    ∃ v, Realised p15 v ∧ ∃ x ∈ first₁₅, Hit p15 v x := by
  obtain ⟨x,_,⟨reg,hit⟩,_,_,h2,_⟩ := h.five.two 0 2 (by decide) (by decide)
  obtain ⟨i,j,k⟩ := x
  change i = 2 at h2
  subst i
  have mem (m : ℕ) (b : m < 7) (n : m ≠ 0) : m ∈ ([1,2,3,4,5,6] : List ℕ) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]; omega
  have q := List.all_eq_true.mp (List.all_eq_true.mp reduce15 j (mem j hit.2.1 reg.2.1)) k
    (mem k hit.2.2.1 reg.2.2)
  simp only [Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at q
  rcases q with bad|⟨⟨f,c⟩,_,valid,x,hx,ok⟩
  · exact (chart15.reject h hit reg bad).elim
  have bounds : x.1 < 7 ∧ x.2.1 < 7 ∧ x.2.2 < 7 := by
    simp only [first₁₅,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> decide
  exact ⟨_,chart15.change h valid,x,hx,chart15.fit valid _ _ hit bounds ok⟩

end
end W25Q
end

section
namespace W25M
open W25Q Finset

def choices (ℓ : List Cell) (x : ℕ) : List Cell :=
  ℓ.filter fun c => c.1 == x

def fits (c : Cell) (taken : List Cell) : Bool :=
  taken.all fun d => c.2.1 != d.2.1 && c.2.2 != d.2.2

def search (ℓ : List Cell) : List ℕ → List Cell → List (List Cell)
  | [], taken => [taken]
  | x :: xs, taken => (choices ℓ x).flatMap fun c =>
    if fits c taken then search ℓ xs (c :: taken) else []

def rows : List ℕ := [1,2,3,4,5,6]

def check (ℓ : List Cell) : Bool :=
  decide ((search ℓ rows []).length < 5)

private theorem search_complete (ℓ : List Cell) {M : Finset Cell}
    (m : Match M (Icc 1 6)) (sub : ∀ c ∈ M, c ∈ ℓ) (xs : List ℕ)
    (taken : List Cell) (nd : xs.Nodup)
    (bound : ∀ k ∈ xs, k ∈ Icc 1 6)
    (used : ∀ c ∈ taken, c ∈ M ∧ c.1 ∉ xs)
    (covering : ∀ c ∈ M, c ∈ taken ∨ c.1 ∈ xs) :
    ∃ l ∈ search ℓ xs taken, l.toFinset = M := by
  have ix : Set.InjOn Prod.fst (↑M : Set Cell) :=
    injOn_of_card_image_eq (by rw [m.2.1,m.1])
  have iy : Set.InjOn (fun c => c.2.1) (↑M : Set Cell) :=
    injOn_of_card_image_eq (by rw [m.2.2.1,m.1])
  have iz : Set.InjOn (fun c => c.2.2) (↑M : Set Cell) :=
    injOn_of_card_image_eq (by rw [m.2.2.2,m.1])
  induction xs generalizing taken with
  | nil =>
    refine ⟨taken,by simp [search],?_⟩
    ext c
    rw [List.mem_toFinset]
    exact ⟨fun h => (used c h).1,fun h => (covering c h).resolve_right (by simp)⟩
  | cons x xs ih =>
    have hx := bound x (by simp)
    rw [← m.2.1] at hx
    obtain ⟨c,hc,xc⟩ := mem_image.mp hx
    have fit : fits c taken = true := by
      refine List.all_eq_true.mpr fun d hd => ?_
      obtain ⟨dm,dn⟩ := used d hd
      have ne : c ≠ d := fun e => dn (by rw [← e,xc]; exact List.mem_cons_self)
      simp only [Bool.and_eq_true,bne_iff_ne]
      exact ⟨fun eq => ne (iy hc dm eq),fun eq => ne (iz hc dm eq)⟩
    obtain ⟨nx,nodup⟩ := List.nodup_cons.mp nd
    have used' : ∀ d ∈ c :: taken, d ∈ M ∧ d.1 ∉ xs := by
      intro d hd
      rcases List.mem_cons.mp hd with rfl | dt
      · exact ⟨hc,by rw [xc]; exact nx⟩
      · exact ⟨(used d dt).1,fun he => (used d dt).2 (List.mem_cons_of_mem _ he)⟩
    have covering' : ∀ d ∈ M, d ∈ c :: taken ∨ d.1 ∈ xs := by
      intro d hd
      rcases covering d hd with dt | dx
      · exact Or.inl (List.mem_cons_of_mem _ dt)
      rcases List.mem_cons.mp dx with dx | dx
      · exact Or.inl (List.mem_cons.mpr (Or.inl (ix hd hc (dx.trans xc.symm))))
      exact Or.inr dx
    obtain ⟨l,hl,e⟩ := ih (c :: taken) nodup
      (fun k hk => bound k (List.mem_cons_of_mem _ hk)) used' covering'
    refine ⟨l,?_,e⟩
    rw [search,List.mem_flatMap]
    refine ⟨c,List.mem_filter.mpr ⟨sub c hc,beq_iff_eq.mpr xc⟩,?_⟩
    simpa only [fit,if_true] using hl

theorem search_full (ℓ : List Cell) {M : Finset Cell}
    (m : Match M (Icc 1 6)) (sub : ∀ c ∈ M, c ∈ ℓ) :
    ∃ l ∈ search ℓ rows [], l.toFinset = M := by
  refine search_complete ℓ m sub rows [] (by decide) ?_ (by simp) ?_
  · intro k hk
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hk
    rw [mem_Icc]
    omega
  · intro c hc
    right
    have h := mem_image_of_mem Prod.fst hc
    rw [m.2.1,mem_Icc] at h
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false]
    omega

theorem no_many (ℓ : List Cell) {H : Cell → Prop} (sub : ∀ c, H c → c ∈ ℓ)
    (ok : check ℓ = true) : ¬ Many H := by
  rintro ⟨B,size,good,_⟩
  have incl : B ⊆ ((search ℓ rows []).map List.toFinset).toFinset := by
    intro M hm
    obtain ⟨m,h⟩ := good M hm
    exact List.mem_toFinset.mpr (List.mem_map.mpr (search_full ℓ m (fun c hc => sub c (h c hc))))
  have ct := (card_le_card incl).trans (List.toFinset_card_le _)
  rw [List.length_map,size] at ct
  exact (Nat.not_lt.mpr ct) (of_decide_eq_true ok)

end W25M
end

section
namespace W25S
open W25Q W25M W25I Finset
open scoped Classical
noncomputable section

structure Form where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  p : ℕ
deriving Inhabited

def tors : Form := ⟨0,0,0,0,0,32⟩
def emptyF : Form := ⟨0,0,0,0,0,0⟩
def coeff (i : ℤ) : Form :=
  if i=99 then tors else
  let k : ℤ := if i < 0 then -1 else 1
  match i.natAbs with
  | 1 => ⟨k,0,0,0,0,1⟩
  | 2 => ⟨0,k,0,0,0,2⟩
  | 3 => ⟨0,0,k,0,0,4⟩
  | 4 => ⟨0,0,0,k,0,8⟩
  | 5 => ⟨0,0,0,0,k,16⟩
  | _ => emptyF

namespace Form
variable (u : ℕ → G)
def plus (x y : Form) : Form :=
  ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d,x.e+y.e,x.p ^^^ y.p⟩
def minus (x y : Form) : Form :=
  ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d,x.e-y.e,x.p ^^^ y.p⟩
def parity (p : ℕ) : ZMod 2 :=
  (if p.testBit 0 then (u 1).2 else 0) + (if p.testBit 1 then (u 2).2 else 0) +
  (if p.testBit 2 then (u 3).2 else 0) + (if p.testBit 3 then (u 4).2 else 0) +
  (if p.testBit 4 then (u 5).2 else 0) + (if p.testBit 5 then 1 else 0)
def read (x : Form) : G :=
  (x.a*(u 1).1 + x.b*(u 2).1 + x.c*(u 3).1 + x.d*(u 4).1 + x.e*(u 5).1,
   parity u x.p)
theorem par_xor (x y : ℕ) :
    parity u (x ^^^ y) = parity u x + parity u y := by
  have h : ∀ (a b : Bool) (z : ZMod 2), (if a ^^ b then z else 0) =
      (if a then z else 0) + (if b then z else 0) := by decide
  simp only [parity,Nat.testBit_xor,h]
  abel
theorem read_plus (x y : Form) : (x.plus y).read u = x.read u + y.read u := by
  apply Prod.ext <;> simp only [plus,read,Prod.fst_add,Prod.snd_add,par_xor,Int.cast_add]
  ring
theorem read_minus (x y : Form) : (x.minus y).read u = x.read u - y.read u := by
  apply Prod.ext <;> simp only [minus,read,Prod.fst_sub,Prod.snd_sub,par_xor,Int.cast_sub]
  · ring
  · have h : ∀ x : ZMod 2, -x = x := by decide
    rw [sub_eq_add_neg,h]
theorem parity_zero : parity u 0 = 0 := by simp [parity]
@[simp] theorem read_emptyF : emptyF.read u = 0 := by
  apply Prod.ext <;> simp [read,emptyF,parity_zero]

@[simp] theorem read_tors : tors.read u = (0,1) := by
  have h : parity u 32 = 1 := by
    simp only [parity,show (32:ℕ).testBit 0 = false by decide,
      show (32:ℕ).testBit 1 = false by decide,show (32:ℕ).testBit 2 = false by decide,
      show (32:ℕ).testBit 3 = false by decide,show (32:ℕ).testBit 4 = false by decide,
      show (32:ℕ).testBit 5 = true by decide]
    simp
  simp [tors,read,h]
def small (i : ℤ) := i = 99 ∨ (1 ≤ i.natAbs ∧ i.natAbs ≤ 5)
theorem read_coeff (i : ℤ) (h : small i) : (coeff i).read u = W25I.eval u i := by
  have neg : ∀ x : ZMod 2, -x = x := by decide
  rcases h with rfl|h
  · rw [show coeff 99 = tors by rfl, read_tors]; rfl
  have b : -5 ≤ i ∧ i ≤ 5 := by omega
  obtain ⟨bl,br⟩ := b
  interval_cases i <;> first | omega | (apply Prod.ext <;>
    (norm_num [coeff,W25I.eval,read,parity,neg]; try simp +decide))
def get (x : Form) (i : ℕ) : ℤ := match i with
  | 0 => x.a
  | 1 => x.b
  | 2 => x.c
  | 3 => x.d
  | _ => x.e
def pivot (x : Form) : ℕ :=
  if x.a != 0 then 0 else if x.b != 0 then 1 else if x.c != 0 then 2
  else if x.d != 0 then 3 else 4
def scalar (x : Form) : ℤ := if x.get x.pivot == 0 then 1 else x.get x.pivot
def clear (x y : Form) : Form :=
  let k := x.scalar
  let l := y.get x.pivot
  let bit := x.p ^^^ (x.p &&& (x.p - 1))
  ⟨k*y.a-l*x.a,k*y.b-l*x.b,k*y.c-l*x.c,k*y.d-l*x.d,k*y.e-l*x.e,
    if y.p &&& bit == 0 then y.p else y.p ^^^ x.p⟩

theorem clear_read (x y : Form) (hx : x.read u = 0) :
    (x.clear y).read u = (x.scalar*(y.read u).1,(y.read u).2) := by
  have e : (x.read u).1 = 0 := congrArg Prod.fst hx
  have f : parity u x.p = 0 := congrArg Prod.snd hx
  apply Prod.ext
  · simp only [clear,read,Int.cast_sub,Int.cast_mul] at e ⊢
    linear_combination -(y.get x.pivot:ℝ) * e
  · simp only [clear,read]
    split
    · rfl
    · rw [par_xor,f,add_zero]
theorem scalar_ne (x : Form) : (x.scalar:ℝ) ≠ 0 := by
  unfold scalar
  split
  · simp
  · rename_i h; simpa using h

def follows (x y : Form) : Bool :=
  let k := x.scalar
  let l := y.get x.pivot
  (y.p == 0 || y.p == x.p) &&
    (k*y.a == l*x.a && k*y.b == l*x.b && k*y.c == l*x.c &&
      k*y.d == l*x.d && k*y.e == l*x.e)

theorem follows_read (x y : Form) (hx : x.read u = 0) (ok : x.follows y = true) :
    y.read u = 0 := by
  simp only [follows,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,and_assoc] at ok
  obtain ⟨hp,a,b,c,d,e⟩ := ok
  have z : (x.read u).1 = 0 := congrArg Prod.fst hx
  apply Prod.ext
  · apply mul_left_cancel₀ x.scalar_ne
    have eq : (x.scalar:ℝ)*(y.read u).1 = (y.get x.pivot:ℝ)*(x.read u).1 := by
      simp only [read,mul_add,← mul_assoc,← Int.cast_mul,a,b,c,d,e]
    rw [eq,z]; simp
  · change parity u y.p = 0
    rcases hp with h|h
    · rw [h,parity_zero]
    · rw [h];exact congrArg Prod.snd hx
end Form
end
end W25S



namespace W25S
open W25Q W25M W25I Finset
open scoped Classical
noncomputable section

abbrev Board := List Form × List Form × List Form
def row (t : Board) (i : ℕ) : List Form :=
  if i = 0 then t.1 else if i = 1 then t.2.1 else t.2.2
def elt (l : List Form) (i : ℕ) : Form := (l[i]?).getD emptyF
def entry (t : Board) (c : Cell) : Form :=
  (elt t.1 c.1).minus ((elt t.2.1 c.2.1).plus (elt t.2.2 c.2.2))
def HitAt (t : Board) (u : ℕ → G) (c : Cell) : Prop :=
  c.1 < 7 ∧ c.2.1 < 7 ∧ c.2.2 < 7 ∧ (entry t c).read u = 0
structure Valid (t : Board) (u : ℕ → G) : Prop where
  inj : ∀ i, Set.InjOn (fun j => (elt (row t i) j).read u) ↑(range 7)
  five : Many (fun c => regular c ∧ HitAt t u c)
  stars : Good (HitAt t u)
def push (t : Board) (x : Form) : Board :=
  (t.1.map x.clear,t.2.1.map x.clear,t.2.2.map x.clear)

variable {t : Board} {u : ℕ → G}
theorem push_read {x : Form} (h : x.read u = 0) (l : List Form) (j : ℕ) :
    (elt (l.map x.clear) j).read u = (x.scalar*((elt l j).read u).1,((elt l j).read u).2) := by
  unfold elt
  rw [List.getElem?_map]
  cases l[j]? with
  | none => simp; rfl
  | some y => exact Form.clear_read u x y h

theorem push_valid {x : Form} (h : x.read u = 0) (v : Valid t u) :
    Valid (push t x) u := by
  have eq : HitAt (push t x) u = HitAt t u := by
    funext c
    apply propext
    simp only [HitAt,entry,Form.read_minus,Form.read_plus,sub_eq_zero,push,push_read h]
    simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add,← mul_add,mul_right_inj' x.scalar_ne]
  refine ⟨?_,by rw [eq]; exact v.five,by rw [eq]; exact v.stars⟩
  intro i j hj k hk e
  have r : row (push t x) i = (row t i).map x.clear := by
    simp only [row,push]; split <;> first | rfl | split <;> rfl
  simp only [r,push_read h,Prod.mk.injEq,mul_right_inj' x.scalar_ne] at e
  exact v.inj i hj hk (Prod.ext e.1 e.2)

def forbid (t : Board) (i : ℕ) : Form :=
  if i % 7 = i / 7 % 7 then tors else
  let r := row t (i/49)
  (elt r (i%7)).minus (elt r (i/7%7))

theorem forbid_ne (v : Valid t u) (i : ℕ) : (forbid t i).read u ≠ 0 := by
  unfold forbid
  split
  · rw [Form.read_tors]
    exact fun e => one_ne_zero (α:=ZMod 2) (congrArg Prod.snd e)
  · rename_i n
    rw [Form.read_minus,ne_eq,sub_eq_zero]
    exact fun e => n (v.inj _ (mem_range.mpr (Nat.mod_lt _ (by decide)))
      (mem_range.mpr (Nat.mod_lt _ (by decide))) e)

def okLabel (i : ℤ) : Bool :=
  i == 99 || (1 ≤ i.natAbs && i.natAbs ≤ 5)
def initBoard (p : Pattern) : Board :=
  (emptyF :: p.1.map coeff,emptyF :: p.2.1.map coeff,emptyF :: p.2.2.map coeff)

theorem read_lab {s : List ℤ} (h : s.all okLabel = true) (j : ℕ) :
    (elt (emptyF :: s.map coeff) j).read u = atLabel u s j := by
  cases j with
  | zero => exact Form.read_emptyF u
  | succ j =>
    simp only [elt,atLabel,List.getElem?_cons_succ,List.getElem?_map]
    cases e : s[j]? with
    | none => exact Form.read_emptyF u
    | some i =>
      have t := List.all_eq_true.mp h i (List.mem_of_getElem? e)
      simp only [okLabel,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq] at t
      exact Form.read_coeff u i t

def addList (l : List ℤ) := l.foldr (fun i v => (coeff i).plus v) emptyF
theorem read_sum {s : List ℤ} (h : s.all okLabel = true) :
    (addList s).read u = (s.map (W25I.eval u)).sum := by
  induction s with
  | nil => exact Form.read_emptyF u
  | cons i s ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    have t := h.1
    simp only [okLabel,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq] at t
    change ((coeff i).plus (addList s)).read u = _
    rw [Form.read_plus,Form.read_coeff u i t,ih h.2,List.map_cons,List.sum_cons]
def beginBoard (p : Pattern) : Board :=
  push (initBoard p) ((addList p.1).minus ((addList p.2.1).plus (addList p.2.2)))
def okP (p : Pattern) : Bool :=
  p.1.all okLabel && p.2.1.all okLabel && p.2.2.all okLabel

theorem init_valid {p : Pattern} (ok : okP p = true) (v : Realised p u) :
    Valid (initBoard p) u ∧ Valid (beginBoard p) u := by
  simp only [okP,Bool.and_eq_true] at ok
  obtain ⟨⟨a,b⟩,c⟩ := ok
  have e : HitAt (initBoard p) u = Hit p u := by
    funext q
    simp only [HitAt,Hit,entry,initBoard,Form.read_minus,Form.read_plus,sub_eq_zero,
      read_lab a,read_lab b,read_lab c]
  have s : Valid (initBoard p) u := by
    refine ⟨?_,by rw [e]; exact v.five,by rw [e]; exact v.stars⟩
    intro i
    simp only [row,initBoard]
    split
    · simp only [read_lab a]; exact v.inj _ (by simp)
    split
    · simp only [read_lab b]; exact v.inj _ (by simp)
    · simp only [read_lab c]; exact v.inj _ (by simp)
  refine ⟨s,push_valid ?_ s⟩
  rw [Form.read_minus,Form.read_plus,sub_eq_zero,read_sum a,read_sum b,read_sum c]
  exact v.sum
end
end W25S
namespace W25S
open W25Q W25M W25I Finset
open scoped Classical
noncomputable section

def singles : List ℕ := [1,2,3,4,5,6]
def allCells (s : List ℕ) : List Cell := s.product (s.product s)
def plane (i j : ℕ) : List Cell :=
  if i = 0 then [j].product (singles.product singles)
  else if i = 1 then singles.product ([j].product singles)
  else singles.product (singles.product [j])

def idx (n : ℕ) : Cell := (n/49,n/7%7,n%7)
def victim (t : Board) (bs : List ℕ) (w : ℕ) : Form :=
  if w < 148 then forbid t w else
    match bs[w-148]? with
    | none => tors
    | some k => entry t (idx k)
def sweep (t : Board) (bs : List ℕ) : List Cell → ℕ → List Cell
  | [], _ => []
  | c::cs, z =>
    let rem := sweep t bs cs (z / 256)
    let w := z % 256
    if w != 0 && (entry t c).follows (victim t bs (w-1)) then rem else c::rem

def closeTable (t : Board) (i z : ℕ) (w bs : List ℕ) : Bool :=
  if i < 18 then (sweep t bs (plane (i/6) (i%6+1)) z).length ≤ 1
  else if i = 18 then W25M.check (sweep t bs (allCells singles) z)
  else W25Q.cert (sweep t bs (allCells (List.range 7)) z) w

inductive Plan where
  | branch (i z : ℕ) (w : List ℕ) (kids : List (ℕ × Plan))
def run : ℕ → Board → Plan → Bool
  | 0, _, _ => false
  | n+1, t, .branch i z w kids =>
    (kids.all fun q => run n (push t (entry t (idx q.1))) q.2) &&
      closeTable t i z w (kids.map Prod.fst)

variable {t : Board} {u : ℕ → G} {bs : List ℕ}
def Bans (t : Board) (u : ℕ → G) (bs : List ℕ) :=
  ∀ i ∈ bs, (entry t (idx i)).read u ≠ 0
theorem victim_ne (v : Valid t u) (b : Bans t u bs) (w : ℕ) :
    (victim t bs w).read u ≠ 0 := by
  unfold victim
  split
  · exact forbid_ne v _
  split
  · rw [Form.read_tors]
    exact fun e => one_ne_zero (α:=ZMod 2) (congrArg Prod.snd e)
  · rename_i e
    exact b _ (List.mem_of_getElem? e)

theorem keep (v : Valid t u) (b : Bans t u bs) {c : Cell} (h : HitAt t u c)
    {l : List Cell} (mem : c ∈ l) (z : ℕ) : c ∈ sweep t bs l z := by
  induction l generalizing z with
  | nil => contradiction
  | cons a l ih =>
    rw [sweep]
    split
    · rename_i ok
      rw [Bool.and_eq_true] at ok
      apply ih
      rcases List.mem_cons.mp mem with rfl|e
      · exact (victim_ne v b _ (Form.follows_read u _ _ h.2.2.2
          ok.2)).elim
      · exact e
    · rcases List.mem_cons.mp mem with rfl|e
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih e _)

theorem trip {c : Cell} {a b d : List ℕ} (x : c.1 ∈ a) (y : c.2.1 ∈ b) (z : c.2.2 ∈ d) :
    c ∈ a.product (b.product d) :=
  List.mem_product.mpr ⟨x,List.mem_product.mpr ⟨y,z⟩⟩

theorem smallParts {c : Cell} (h : regular c ∧ HitAt t u c) :
    c.1 ∈ singles ∧ c.2.1 ∈ singles ∧ c.2.2 ∈ singles := by
  have m (z : ℕ) (p : z ≠ 0) (q : z < 7) : z ∈ singles := by
    interval_cases z <;> first | contradiction | decide
  exact ⟨m _ h.1.1 h.2.1,m _ h.1.2.1 h.2.2.1,m _ h.1.2.2 h.2.2.2.1⟩

theorem ordinary {c : Cell} (h : regular c ∧ HitAt t u c) : c ∈ allCells singles :=
  trip (smallParts h).1 (smallParts h).2.1 (smallParts h).2.2

theorem this_plane {c : Cell} {i j : ℕ} (h : regular c ∧ HitAt t u c) (e : axis c i = j) :
    c ∈ plane i j := by
  obtain ⟨x,y,z⟩ := smallParts h
  subst j
  unfold plane axis
  split
  · exact trip (List.mem_singleton.mpr rfl) y z
  split
  · exact trip x (List.mem_singleton.mpr rfl) z
  · exact trip x y (List.mem_singleton.mpr rfl)

theorem close_no (v : Valid t u) (b : Bans t u bs) (i z : ℕ) (w : List ℕ)
    (ok : closeTable t i z w bs = true) : False := by
  unfold closeTable at ok
  split at ok
  · rename_i hi
    have k := Nat.mod_lt i (by decide : 0 < 6)
    obtain ⟨c,d,h,g,ne,x,y⟩ := v.five.two (i/6) (i%6+1) (by omega)
      (mem_Icc.mpr (by omega))
    let ls := sweep t bs (plane (i/6) (i%6+1)) z
    have lc : c ∈ ls := keep v b h.2 (this_plane h x) z
    have ld : d ∈ ls := keep v b g.2 (this_plane g y) z
    have n := (List.toFinset_card_le ls).trans (of_decide_eq_true ok)
    exact ne (card_le_one.mp n _ (List.mem_toFinset.mpr lc) _ (List.mem_toFinset.mpr ld))
  split at ok
  · exact W25M.no_many _ (fun c h => keep v b h.2 (ordinary h) z) ok v.five
  · refine W25Q.cert_sound _ _ ok (fun c h => keep v b h ?_ z) v.stars
    exact trip (List.mem_range.mpr h.1) (List.mem_range.mpr h.2.1) (List.mem_range.mpr h.2.2.1)

theorem sound (n : ℕ) (p : Plan) (v : Valid t u) (ok : run n t p = true) : False := by
  induction n generalizing t p with
  | zero => simp [run] at ok
  | succ n ih =>
    obtain ⟨i,z,w,kids⟩ := p
    rw [run,Bool.and_eq_true,List.all_eq_true] at ok
    refine close_no v ?_ i z w ok.2
    intro j hj e
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hj
    exact ih _ (push_valid e v) (ok.1 p hp)

end
end W25S



namespace W25S
open W25I W25Q Finset
open scoped Classical
noncomputable section
def Blocked (t : Board) : Prop := ∀ u, Valid t u → False
theorem block (t : Board) (p : Plan) (ok : run 8 t p = true) : Blocked t :=
  fun _ v => sound 8 p v ok

def Children (t : Board) (ks : List ℕ) : Prop :=
  ∀ k ∈ ks, Blocked (push t (entry t (idx k)))
theorem splitBoard (t : Board) (i z : ℕ) (ks : List ℕ)
    (ok : closeTable t i z [] ks = true) (bs : Children t ks) : Blocked t := by
  intro u v
  refine close_no v ?_ i z [] ok
  intro k hk e
  exact bs k hk u (push_valid e v)
theorem children_cons {t : Board} {k : ℕ} {ks : List ℕ}
    (x : Blocked (push t (entry t (idx k)))) (xs : Children t ks) :
    Children t (k::ks) := by
  intro n h
  rcases List.mem_cons.mp h with rfl|e
  · exact x
  · exact xs n e
theorem children_nil {t : Board} : Children t [] := by simp [Children]

theorem startHit {p : Pattern} {u : ℕ → G} {c : Cell}
    (h : Hit p u c) (ok : okP p = true) : (entry (initBoard p) c).read u = 0 := by
  simp only [okP,Bool.and_eq_true] at ok
  obtain ⟨⟨a,b⟩,d⟩ := ok
  simp only [entry,initBoard,Form.read_minus,Form.read_plus,sub_eq_zero,
    read_lab a,read_lab b,read_lab d]
  exact h.2.2.2
end
end W25S


namespace W25S
noncomputable section
namespace Leaf7
def b0 : Board := beginBoard ([-5,-4,1,4,5,99],[-5,-4,2,4,5,99],[-5,-4,3,4,5,99])
def b0_8 : Board := push b0 (entry b0 (idx 332))
set_option maxRecDepth 8000 in
def plan0_8 : Plan := .branch 5 0x17e678c677e7e7d7c007401677c758401743597964c951c67740176757c7e01746f7c7d [] [(317,.branch 11 0x17e678c677e7e01746f7c7d67740176437c74967e859567677c438401747e7d7c007401 [] [(191,.branch 4 0x7e01857e858c017e848c847e858400857e84848501848c8585847e857e848c7e848c847e [] []),(194,.branch 1 0x758c8584018c8c75848584758584758c7584758c8584858c0184758c75848c7584018400 [] [])]),(319,.branch 11 0x17e678c677e7e01746f7c7d677401764b7c7c9695857e67677c4b8401747e7d7c007401 [] [(193,.branch 4 0x7e01857e858c017e848c847e85847e857e8484858c84018585847e8500848c7e848c847e [] []),(194,.branch 3 0x758c0184858c8c75848584750184758c7584758c8584858c8584758c75848c7584018400 [] [])]),(320,.branch 11 0x17e678c677e7e01746f7c7d67740176757c7d7e968c957e677c758401747e7d7c007401 [] [(191,.branch 3 0x758c0184858c8c00848584750184758c758484858c758c858584758c75848c7584858475 [] []),(193,.branch 1 0x758c8584018c8c00848584758584758c758484858c758c850184758c75848c7584858475 [] [])])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_8 : Blocked b0_8 := block b0_8 plan0_8 (by decide +kernel)
def b0_7 : Board := push b0 (entry b0 (idx 325))
set_option maxRecDepth 8000 in
def plan0_7 : Plan := .branch 5 0x1687e857e68686f7d846d017e7d7c00016d3597964b1c957e6d01757c7d68016d767d6f [] [(316,.branch 11 0x1687e857e6868016d767d3c7e6d01757c7d6d7e968c68957e7d7c00016d683c7d846d01 [] [(190,.branch 3 0x7e8c017e858c8c00848c847e01847e857e8484018c848c8585847e857e848c7e848c847e [] []),(193,.branch 0 0x758c858485018c75848584758584758c7584758c8584858c858475010084017584858475 [] [])]),(319,.branch 11 0x1687e857e6868016d767d6f7e6d01757c7d7c967e857e957e7d7c00016d686f7d846d01 [] [(190,.branch 4 0x75018584858c0175848584758584008c758484858c758c858584758c75848c7584858475 [] []),(194,.branch 0 0x758c858485018c75848584758584008c758484858c758c858584758c7584017584858475 [] [])]),(320,.branch 11 0x1687e857e6868016d767d4c7e6d01757c7d7d96958c687e7e7d7c00016d684c7d846d01 [] [(193,.branch 4 0x75018584858c0175848584758584758c7584758c8584858c8584750100848c7584858475 [] []),(194,.branch 3 0x7e8c017e858c8c7e848c847e01847e857e8484858c848c0185847e857e848c7e848c8400 [] [])])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_7 : Blocked b0_7 := block b0_7 plan0_7 (by decide +kernel)
def b0_6 : Board := push b0 (entry b0 (idx 320))
set_option maxRecDepth 8000 in
def plan0_6 : Plan := .branch 5 0x16867666768684c4b974301674b759601438c00847d766f67430195754b6801431c4b4c [] [(311,.branch 11 0x1687e857e6868017d846d4c7e7d0100746d7d96688c957e7e6d7475017d684c6d767d01 [] [(191,.branch 4 0x75018584858c017584858475858400017584758c8584858c8584758c75848c7584858475 [] []),(194,.branch 1 0x7e8c857e018c8c7e848c847e85847e857e8484858c848c0101847e857e848c7e848c8400 [] [])]),(325,.branch 11 0x1687e857e6868016d767d4c7e6d01757c7d7d96958c687e7e7d7c00016d684c7d846d01 [] [(193,.branch 4 0x75018584858c0175848584758584758c7584758c8584858c8584750100848c7584858475 [] []),(194,.branch 3 0x7e8c017e858c8c7e848c847e01847e857e8484858c848c0185847e857e848c7e848c8400 [] [])]),(332,.branch 11 0x17e678c677e7e01746f7c7d67740176757c7d7e968c957e677c758401747e7d7c007401 [] [(191,.branch 3 0x758c0184858c8c00848584750184758c758484858c758c858584758c75848c7584858475 [] []),(193,.branch 1 0x758c8584018c8c00848584758584758c758484858c758c850184758c75848c7584858475 [] [])])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_6 : Blocked b0_6 := block b0_6 plan0_6 (by decide +kernel)
def b0_5 : Board := push b0 (entry b0 (idx 319))
set_option maxRecDepth 8000 in
def plan0_5 : Plan := .branch 5 0x16867666768686f4c973c01674c4b96013c8584007c7576673c011c4b4c68013c954c6f [] [(304,.branch 11 0x17e678c677e7e017c00746d677c01844b747c6796857e9567744b76017c7e6d746f7c01 [] [(190,.branch 3 0x758c0184858c8c00840184750184758c7584758c8584858c8584758c75848c7584858475 [] []),(193,.branch 0 0x7e8c857e85018c7e848c847e85847e857e8484858c84018585847e850084017e848c847e [] [])]),(325,.branch 11 0x1687e857e6868016d767d6f7e6d01757c7d7c967e857e957e7d7c00016d686f7d846d01 [] [(190,.branch 4 0x75018584858c0175848584758584008c758484858c758c858584758c75848c7584858475 [] []),(194,.branch 0 0x758c858485018c75848584758584008c758484858c758c858584758c7584017584858475 [] [])]),(332,.branch 11 0x17e678c677e7e01746f7c7d677401764b7c7c9695857e67677c4b8401747e7d7c007401 [] [(193,.branch 4 0x7e01857e858c017e848c847e85847e857e8484858c84018585847e8500848c7e848c847e [] []),(194,.branch 3 0x758c0184858c8c75848584750184758c7584758c8584858c8584758c75848c7584018400 [] [])])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_5 : Blocked b0_5 := block b0_5 plan0_5 (by decide +kernel)
def b0_4 : Board := push b0 (entry b0 (idx 317))
set_option maxRecDepth 8000 in
def plan0_4 : Plan := .branch 5 0x16867666768686f3c974c01673c431c014c857675740084674c0196433c68014c953c6f [] [(304,.branch 11 0x17e678c677e7e017c00746d677c0184437474677e85969567744376017c7e6d746f7c01 [] [(190,.branch 1 0x758c8584018c8c00840184758584758c7584758c8584858c0184758c75848c7584858475 [] []),(191,.branch 0 0x7e8c857e85018c7e848c847e858400857e84848501848c8585847e857e84017e848c847e [] [])]),(311,.branch 11 0x1687e857e6868017d846d6f7e7d0100746d74967e857e957e6d7475017d686f6d767d01 [] [(190,.branch 4 0x75018584858c0175848584758584758c758484858c758c858584758c00848c7584858475 [] []),(194,.branch 0 0x758c858485018c75848584758584758c758484858c758c858584758c0084017584858475 [] [])]),(332,.branch 11 0x17e678c677e7e01746f7c7d67740176437c74967e859567677c438401747e7d7c007401 [] [(191,.branch 4 0x7e01857e858c017e848c847e858400857e84848501848c8585847e857e848c7e848c847e [] []),(194,.branch 1 0x758c8584018c8c75848584758584758c7584758c8584858c0184758c75848c7584018400 [] [])])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_4 : Blocked b0_4 := block b0_4 plan0_4 (by decide +kernel)
def b0_3 : Board := push b0 (entry b0 (idx 316))
set_option maxRecDepth 8000 in
def plan0_3 : Plan := .branch 5 0x16867666768683c431c4b0167437597014b8c6f766d8400674b0196754368014b95433c [] [(304,.branch 11 0x17e678c677e7e017c00746d677c018475746d7e968c957e67747576017c7e6d746f7c01 [] [(191,.branch 3 0x758c0184858c8c75848584750184758c758484858c758c858584758c75848c7584858400 [] []),(193,.branch 1 0x758c8584018c8c75848584758584758c758484858c758c850184758c75848c7584858400 [] [])]),(311,.branch 11 0x1687e857e6868017d846d3c7e7d0100746d6d7e688c96957e6d7475017d683c6d767d01 [] [(190,.branch 1 0x7e8c857e018c8c00848c847e85847e857e8484018c848c8501847e857e848c7e848c847e [] []),(191,.branch 0 0x758c858485018c7584858475858400017584758c8584858c8584758c7584017584858475 [] [])]),(325,.branch 11 0x1687e857e6868016d767d3c7e6d01757c7d6d7e968c68957e7d7c00016d683c7d846d01 [] [(190,.branch 3 0x7e8c017e858c8c00848c847e01847e857e8484018c848c8585847e857e848c7e848c847e [] []),(193,.branch 0 0x758c858485018c75848584758584758c7584758c8584858c858475010084017584858475 [] [])])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_3 : Blocked b0_3 := block b0_3 plan0_3 (by decide +kernel)
def b0_2 : Board := push b0 (entry b0 (idx 311))
set_option maxRecDepth 8000 in
def plan0_2 : Plan := .branch 5 0x1687e857e68686f6d767d017e6d7475017d35971c4396957e7d0100746d68017d846d6f [] [(316,.branch 11 0x1687e857e6868017d846d3c7e7d0100746d6d7e688c96957e6d7475017d683c6d767d01 [] [(190,.branch 1 0x7e8c857e018c8c00848c847e85847e857e8484018c848c8501847e857e848c7e848c847e [] []),(191,.branch 0 0x758c858485018c7584858475858400017584758c8584858c8584758c7584017584858475 [] [])]),(317,.branch 11 0x1687e857e6868017d846d6f7e7d0100746d74967e857e957e6d7475017d686f6d767d01 [] [(190,.branch 4 0x75018584858c0175848584758584758c758484858c758c858584758c00848c7584858475 [] []),(194,.branch 0 0x758c858485018c75848584758584758c758484858c758c858584758c0084017584858475 [] [])]),(320,.branch 11 0x1687e857e6868017d846d4c7e7d0100746d7d96688c957e7e6d7475017d684c6d767d01 [] [(191,.branch 4 0x75018584858c017584858475858400017584758c8584858c8584758c75848c7584858475 [] []),(194,.branch 1 0x7e8c857e018c8c7e848c847e85847e857e8484858c848c0101847e857e848c7e848c8400 [] [])])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_2 : Blocked b0_2 := block b0_2 plan0_2 (by decide +kernel)
def b0_1 : Board := push b0 (entry b0 (idx 331))
set_option maxRecDepth 8000 in
def plan0_1 : Plan := .branch 2 0x41a1b350b121a97984b1c041b98974c041c667c7d016d740b1c043c959612041c439695 [] [(163,.branch 8 0x356d74754c4b4b354d8c95964c4d35859695667c7d016d7474667e85354d6d7e668c4d35 [] [(268,.branch 14 0x758c8575858c8c757e8c7e75857e7585757e7e858c018c85857e7585757e8c757e8c7e75 [] []),(267,.branch 14 0x76858c7e8c8585767e8c7e768c7e7685767e7e8c8501858c8c7e7685767e85767e8c7e76 [] [])]),(162,.branch 8 0x35746d764c4b4b354d8595964c4d358c9695667c7d016d746d7e668c354d74667e854d35 [] [(268,.branch 14 0x76858c768c8585767e857e768c7e768c767e76858c018c858c7e768c767e85767e857e76 [] []),(267,.branch 14 0x758c857e858c8c757e857e75857e758c757e758c8501858c857e758c757e8c757e857e75 [] [])]),(187,.branch 8 0x35433c757c7d7d354d8c667e7c4d35857e66667c7d016d743c959685354d4396958c4d35 [] [(124,.branch 14 0x758c8575858c8c757e8c7e75857e7585757e7e858c018c85857e7585757e8c757e8c7e75 [] []),(123,.branch 14 0x76858c7e8c8585767e8c7e768c7e7685767e7e8c8501858c8c7e7685767e85767e8c7e76 [] [])]),(186,.branch 8 0x35433c767d7c7c354d857e667d4d358c667e667c7d016d743c95968c354d439695854d35 [] [(124,.branch 14 0x76858c768c8585767e857e768c7e768c767e76858c018c858c7e768c767e85767e857e76 [] []),(123,.branch 14 0x758c857e858c8c757e857e75857e758c757e758c8501858c857e758c757e8c757e857e75 [] [])])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_1 : Blocked b0_1 := block b0_1 plan0_1 (by decide +kernel)
def b0_0 : Board := push b0 (entry b0 (idx 333))
set_option maxRecDepth 8000 in
def plan0_0 : Plan := .branch 2 0x4120b351b1a12971c4398040b1c953c049666746d017d7c1b98044c971c1a04964b1c95 [] [(179,.branch 8 0x356d4c757c434335958c4d967c6635857e4d66746d017d7c4c4d968535956d7e4d8c6635 [] [(270,.branch 14 0x758c8575858c8c75848c847585847585758484858c018c858584758575848c75848c8475 [] []),(267,.branch 14 0x84858c7e8c8585847e8c7e848c7e8485847e7e8c8501858c8c7e8485847e85847e8c7e84 [] [])]),(176,.branch 8 0x357c4c846d43433595854d966d7e358c664d66746d017d7c4c4d968c35957c664d857e35 [] [(270,.branch 14 0x84858c848c8585847e857e848c7e848c847e84858c018c858c7e848c847e85847e857e84 [] []),(267,.branch 14 0x758c8584858c8c75848584758584758c7584758c8501858c8584758c75848c7584858475 [] [])]),(187,.branch 8 0x354b74753c7d7d35668c4d7e3c953585964d66746d017d7c744d7e8535664b964d8c9535 [] [(222,.branch 14 0x758c8575858c8c75848c847585847585758484858c018c858584758575848c75848c8475 [] []),(219,.branch 14 0x84858c7e8c8585847e8c7e848c7e8485847e7e8c8501858c8c7e8485847e85847e8c7e84 [] [])]),(184,.branch 8 0x354b7d843c7474357e854d663c95358c964d66746d017d7c7d4d668c357e4b964d859535 [] [(222,.branch 14 0x84858c848c8585847e857e848c7e848c847e84858c018c858c7e848c847e85847e857e84 [] []),(219,.branch 14 0x758c8584858c8c75848584758584758c7584758c8501858c8584758c75848c7584858475 [] [])])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_0 : Blocked b0_0 := block b0_0 plan0_0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0 : Blocked b0 :=
  splitBoard b0 5 0x16867666768686f959d96016795759c0196359b9a04999867960197759568019600956f [333,331,311,316,317,319,320,325,332] (by decide +kernel)
    (children_cons no0_0 (children_cons no0_1 (children_cons no0_2 (children_cons no0_3 (children_cons no0_4 (children_cons no0_5 (children_cons no0_6 (children_cons no0_7 (children_cons no0_8 children_nil)))))))))
end Leaf7
end
end W25S


namespace W25S
noncomputable section
namespace Leaf25
def b0 : Board := beginBoard ([-4,-3,1,3,4,99],[-4,-3,-1,3,4,99],[-4,-3,1,2,3,99])
set_option maxRecDepth 8000 in
def plan0 : Plan := .branch 17 0x1646866686464019567973e689501997697669698019967689776980195643e97969501 [] [(279,.branch 14 0x847485013c7d7d847e8c95963c7e847c9695018c7c847c8c856e757c847e74756e8c7e84 [] [(262,.branch 18 0x1858c84858c8c7e848c000185847e85010084858c01858c85017e85847e8c00848c7e848c00848c7e8401858c84858c008c857e8c858c7e018c7e847e8c85008c8584858c01858c85017e85847e008c857e8c8501858c84858c85840085847e84858c01858c7e8c85008c8584858c01858c8c00848c7e8485017e85847e84858c84858c85840085847e8c7e018c7e8485847e8501007e8c857e8c8584858c84858c85017e85847e01858c84858c008c857e8c858c7e848c000184858c84858c7e8c857e8c858c00848c7e84008c857e8c8501858c84858c [] []),(255,.branch 18 0x17d7d847d8c8c84847d00017d7e7e8c0100848c8c018c7d7d017e8c7e848c00847d847e8c00847d847e017d7d847d8c008c8c7e8c7d7d7e018c7e84848c8c018c7d7e7d7d007d8c7d017e8c7e84008c8c7e8c7d017d7d847d8c8c84007d847e7e7d7d007d8c848c8c018c7d848c8c018c7d7d017e8c7e848c00847d847e7e7d7d847d8c8c84007d847e7d7e018c7e847d7e7e8c0100848c8c7e8c7d7e7d7d847d8c8c00847d847e017d7d847d8c008c8c7e8c7d8c84847d00017e7d7d847d8c848c8c7e8c7d7d017e8c7e84008c8c7e8c7d017d7d847d8c [] [])]),(188,.branch 5 0x168677c687e7e747c677d016876966f017d7c6c7e016f676801956c76747e7d7c007485 [] [(312,.branch 1 0x85858c7c017e7e7e7c8c7e8585858c7c857e7c7c7e857c0001858c7c857e7e7e7c8c7e01 [] []),(326,.branch 3 0x85018c7c857e7e7e7c8c7e8501858c7c857e7c7c7e857c0085858c7c857e7e7e7c8c7e01 [] [])]),(265,.branch 14 0x757d3c0185747475958c7e96856e757c847e018c7c757c8c3c7e967c75957d847e8c6e75 [] [(276,.branch 18 0x1858c84858c8c00848c7e0185847e85017e84858c01858c85017e8584008c7e848c00848c7e848c008401858c84858c7e8c85008c858c7e018c7e84008c857e8c8584858c01858c85017e8584007e8c857e8c8501858c84858c85847e85017e84858c84858c008c857e8c8584858c01858c8c7e848c008485840085847e84858c84858c85847e85017e8c7e018c7e8485847e85017e008c857e8c8584858c01858c85840085847e01858c84858c7e8c85008c858c00848c7e0184858c84858c008c857e8c858c7e848c00847e8c857e8c8501858c84858c [] []),(255,.branch 18 0x17d7d847d8c8c00847d84017d7e7e8c0184848c8c018c7d7d017e8c7e008c84847d007e8c84847d007e017d7d847d8c848c8c018c7d7d7e018c7e84008c8c7e8c7d7e7d7d007d8c7d017e8c7e00848c8c7e8c7d017d7d847d8c8c84847d007e7e7d7d847d8c008c8c7e8c7d848c8c018c7d7d7e7e8c01848c84007d847e7e7d7d847d8c8c84847d007e7d7e018c7e847d7e7e8c0184008c8c7e8c7d7e7d7d007d8c8c84007d847e017d7d847d8c848c8c018c7d8c00847d84017e7d7d847d8c008c8c7e8c7d7d7e7e8c0184848c8c7e8c7d017d7d847d8c [] [])]),(181,.branch 12 0x84013c6f853e3e8495966e84857e8497756e6f8c7c7597963c7e007c849501847e8c7e84 [] [(274,.branch 0 0x84858c8485018c7e848c008485847e85847e84858c84858c85847e85847e017e848c7e84 [] []),(267,.branch 1 0x7e7e7c8c018585858c7c857e7e7e7c8c7e85008c857e8c7c017e7c8c7e8585858c7c857e [] []),(218,.branch 0 0x84858c8c850184858c8c858485017c0084858c7c84847c8c85847c7c848501858c8c8584 [] [])]),(223,.branch 12 0x7501856c3c3e3e756e9697753c7e757c00976c8c95847c96857e8495756e01757e8c7e75 [] [(176,.branch 0 0x7d858c8c85017d858c8c857d857d7c7c7d858c7c7d7d7c8c857d7c00018501858c8c857d [] []),(267,.branch 3 0x7e017c8c7e8585858c7c857e017e7c8c7e85008c857e8c7c7e7e7c8c7e8585858c7c857e [] []),(260,.branch 0 0x84858c8485018c00848c7e8485847e85847e84858c84858c85847e85847e017e848c7e84 [] [])])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0 : Blocked b0 := block b0 plan0 (by decide +kernel)
end Leaf25
end
end W25S


namespace W25S
noncomputable section
namespace Leaf27
def b0 : Board := beginBoard ([-4,-3,1,3,4,99],[-4,-3,1,2,3,99],[-4,-3,-1,3,4,99])
set_option maxRecDepth 8000 in
def plan0 : Plan := .branch 11 0x1686766676868019536976f679501997597669698019936679775980195686f97969501 [] [(291,.branch 8 0x667c7d016d7474667e8595966d7e668c969501858c668c857d3d448c667e7c443d857e66 [] [(268,.branch 18 0x1858c768c858c7e768c010085767e857e7676858c018c858c00018c767e850100857e76850100857e76008c857e858c76858c018c8585767e8500017e8c857e858c76858c768c858c00018c767e01858c768c857e8c8500858c8c7e768c010076858c768c857e8c857e858c76858c768c858c00018c767e85767e85000101858c768c858c7e768c767e85767e857e768c7e768c010076858c018c857e8c857e858c8c7e768c767e01858c768c85008c857e858c85767e8500017e8c8500858c76858c768c8585767e857e76008c857e858c01858c768c85 [] []),(267,.branch 18 0x1858c758c858c757e8501008c757e857e75758c8501858c8c0001857e758501008c757e8501008c757e008c857e858c758c8501858c8c757e850100758c857e858c7e858c758c858c0001857e7501858c758c857e858c008c85857e758c00017e858c758c85758c857e858c758c857e858c8501008c757e857e758c000101858c758c85857e758c757e8c757e857e758c757e8501007e858c008c857e858c758c85857e758c757e01858c758c85008c857e858c857e758c0001758c8501858c758c857e858c8c757e857e75008c857e858c01858c758c85 [] [])]),(194,.branch 5 0x17e678c677e677c758401746f8c967e958c8c6f7601840067740176757c7e01746f7c7d [] [(324,.branch 1 0x7d7e7d8c017e7d7e7d8c7d7e858c857e858c8c858c7d8c85017e7d8c7d7e7e7d7e007e01 [] []),(326,.branch 3 0x7d7e018c7d7e017e7d8c7d7e858c857e858c8c858c7d8c857d7e7d8c7d7e7e7d7e007e01 [] [])]),(289,.branch 8 0x66746d017d7c7c6695857e967d3d668c537e01858c668c856d7e968c669574537e853d66 [] [(270,.branch 18 0x1858c848c858c00848c017e85847e857e8484858c018c858c7e018c840085017e85008485017e8500847e8c857e858c84858c018c85858400857e01008c857e858c84858c848c858c7e018c840001858c848c857e8c857e858c8c7e848c847e84858c018c85008c857e858c84858c848c858c7e848c847e858400857e0101858c848c858c00848c017e85847e857e848c00848c017e84858c848c857e8c8500858c8c7e018c840001858c848c857e8c857e858c858400857e01008c857e858c84858c848c8585847e857e847e8c8500858c01858c848c85 [] []),(267,.branch 18 0x1858c758c858c00848501758c7584858475758c8501858c8c75018584008501758c00848501758c0084758c8584858c758c8501858c8c7501858400008c8584858c84858c758c858c750185840001858c758c8584858c758c858584758c758484858c008c85008c8584858c758c8584858c8584758c75848584008c750101858c758c858501758c00848c75848584758c008485017584858c758c8584858c008c858584008c750101858c758c85758c8584858c8584008c7501008c8584858c758c8584858c8c7584858475758c8501858c01858c758c85 [] [])]),(193,.branch 6 0x68016d767d6f6f6895963d687d7e6897443d76858c4497966d7e008c689501687e857e68 [] [(256,.branch 0 0x84858c848c018c7e848c847e85847e857e8484858c848c858c00848c847e01847e857e84 [] []),(255,.branch 1 0x7e7d7e00017d7e7d7e857e7d8c858c7d8c85858c857e858c017d7e857e7d7d7e7d8c7d7e [] []),(206,.branch 0 0x7c7c7e857e017e7e018c7c7e85858c7c8c858585007c8c857e7e7c8c7c7e017c7e857e7c [] [])]),(241,.branch 6 0x68017d846d6f6f683d9697686d7e688c0097848595538c967d7e5395683d01687e857e68 [] [(158,.branch 0 0x74747e857e017e7e748c747e85858c748c8585858c7400857e7e748c017e01747e857e74 [] []),(255,.branch 3 0x7e7d01007e7d017d7e857e7d8c858c7d8c85858c857e858c7e7d7e857e7d7d7e7d8c7d7e [] []),(254,.branch 0 0x84858c848c018c00848c847e85847e857e8484858c848c858c7e848c847e01847e857e84 [] [])])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0 : Blocked b0 := block b0 plan0 (by decide +kernel)
end Leaf27
end
end W25S


namespace W25S
noncomputable section
namespace Leaf34
def b0 : Board := beginBoard ([-4,1,2,3,4,99],[-4,-3,1,2,4,99],[-4,-2,1,3,4,99])
def b0_6 : Board := push b0 (entry b0 (idx 325))
set_option maxRecDepth 8000 in
def plan0_6 : Plan := .branch 5 0x168677c7e68686f966c6d017e7d7c00016d7c6c7e8567766795017e7c96680195767d6f [] [(313,.branch 0 0x85858c7c7e0185858c7c7e857e7e7c8c857e7c7c7e858c7c008c857e7c8c01858c7c7e85 [] []),(333,.branch 4 0x85018c7c7e8501858c7c7e857e7e7c8c857e7c7c7e858c7c008c857e7c8c85858c7c7e85 [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_6 : Blocked b0_6 := block b0_6 plan0_6 (by decide +kernel)
def b0_5 : Board := push b0 (entry b0 (idx 331))
set_option maxRecDepth 8000 in
def plan0_5 : Plan := .branch 6 0x7c011a856f76767c98848c7c7e7d7c00746d6f8c971a7c8c746e6f7c9695017c7d6e8c7c [] [(106,.branch 7 0x7d7e018c847e7e7d7d008c7d7e7d7d848c7d848c8c017d8c8c84847d7e847e7d7d848c7d [] []),(107,.branch 7 0x8c7e018c847e7e8c8500858c84858c848c8584858c018c858c7e848c847e7e8c857e858c [] []),(158,.branch 0 0x7e7d7e8500017d7e7d8c8c7e858c857e7e8c858c857e7e8c7e017e85857d017e7d8c8c7e [] []),(256,.branch 1 0x84858c017d85858400848c847d8c018c848c01847d848c848c7d847d857d85847d848c84 [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_5 : Blocked b0_5 := block b0_5 plan0_5 (by decide +kernel)
def b0_4 : Board := push b0 (entry b0 (idx 332))
set_option maxRecDepth 8000 in
def plan0_4 : Plan := .branch 4 0x7e01436f857d017e768c6e7e746e6f987e976f8c967e438c7c767e74006c7d7e958c847e [] [(256,.branch 2 0x84858c7685858584768c84840184768c8484768c85848c8c8c76840176008584768c8484 [] []),(270,.branch 2 0x8c858c7d7d85858c857e7e8c017e7d8c8c7e7d7e7d8c8c7e8c858c017d00858c857e7e8c [] []),(274,.branch 3 0x7e7d01848c7d7d7e7e8c847e8c84847d7e84848c8c7e018c7d7e7e8c847e7d7e7e8c007e [] []),(276,.branch 2 0x84858c8c848585017c7c858401858c8c84858c7c84848c7c8c7c84018c0085847c7c8584 [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_4 : Blocked b0_4 := block b0_4 plan0_4 (by decide +kernel)
def b0_3 : Board := push b0 (entry b0 (idx 333))
set_option maxRecDepth 8000 in
def plan0_3 : Plan := .branch 16 0x85841a7c6f0101856d6c8c856f8c981a858c7e7d8500436d43976f85966c848595768c85 [] [(82,.branch 1 0x85847d018c8484858c857d858c7d017d850001858c857d857d8c858c848c84858c857d85 [] []),(117,.branch 6 0x85017e857e8484858c018c85008c857e858c7e8c857e858c85847e857e8401858c848c85 [] []),(138,.branch 9 0x8584768c018484858c768585768c85848c8c01858c7685858c760185760084858c768585 [] []),(229,.branch 1 0x8c7c84018c7c7c8c85857c8c8c7c01848c0001858c8c848584858c8c84857c8c85857c8c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_3 : Blocked b0_3 := block b0_3 plan0_3 (by decide +kernel)
def b0_2 : Board := push b0 (entry b0 (idx 313))
set_option maxRecDepth 8000 in
def plan0_2 : Plan := .branch 12 0x85011a7c6f6e6e85986c8c856f8c971a858c7e7d8500436d43766f85969501857d768c85 [] [(106,.branch 9 0x857e768c017e7e858c768585768c857e8c8c01858c7685858c00018576767e858c768585 [] []),(113,.branch 9 0x8c7e768c017e7e8c857e858c76858c768c8501858c768c858c00018c767e7e8c857e858c [] []),(225,.branch 0 0x857d7c7c85017d858c8c0185857d7c7c857d7c8c85857c8c008c85857c8c01858c8c7d85 [] []),(274,.branch 1 0x857c7d018c7c7c858c857d858c00017d857d01858c857d857d8c858c7c8c7c858c857d85 [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_2 : Blocked b0_2 := block b0_2 plan0_2 (by decide +kernel)
def b0_1 : Board := push b0 (entry b0 (idx 316))
set_option maxRecDepth 8000 in
def plan0_1 : Plan := .branch 0 0x7e6d436f85016d7e988c6e7e74976f967e846f8c957e438c7c767e74006c017e6c8c847e [] [(74,.branch 2 0x8c858c767685858c857e7e8c017e768c8c7e767e768c8c7e8c008c017685858c857e7e8c [] []),(80,.branch 2 0x84858c8c848585847c7c858401858c8c84858c7c84848c7c8c0084018c7c85847c7c8501 [] []),(82,.branch 3 0x7e7c01848c7c7c7e7e8c007e8c84847c7e84848c8c7e018c7c7e7e8c847e7c7e7e8c847e [] []),(88,.branch 2 0x84858c7685858584768c84840184768c8484768c85848c8c8c00840176768584768c8484 [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_1 : Blocked b0_1 := block b0_1 plan0_1 (by decide +kernel)
def b0_0 : Board := push b0 (entry b0 (idx 327))
set_option maxRecDepth 8000 in
def plan0_0 : Plan := .branch 10 0x7c6c1a856f01017c6d848c7c7e7d7c00746d6f8c981a7c8c74976f7c96846c7c956e8c7c [] [(88,.branch 1 0x84858c017d8585847d848c847d8c018c848c01847d848c848c7d847d857d858400848c84 [] []),(135,.branch 7 0x8c7e018c847e7e8c857e858c84858c848c8584858c018c858c7e848c847e7e8c8500858c [] []),(138,.branch 7 0x7d7e018c847e7e7d7d848c7d7e7d7d848c7d848c8c017d8c8c84847d7e847e7d7d008c7d [] []),(186,.branch 1 0x8c858c017d85858c857e7e8c7d7e018c8c7e017e7d8c8c7e8c858c7d7d85858c007e7e8c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_0 : Blocked b0_0 := block b0_0 plan0_0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0 : Blocked b0 :=
  splitBoard b0 5 0x16867666568686f98999a016595669b019a66990001679667970165669868019796956f [327,316,313,333,332,331,325] (by decide +kernel)
    (children_cons no0_0 (children_cons no0_1 (children_cons no0_2 (children_cons no0_3 (children_cons no0_4 (children_cons no0_5 (children_cons no0_6 children_nil)))))))
end Leaf34
end
end W25S


namespace W25S
noncomputable section
namespace Leaf36
def b0 : Board := beginBoard ([-4,1,2,3,4,99],[-4,-3,1,3,4,99],[-4,-3,1,3,4,99])
set_option maxRecDepth 8000 in
def plan0 : Plan := .branch 5 0x16867666768686f9599970167957598019766999801049667970104759568019796956f [] [(333,.branch 1 0x66746d017d7c74957e8596666d7e0b8c661a01858c668c857d96668c957e7c661a857e0b [] [(138,.branch 18 0x1858c758c858584008c75018c0084850175758c8584858c8c75018584008501758c00848501758c008401858c758c85758c8501858c8c7501858400008c8584858c84858c008c858c7501858400758c8584858c01858c758c858584758c758484858c758c85008c8584858c8584758c758484858c008c85758c8584858c8c0084850175758c8501858c84858c758c85758c8501858c8c00848501758584758c758401858c758c858501758c00848c75848584758584008c750184858c758c85008c8584858c8c7584858475758c8584858c01858c758c85 [] []),(135,.branch 18 0x1858c848c85858400857e018c00848c017e84858c848c858c7e018c840085017e85008485017e85008401858c848c857e8c8500858c858400857e01008c857e858c84858c018c858c7e018c84007e8c857e858c01858c848c858c7e848c847e84858c848c85008c857e858c8c7e848c847e7e8c8500858c84858c848c858c00848c017e84858c018c857e8c857e858c84858c018c8585017e8500848c7e848c847e01858c848c858c00848c017e85847e857e84858400857e0184858c848c85008c857e858c85847e857e847e8c857e858c01858c848c85 [] [])]),(316,.branch 0 0x7e6d746f7c016d7e978c0b7e749700967e676f8c967e958c7c0b7e951a67017e678c677e [] [(72,.branch 9 0x6d7e6d8c017e7e6d7e857e01017e6d8c6d7e8c858c6d8c858c858c6d8c007e6d7e857e6d [] []),(80,.branch 3 0x6d7e018c6d7e7e6d7e857e6d017e6d8c6d7e8c858c6d8c856d7e6d8c6d7e7e6d7e857e01 [] []),(88,.branch 3 0x758c0184858c8c75848584750184758c758484858c758c858584758c75848c7584858400 [] [])]),(331,.branch 1 0x667c7d016d747c1b1a857e667d1a1b8c667e01858c668c856d7e668c959674667e859695 [] [(114,.branch 18 0x1858c758c85857e758c00018c757e850100758c857e858c8c0001857e758501008c757e8501008c757e01858c758c85008c857e858c8c757e857e75758c857e858c7e858c758c858c0001857e75008c857e858c01858c758c85857e758c757e7e858c758c85758c857e858c857e758c757e7e858c758c85758c857e858c8c757e850100758c8501858c7e858c008c85758c8501858c8c757e857e75857e758c757e01858c758c85857e758c00018c757e850100857e758c00017e858c008c85758c8501858c8c0001857e75008c857e858c01858c758c85 [] []),(113,.branch 18 0x1858c768c8585767e8500018c7e768c010076858c768c858c00018c767e850100857e76850100857e7601858c768c85008c857e858c85767e857e767e8c857e858c76858c768c858c00018c767e008c857e858c01858c768c858c7e768c767e76858c768c857e8c857e858c8c7e768c767e7e8c857e858c76858c768c858c7e768c010076858c018c857e8c8500858c76858c018c8585767e857e768c7e768c767e01858c768c858c7e768c010085767e85000185767e85000176858c018c857e8c8500858c850100857e76008c857e858c01858c768c85 [] [])]),(325,.branch 11 0x1687e857e6868016d767d6f7e6d01757c7d7596857e8595857675010084686f7d846d01 [] [(190,.branch 4 0x7c017e857e7c017c7e857e7c7e7e018c7c7e85858c7c8c857e7e7c8c7c7e7c7c7e857e7c [] []),(194,.branch 0 0x7c7c7e857e017c7c7e857e7c7e7e018c7c7e85858c7c8c857e7e7c8c7c7e017c7e857e7c [] [])]),(332,.branch 3 0x67740176757c74007e859767017e678c677e76858c1b969575976796671a7c677e951a1b [] [(218,.branch 9 0x7d7e7d8c017e7e7d7e857e7d017e7d8c7d7e8c858c7d8c858c008c7d8c857e017e857e7d [] []),(219,.branch 4 0x7e017c8c7c7e017e7c8c7c7e7c7c7e857e7c8c8c857e858c7c7c7e85017c7e7e7c8c7c7e [] []),(233,.branch 4 0x7e01857e858c017e848c847e858400857e847e8c857e858c85847e857e848c7e848c847e [] [])])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0 : Blocked b0 := block b0 plan0 (by decide +kernel)
end Leaf36
end
end W25S


namespace W25S
noncomputable section
namespace Leaf41
def b0 : Board := beginBoard ([-3,-2,1,2,3,99],[-3,-2,-1,1,2,99],[-3,-2,-1,1,3,99])
set_option maxRecDepth 8000 in
def plan0 : Plan := .branch 5 0x1686767656865676896019767657c0196956795017c686565979668456768019565676f [] [(323,.branch 1 0x7c8c8585018c7d858c8c7c858501007c8c7d857d7c7c8c7d01858c8c7c858c7c7d7d857c [] []),(332,.branch 0 0x7c8c858584018485018c7c858584007c8c8485847c7c8c8484858c8c7c85017c8484857c [] []),(330,.branch 9 0x7c8c8501848c8c7c8484857c84858c8c7c8501847c7c8c8484018c8c7c858c008484857c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0 : Blocked b0 := block b0 plan0 (by decide +kernel)
end Leaf41
end
end W25S
end

section
namespace W25S
noncomputable section
namespace Leaf15_69
def init : Board := initBoard ([-4,-3,1,2,3,4],[-4,-3,-2,1,2,3],[-3,-1,1,2,3,4])
def b0 : Board := push init (entry init (1, 2, 6))
def b0_7 : Board := push b0 (entry b0 (idx 256))
set_option maxRecDepth 8000 in
def plan0_7 : Plan := .branch 12 0x8c007c858c85858c988c858c8c8597858c85667e85969575858c668c858c8c857e858c85 [] [(162,.branch 2 0x8c858c858585858c858c8c8c8c858c858585858c858c8c8c8c858c858500858c858c8c8c [] []),(169,.branch 2 0x858c8585858c8c858c8c8c858c858c8c8c858c858c8c8c00858c8585858c8c858c8c8c85 [] []),(225,.branch 9 0x8c858c8c8c85858c8585858c8c858c8c8c008c858c8c8c85858c8585858c8c858c8c8c85 [] []),(274,.branch 9 0x858c858c8c8c8c858c858500858c858c8c8c8c858c8585858c858c858585858c858c8c8c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_7 : Blocked b0_7 := block b0_7 plan0_7 (by decide +kernel)
def b0_6 : Board := push b0 (entry b0 (idx 255))
set_option maxRecDepth 8000 in
def plan0_6 : Plan := .branch 1 0x8c7e988c8c7e7598979685677e8c967e7e8c7c957e003e678c7e678c8c7e7e8c3e7e7e8c [] [(124,.branch 1 0x8c84848c8c848c84848c8c84848c8c84848c8c00848c8c848c84848c8c84848c8c84848c [] []),(136,.branch 3 0x858c8585858c8c858c8c8c858c858c8c8c858c858c8c8c85858c8585008c8c858c8c8c85 [] []),(137,.branch 1 0x8c7e848c8c7e8584008585847e8c857e7e8c85847e853e848c7e848c8c7e7e8c3e7e7e8c [] []),(144,.branch 2 0x8c8c84848c848c8c84848c8c84848c8c84848c8c84848c848c8c84848c8c84848c8c84 [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_6 : Blocked b0_6 := block b0_6 plan0_6 (by decide +kernel)
def b0_5 : Board := push b0 (entry b0 (idx 206))
set_option maxRecDepth 8000 in
def plan0_5 : Plan := .branch 11 0x6f8c66777e8c8c6f7e66666f96986f8c977e84968c6f4c668c6f9500966f6f8c7695848c [] [(144,.branch 15 0x8c8c848c8c8484848c84848c84848c84848c8c8c848c8c8400848c84848c8c8c848c8c84 [] []),(244,.branch 9 0x858c858c8c8c8c858c858500858c858c8c8c8c858c8585858c858c858585858c858c8c8c [] []),(240,.branch 1 0x8c8c8585858c85858c8c8c8585858c8c8c8585858c8c00858c8c8585858c8c8c8585858c [] []),(243,.branch 1 0x8c84848c8c848c84848c8c84848c8c84848c8c00848c8c848c84848c8c84848c8c84848c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_5 : Blocked b0_5 := block b0_5 plan0_5 (by decide +kernel)
def b0_4 : Board := push b0 (entry b0 (idx 205))
set_option maxRecDepth 8000 in
def plan0_4 : Plan := .branch 17 0x6f7766776f8c8c857e668c6f958c4c97667796748c6f77668c7d84958c6f6f7e8584008c [] [(244,.branch 2 0x8c858c858585858c858c8c8c8c858c858585858c858c8c8c8c858c858500858c858c8c8c [] []),(195,.branch 2 0x8c8c84848c848c8c84848c8c84848c8c84848c8c84848c848c8c84848c8c84848c8c84 [] []),(223,.branch 1 0x8c8c8585858c85858c8c8c8585858c8c8c8585858c008c858c8c8585858c8c8c8585858c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_4 : Blocked b0_4 := block b0_4 plan0_4 (by decide +kernel)
def b0_3 : Board := push b0 (entry b0 (idx 204))
set_option maxRecDepth 8000 in
def plan0_3 : Plan := .branch 4 0x8c858c666685858c8597988c7e6697968595858c85777e8c8c858c950085858c85757c8c [] [(274,.branch 3 0x858c858c8c8c8c858c858585858c858c8c8c8c858c858585858c858c8c8c8c858c858500 [] []),(276,.branch 1 0x8c858c7d7d85008c857e7c8c7c7d7e85857d858c857c7c8c8c858c7d7d85858c857c7e8c [] []),(283,.branch 2 0x858c8585858c8c858c8c8c858c858c8c8c858c008c8c8c85858c8585858c8c858c8c8c85 [] []),(282,.branch 4 0x8c858c8c8c85858c8585008c858c8585858c858c8585858c8c858c8c8c85858c8585858c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_3 : Blocked b0_3 := block b0_3 plan0_3 (by decide +kernel)
def b0_2 : Board := push b0 (entry b0 (idx 158))
set_option maxRecDepth 8000 in
def plan0_2 : Plan := .branch 7 0x6f8c7d996e8c8c6f9998956f76776f8c979677858c6f4c958c6f7785856f008c8584778c [] [(261,.branch 4 0x8c858c858585858c858c8c8c8c858c858585858c858c8c8c8c858c850085858c858c8c8c [] []),(211,.branch 2 0x848c8c84848c848c8c84848c8c84848c8c84848c8c84848c848c8c84848c8c84008c8c84 [] []),(212,.branch 4 0x8c8c8585858c85858c8c8c8585858c8c8c8585858c8c00858c8c8585858c8c8c8585858c [] []),(262,.branch 1 0x8c858c850085858c858c8c8c8c858c858585858c858c8c8c8c858c858585858c858c8c8c [] []),(311,.branch 1 0x8c84848c8c848c84848c8c84848c8c84848c8c00848c8c848c84848c8c84848c8c84848c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_2 : Blocked b0_2 := block b0_2 plan0_2 (by decide +kernel)
def b0_1 : Board := push b0 (entry b0 (idx 156))
set_option maxRecDepth 8000 in
def plan0_1 : Plan := .branch 9 0x7e7e978c8c7e7e7e988c8c7e75977e3e67968c8c677e7e8c7e7e958c8c7e7e7e7c008c7e [] [(130,.branch 4 0x8c8c8585858c85858c8c8c8585858c8c8c8585858c8c00858c8c8585858c8c8c8585858c [] []),(225,.branch 1 0x8c8c8585858c85858c8c008585858c8c8c8585858c8c8c858c8c8585858c8c8c8585858c [] []),(326,.branch 1 0x8c8c8585858c85858c8c8c8585858c8c8c8585858c008c858c8c8585858c8c8c8585858c [] []),(277,.branch 1 0x8c8c8585858c85858c8c8c8585858c8c8c8585858c8c00858c8c8585858c8c8c8585858c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_1 : Blocked b0_1 := block b0_1 plan0_1 (by decide +kernel)
def b0_0 : Board := push b0 (entry b0 (idx 254))
set_option maxRecDepth 8000 in
def plan0_0 : Plan := .branch 11 0x7e8c3e7e7e8c8c7e678c8c7e75987e3e97677e8c967e7e8c8c7e958c8c7e7e8c7c007e8c [] [(144,.branch 15 0x8c8c848c8c8484848c84848c84848c84848c8c8c848c8c8400848c84848c8c8c848c8c84 [] []),(193,.branch 8 0x8c858c8c8c85858c8500858c8c858c8c8c858c858c8c8c85858c8585858c8c858c8c8c85 [] []),(240,.branch 3 0x858c8585008c8c858c8c8c858c858c8c8c858c858c8c8c85858c8585858c8c858c8c8c85 [] []),(243,.branch 3 0x8c00848c8c848c84848c8c84848c8c84848c8c84848c8c848c84848c8c84848c8c84848c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_0 : Blocked b0_0 := block b0_0 plan0_0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0 : Blocked b0 :=
  splitBoard b0 6 0x8c00847d766f6f8c9c9b958c67858c9a9998667e978c96956f8c3e777e8c8c6f6766666f [254,156,158,204,205,206,255,256] (by decide +kernel)
    (children_cons no0_0 (children_cons no0_1 (children_cons no0_2 (children_cons no0_3 (children_cons no0_4 (children_cons no0_5 (children_cons no0_6 (children_cons no0_7 children_nil))))))))
end Leaf15_69
end
end W25S
namespace W25S
noncomputable section
namespace Leaf15_138
def init : Board := initBoard ([-4,-3,1,2,3,4],[-4,-3,-2,1,2,3],[-3,-1,1,2,3,4])
def b0 : Board := push init (entry init (2, 5, 5))
def b0_7 : Board := push b0 (entry b0 (idx 286))
set_option maxRecDepth 8000 in
def plan0_7 : Plan := .branch 11 0x85858c757c8585858c6666858c8c85777e8c9575768597668585007c758585858c969585 [] [(195,.branch 2 0x8c8585858c85858c8c8c8585858c8c8c8585858c8c8c858c8c8585858c8c8c8585858c [] []),(94,.branch 18 0x85858c8c8c858c8c8585858c8c8c8585858c8c008585858c85858c8c008585858c8c8c8585858c8c8c85008c8585858c8c8c8585858c8c8c8585850085858c8c8c8585858c8c00858c8c8585858c85858c8c8c8585858c8c8c8585858c008c858c8c858585008c008585858c8c8c8585858c8585008c8c8585858c8c8c8585858c8c8c858c8c8585858c8c8c858585008585008c8c858c008585858c008c8585858c8c8c8585858c85858c8c8c8585858c8c8c8585858c008c858c8c858585008c008585858c8c8c8585858c8585008c8c8585858c8c8c85 [] []),(191,.branch 2 0x7e7e7e8c007e7e7e7e8c8c7e8c8c8c7e7e8c7e7e7e8c8c7e7e7e7e8c8c7e7e7e7e8c8c7e [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_7 : Blocked b0_7 := block b0_7 plan0_7 (by decide +kernel)
def b0_6 : Board := push b0 (entry b0 (idx 282))
set_option maxRecDepth 8000 in
def plan0_6 : Plan := .branch 13 0x978c69993e9a8400847d843e7d847d847d99847d847d8498847d847d8497967069958584 [] [(72,.branch 0 0x85858c8585858c8c858c8c8c85858c8585858c8c858c008c85858c85858585858c858585 [] []),(93,.branch 0 0x8c858c850085858c858c8c8c8c858c858585858c858c8c8c8c858c858585858c858c8c8c [] []),(338,.branch 5 0x8c858c850085858c858c8c8c8c858c858585858c858c8c8c8c858c858585858c858c8c8c [] []),(156,.branch 0 0x8c858c858585858c858c8c8c8c858c008585858c858c8c8c8c858c858585858c858c8c8c [] []),(317,.branch 5 0x85858c8585858c8c858c8c8c85858c8585858c8c858c008c85858c85858585858c858585 [] []),(303,.branch 0 0x848c8c8c8c8c848c8c8c8c8c008c8c8c8c8c848c8c8c8c8c848c8c8c8c8c8c8484848484 [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_6 : Blocked b0_6 := block b0_6 plan0_6 (by decide +kernel)
def b0_5 : Board := push b0 (entry b0 (idx 279))
set_option maxRecDepth 8000 in
def plan0_5 : Plan := .branch 2 0xe7576847e8c9576996f98967d846f8c8c8497858c6f0e7d748c9684957c8c00847d766f [] [(188,.branch 15 0x8c8c848c8c8484848c84848c84848c84848c8c8c848c8c8400848c84848c8c8c848c8c84 [] []),(183,.branch 5 0x8c858c850085858c858c8c8c8c858c858585858c858c8c8c8c858c858585858c858c8c8c [] []),(174,.branch 3 0x8c84848c8c848c84848c8c84848c8c84848c8c84848c8c848c84848c8c00848c8c84848c [] []),(184,.branch 5 0x84768c740085748c8584848c8c7484858574748c8584848c84858c7474858584748c8c84 [] []),(186,.branch 5 0x85858c8c00858c8c8585858c8c8c8585858c8c8c8585858c85858c8c8c8585858c8c8c85 [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_5 : Blocked b0_5 := block b0_5 plan0_5 (by decide +kernel)
def b0_4 : Board := push b0 (entry b0 (idx 283))
set_option maxRecDepth 8000 in
def plan0_4 : Plan := .branch 7 0x8469773e97853e847d848484707d847d7d0095847d84848469847d84848496697e85953e [] [(167,.branch 6 0x858c858c8c8c8c858c858585858c858c8c8c8c858c8585858c858c008585858c858c8c8c [] []),(69,.branch 0 0x848c8c8c8c8c848c8c8c8c8c848c8c8c8c8c848c8c8c8c8c008c8c8c8c8c8c8484848484 [] []),(310,.branch 18 0x8c858c858585858c008c8c8c8c858c858585858c858c8c8c8c858c850085858c858c8c8c858c858c8c8c8c858c008585858c008c8c8c8c858c858500858c858c8c8c8c858c8500858c858c850085858c858c8c8c8c858c858585008c858c8c8c8c858c858500858c858c8c8c858c858c8c8c8c858c858585858c858c8c8c8c008c858585858c858c8c8c8c858c858500858c008c8c8c8c008c858585008c858c8c8c8c858c850085858c858c8c8c8c858c8585858c858c008585858c858c8c8c8c008c858585858c858c8c8c8c858c858585858c858c8c8c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_4 : Blocked b0_4 := block b0_4 plan0_4 (by decide +kernel)
def b0_3 : Board := push b0 (entry b0 (idx 276))
set_option maxRecDepth 8000 in
def plan0_3 : Plan := .branch 2 0x777d7d84007d987d7d84847d6984847d7d84957d7d84847d977d7d84847d7d7e96697095 [] [(174,.branch 3 0x8c84848c8c848c84848c8c84848c8c84848c8c84848c8c848c84848c8c00848c8c84848c [] []),(158,.branch 0 0x848c8c84848c848c8c84848c8c84848c8c84848c8c00848c848c8c84848c8c84848c8c84 [] []),(167,.branch 17 0x84848c84848c8c8c848c8c848c8c848c8c8484848c84008c8c8c848c8c8484848c84848c [] []),(188,.branch 0 0x848c8c84848c848c8c84008c8c84848c8c84848c8c84848c848c8c84848c8c84848c8c84 [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_3 : Blocked b0_3 := block b0_3 plan0_3 (by decide +kernel)
def b0_2 : Board := push b0 (entry b0 (idx 256))
set_option maxRecDepth 8000 in
def plan0_2 : Plan := .branch 0 0x85858c757c858c8c85989a8c9975989785968c00857d768c85858c96958585858c666685 [] [(65,.branch 9 0x8c008585858c8c8c8585858c85858c8c8c8585858c8c8c858c8c8585858c8c8c8585858c [] []),(78,.branch 2 0x8c8c8585858c85858c8c8c8585858c8c8c8585858c8c8c858c8c8585858c8c008585858c [] []),(80,.branch 2 0x7e7e7e8c8c7e7e7e7e8c8c7e8c8c8c7e7e8c7e7e7e8c8c7e7e7e7e8c8c7e7e7e7e8c007e [] []),(87,.branch 2 0x85858c8585858c8c858c8c8c85858c8585858c8c858c8c8c85858c85858585858c858585 [] []),(83,.branch 2 0x8c8c8585858c85858c8c8c8585858c8c8c8585858c8c8c858c8c8585858c8c8c8585858c [] []),(86,.branch 2 0x85858c858585008c858c8c8c85858c8585858c8c858c8c8c85858c85858585858c858585 [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_2 : Blocked b0_2 := block b0_2 plan0_2 (by decide +kernel)
def b0_1 : Board := push b0 (entry b0 (idx 255))
set_option maxRecDepth 8000 in
def plan0_1 : Plan := .branch 16 0x3e706f957d97846f706f847d6f8496846f958c85843e700e84007c6f843e858c747c7d84 [] [(320,.branch 2 0x8c8585858c85858c8c8c8585858c8c8c8585858c8c8c858c8c8585858c8c8c8585858c [] []),(229,.branch 0 0x8c858c850085858c858c8c8c8c858c858585858c858c8c8c8c858c858585858c858c8c8c [] []),(306,.branch 2 0x8c8c84848c848c8c84848c8c84848c8c84848c8c84848c848c8c84848c8c84848c8c84 [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_1 : Blocked b0_1 := block b0_1 plan0_1 (by decide +kernel)
def b0_0 : Board := push b0 (entry b0 (idx 254))
set_option maxRecDepth 8000 in
def plan0_0 : Plan := .branch 3 0x756f843e986f76846f707084843e700e6f7698846f969784706f847685006f967695848c [] [(206,.branch 15 0x8c8c848c8c8484848c84848c84848c84848c8c8c848c8c8400848c84848c8c8c848c8c84 [] []),(220,.branch 18 0x85858c8c8c858c8c8585858c8c8c8585858c8c008585858c85858c8c008585858c8c8c8585858c8c8c85008c8585858c8c8c8585858c8c8c8585850085858c8c8c8585858c8c00858c8c8585858c85858c8c8c8585858c8c8c8585858c008c858c8c858585008c008585858c8c8c8585858c8585008c8c8585858c8c8c8585858c8c8c858c8c8585858c8c8c858585008585008c8c858c008585858c008c8585858c8c8c8585858c85858c8c8c8585858c8c8c8585858c008c858c8c858585008c008585858c8c8c8585858c8585008c8c8585858c8c8c85 [] []),(219,.branch 2 0x8c8c8585858c85858c8c8c8585858c8c8c8585858c8c8c858c8c8585858c8c8c85858500 [] []),(240,.branch 18 0x8c858c858585858c008c8c8c8c858c858585858c858c8c8c8c858c850085858c858c8c8c858c858c8c8c8c858c008585858c008c8c8c8c858c858500858c858c8c8c8c858c8500858c858c850085858c858c8c8c8c858c858585008c858c8c8c8c858c858500858c858c8c8c858c858c8c8c8c858c858585858c858c8c8c8c008c858585858c858c8c8c8c858c858500858c008c8c8c8c008c858585008c858c8c8c8c858c850085858c858c8c8c8c858c8585858c858c008585858c858c8c8c8c008c858585858c858c8c8c8c858c858585858c858c8c8c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_0 : Blocked b0_0 := block b0_0 plan0_0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0 : Blocked b0 :=
  splitBoard b0 4 0x69846f6666849c6f84999b6f9a6699988475706f84767d003e846f757c84846997969585 [254,255,256,276,283,279,282,286] (by decide +kernel)
    (children_cons no0_0 (children_cons no0_1 (children_cons no0_2 (children_cons no0_3 (children_cons no0_4 (children_cons no0_5 (children_cons no0_6 (children_cons no0_7 children_nil))))))))
end Leaf15_138
end
end W25S
namespace W25S
noncomputable section
namespace Leaf15_93
def init : Board := initBoard ([-4,-3,1,2,3,4],[-4,-3,-2,1,2,3],[-3,-1,1,2,3,4])
def b0 : Board := push init (entry init (1, 6, 2))
def b0_7 : Board := push b0 (entry b0 (idx 144))
set_option maxRecDepth 8000 in
def plan0_7 : Plan := .branch 16 0x3e706f957d97846f706f847d6f8496846f958c85843e700e84007c6f843e858c747c7d84 [] [(320,.branch 2 0x8c8585858c85858c8c8c8585858c8c8c8585858c8c8c858c8c8585858c8c8c8585858c [] []),(229,.branch 0 0x8c858c850085858c858c8c8c8c858c858585858c858c8c8c8c858c858585858c858c8c8c [] []),(306,.branch 2 0x8c8c84848c848c8c84848c8c84848c8c84848c8c84848c848c8c84848c8c84848c8c84 [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_7 : Blocked b0_7 := block b0_7 plan0_7 (by decide +kernel)
def b0_6 : Board := push b0 (entry b0 (idx 137))
set_option maxRecDepth 8000 in
def plan0_6 : Plan := .branch 4 0x7d7e8470707e98847e3e97840e703e777e8c3e847e857c84967e848c957e7e7d7c007476 [] [(261,.branch 0 0x8c8c858c008c85858c8585858c8c858c8c8c85858c8585858c8c858c8c8c8c8c858c8c8c [] []),(265,.branch 2 0x8c858c8c8c85858c8585858c8c858c8c8c85858c8585858c8c858c8c8c8c8c858c8c8c [] []),(282,.branch 0 0x858c8585008c8c858c8c8c858c858c8c8c858c858c8c8c85858c8585858c8c858c8c8c85 [] []),(286,.branch 1 0x8c858c8c8c85858c0085858c858c8585858c858c8585858c8c858c8c8c85858c8585858c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_6 : Blocked b0_6 := block b0_6 plan0_6 (by decide +kernel)
def b0_5 : Board := push b0 (entry b0 (idx 143))
set_option maxRecDepth 8000 in
def plan0_5 : Plan := .branch 16 0x7e978c957e7e7e678c677e7e757e6e9667958c857e3e8c8c7e7c00757e7e7e758c7c7e7e [] [(320,.branch 3 0x8c8c8585858c85858c8c8c8585858c8c8c8585858c8c8c858c8c8585858c8c008585858c [] []),(222,.branch 0 0x8c8c858c008c85858c8585858c8c858c8c8c85858c8585858c8c858c8c8c8c8c858c8c8c [] []),(334,.branch 18 0x8585008c8c858c008585858c8c8c858585008c8c8585858c85858c008c8585858c8c8c8585858c8c8c858c8c8585858c8c8c8585858c008c8585858c85858c8c008585858c008c858c8c8585858c85858c8c8c8585858c008c8585858c8c8c85008c8585858c8c8c8585858c008c8585858c85858c8c008585858c8c8c8585858c8c8c858c8c858585008c8c8585858c85858c008c858c8c8585858c8c008585858c8c8c8585858c85858c8c8c858585008c8c8585858c8c00858c8c8585858c8c8c8585858c8c8c8585850085858c8c8c8585858c8c8c85 [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_5 : Blocked b0_5 := block b0_5 plan0_5 (by decide +kernel)
def b0_4 : Board := push b0 (entry b0 (idx 136))
set_option maxRecDepth 8000 in
def plan0_4 : Plan := .branch 16 0x95776f7e7d977e7670767e7d967e4c00767e8c857e6f700e7e7d84967e95767e857c7d7e [] [(341,.branch 3 0x8c858c858585858c858c8c8c8c858c858585858c858c8c8c8c858c850085858c858c8c8c [] []),(243,.branch 6 0x858c858c8c8c8c858c008585858c858c8c8c8c858c8585858c858c858585858c858c8c8c [] []),(306,.branch 3 0x858c8585858c8c858c8c8c858c858c8c8c858c858c8c8c85858c8585008c8c858c8c8c85 [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_4 : Blocked b0_4 := block b0_4 plan0_4 (by decide +kernel)
def b0_3 : Board := push b0 (entry b0 (idx 129))
set_option maxRecDepth 8000 in
def plan0_3 : Plan := .branch 1 0x8c7e988c8c7e7598977c85677e8c7c007e8c7c967e753e678c7e678c8c7e7e8c957e7e8c [] [(109,.branch 3 0x858c8585858c8c858c8c8c858c858c8c8c858c858c8c8c85008c8585858c8c858c8c8c85 [] []),(124,.branch 17 0x84848c84848c8c8c848c8c848c8c848c8c8400848c84848c8c8c848c8c8484848c84848c [] []),(137,.branch 0 0x7e8c857e008c84858c8484858c7e848c8c7e847c8c8484857e8c857e7e8c8c7e848c8c7e [] []),(144,.branch 16 0x8c8c848c8c8484848c84848c84848c84848c8c8c848c8c8484008c84848c8c8c848c8c84 [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_3 : Blocked b0_3 := block b0_3 plan0_3 (by decide +kernel)
def b0_2 : Board := push b0 (entry b0 (idx 124))
set_option maxRecDepth 8000 in
def plan0_2 : Plan := .branch 1 0x76846f758c84756f8497856f7475979684708c00847d766f7d846f7070848485956f0e7d [] [(109,.branch 9 0x8c8c858585008c8c8585858c85858c8c8c8585858c8c8c858c8c8585858c8c8c8585858c [] []),(129,.branch 17 0x84848c84848c8c8c848c8c848c8c848c8c8400848c84848c8c8c848c8c8484848c84848c [] []),(136,.branch 6 0x858c858c8c8c8c858c008585858c858c8c8c8c858c8585858c858c858585858c858c8c8c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_2 : Blocked b0_2 := block b0_2 plan0_2 (by decide +kernel)
def b0_1 : Board := push b0 (entry b0 (idx 122))
set_option maxRecDepth 8000 in
def plan0_1 : Plan := .branch 1 0x767e976e8c7e7597964c8576746e4c757e847e7d7e0074767d7e7684847e7e957e850e7d [] [(110,.branch 18 0x8c008c858585858c858c8c8c8c858c858500858c858c8c8c8c858c008585858c008c8c8c858c858c8c8c8c858c850085858c858c8c8c8c858c858585008c858c8c8c8c858c0085858c858c008585858c858c8c8c8c008c858585858c858c8c8c8c858c858585858c858c8c8c008c858c8c8c8c858c858500858c858c8c8c8c858c858585858c008c8c8c8c858c858585858c858c8c8c8c858c858585858c858c8c8c8c858c008585858c858c8c8c8c008c8585858c858c850085858c858c8c8c8c858c858585008c858c8c8c8c858c858500858c858c8c8c [] []),(137,.branch 0 0x858c8585008c8c858c8c8c858c858c8c8c858c858c8c8c85858c8585858c8c858c8c8c85 [] []),(144,.branch 0 0x8c858c850085858c858c8c8c8c858c858585858c858c8c8c8c858c858585858c858c8c8c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_1 : Blocked b0_1 := block b0_1 plan0_1 (by decide +kernel)
def b0_0 : Board := push b0 (entry b0 (idx 110))
set_option maxRecDepth 8000 in
def plan0_0 : Plan := .branch 1 0x7d8c3e8c8c8c753e979685677d8c968c8c8c7c858c953e677d8c678c8c8c8c00847d7d7d [] [(122,.branch 18 0x8c008c858585858c858c8c8c8c858c858500858c858c8c8c8c858c008585858c008c8c8c858c858c8c8c8c858c850085858c858c8c8c8c858c858585008c858c8c8c8c858c0085858c858c008585858c858c8c8c8c008c858585858c858c8c8c8c858c858585858c858c8c8c008c858c8c8c8c858c858500858c858c8c8c8c858c858585858c008c8c8c8c858c858585858c858c8c8c8c858c858585858c858c8c8c8c858c008585858c858c8c8c8c008c8585858c858c850085858c858c8c8c8c858c858585008c858c8c8c8c858c858500858c858c8c8c [] []),(136,.branch 3 0x8c858c858585858c858c8c8c8c858c858585858c858c8c8c8c858c850085858c858c8c8c [] []),(137,.branch 2 0x8c858c8c8c85858c8585858c8c858c8c8c85858c8585858c8c858c8c8c8c8c858c8c8c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_0 : Blocked b0_0 := block b0_0 plan0_0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0 : Blocked b0 :=
  splitBoard b0 1 0x767e9c9a8c7e759c9b998567749a99987e707c977e963e677d7e6770707e7e95006f0e7d [110,122,124,129,136,143,137,144] (by decide +kernel)
    (children_cons no0_0 (children_cons no0_1 (children_cons no0_2 (children_cons no0_3 (children_cons no0_4 (children_cons no0_5 (children_cons no0_6 (children_cons no0_7 children_nil))))))))
end Leaf15_93
end
end W25S
namespace W25S
noncomputable section
namespace Leaf15_75
def init : Board := initBoard ([-4,-3,1,2,3,4],[-4,-3,-2,1,2,3],[-3,-1,1,2,3,4])
def b0 : Board := push init (entry init (1, 3, 5))
def b0_7 : Board := push b0 (entry b0 (idx 279))
set_option maxRecDepth 8000 in
def plan0_7 : Plan := .branch 2 0x7c703e857e8c843e9870977e8485708c8c8576858c709585748c7e8596958c0084847675 [] [(170,.branch 3 0x8c8585858c85858c8c8c8585858c8c8c8585858c8c8c858c8c8585858c8c8c8585858c [] []),(163,.branch 3 0x8c8585858c8c858c8c8c858c858c8c8c858c858c8c8c85858c8585858c8c858c8c8c85 [] []),(184,.branch 18 0x85858c8c00858c8c858585008c8c8585858c8c8c8585858c8585008c8c8585858c008c8585858c8c8c858c8c8585858c008c8585858c8c8c8585858c85858c8c8c858585008c8c85008c8585858c85858c8c8c8585858c008c8585858c8c8c858c8c8585858c8c8c8585858c8c8c8585858c85858c8c008585858c8c8c8585858c8c8c858c8c8585858c8c008585858c85858c8c8c858c8c8585858c8c8c8585858c008c8585858c85858c8c8c8585858c8c008585858c8c8c858c8c8585858c8c8c858585008c008585858c85858c008c8585858c8c8c85 [] []),(186,.branch 18 0x85858c8c00858c8c858585008c8c8585858c8c8c8585858c8585008c8c8585858c8c8c8585858c8c8c858c8c8585858c008c8585858c8c8c8585858c85858c8c8c858585008c8c85008c8585858c85858c8c8c8585858c8c8c8585858c008c858c8c8585858c8c8c8585858c8c8c8585858c8585008c8c8585858c8c8c8585858c8c8c858c8c8585858c8c008585858c85858c8c8c858c8c8585858c8c8c8585858c008c8585858c85858c8c8c8585858c8c008585858c8c8c85008c8585858c8c8c858585008c008585858c85858c008c8585858c8c8c85 [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_7 : Blocked b0_7 := block b0_7 plan0_7 (by decide +kernel)
def b0_6 : Board := push b0 (entry b0 (idx 276))
set_option maxRecDepth 8000 in
def plan0_6 : Plan := .branch 2 0x7c7d7585007d98759770847e8485707d7d857d7c7d706e96957d7e85857d7d7e7d847075 [] [(167,.branch 3 0x8c8585858c8c858c8c8c858c858c8c8c858c858c8c8c85858c8585858c8c858c8c8c85 [] []),(169,.branch 0 0x858c8585858c8c858c8c8c858c858c8c8c858c008c8c8c85858c8585858c8c858c8c8c85 [] []),(186,.branch 1 0x8c858c858585858c858c8c8c8c858c858585008c858c8c8c8c858c858585858c858c8c8c [] []),(188,.branch 1 0x8c858c858585858c858c8c8c8c858c858585008c858c8c8c8c858c858585858c858c8c8c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_6 : Blocked b0_6 := block b0_6 plan0_6 (by decide +kernel)
def b0_5 : Board := push b0 (entry b0 (idx 269))
set_option maxRecDepth 8000 in
def plan0_5 : Plan := .branch 6 0x84988c95973e85840085756e7d0e848c7d776e3e7d84967585957e853e8484857d6e6e85 [] [(304,.branch 9 0x848c8c84848c8c84848c8c848c84848c8c00848c8c84848c8c84848c8c84848c8c84848c [] []),(156,.branch 18 0x8c84848c8c848c84848c8c00848c8c84848c8c84848c8c848c84008c8c84848c8c84848c848c8c84848c848c8c84848c8c84848c8c84848c8c00848c848c8c84848c8c84008c8c84008c8c84848c848c8c84848c8c84848c8c00848c8c84008c848c8c00848c8c84848c8c848c84008c8c848c00848c8c84848c8c84848c8c84848c8c848c84848c8c84848c8c84008c848c8c84848c848c8c84008c8c84848c8c84008c8c84848c848c8c84848c8c84848c8c848c84848c8c848c84848c8c84848c8c00848c8c00848c8c848c84848c8c84848c8c84848c [] []),(303,.branch 18 0x8c84848c8c848c84848c8c00848c8c84848c8c84848c8c848c84008c8c84848c8c84008c848c8c84848c848c8c84848c8c84848c8c84848c8c00848c848c8c84848c8c84008c8c84008c8c84848c848c8c84848c8c84848c8c00848c8c84848c848c8c00848c8c84848c8c848c84008c8c848c00848c8c84848c8c84848c8c84848c8c848c84848c8c84848c8c84848c848c8c84848c848c8c84008c8c84848c8c84008c8c84848c848c8c84848c8c84848c8c848c84848c8c848c84008c8c84008c8c84848c8c00848c8c848c84848c8c84848c8c84848c [] []),(306,.branch 9 0x8c858c8c8c85858c8585858c8c858c8c8c008c858c8c8c85858c8585858c8c858c8c8c85 [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_5 : Blocked b0_5 := block b0_5 plan0_5 (by decide +kernel)
def b0_4 : Board := push b0 (entry b0 (idx 268))
set_option maxRecDepth 8000 in
def plan0_4 : Plan := .branch 11 0x8597773e85848485766e6e85008c857e77767c957485966e6e857d8495853e6e7e857c84 [] [(194,.branch 18 0x8c84848c8c848c84848c8c00848c8c84848c8c84848c8c848c84008c8c84848c8c84848c848c8c84848c848c8c84848c8c84848c8c00848c8c84008c848c8c00848c8c84008c8c84008c8c84848c848c8c84848c8c84848c8c84848c8c84848c848c8c84008c8c84848c8c848c00848c8c848c84848c8c84848c8c84848c8c84848c8c008c84848c8c84848c8c84008c848c8c84008c848c8c00848c8c84008c8c84008c8c84848c848c8c84848c8c84848c8c848c84848c8c848c84848c8c84848c8c00848c8c00848c8c848c84848c8c84848c8c84848c [] []),(191,.branch 0 0x858c8585858c8c858c8c8c858c858c8c8c858c008c8c8c85858c8585858c8c858c8c8c85 [] []),(341,.branch 2 0x8c84848c8c848c84848c8c84848c8c84848c8c84848c8c008c84848c8c84848c8c84848c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_4 : Blocked b0_4 := block b0_4 plan0_4 (by decide +kernel)
def b0_3 : Board := push b0 (entry b0 (idx 267))
set_option maxRecDepth 8000 in
def plan0_3 : Plan := .branch 0 0x85858c757c858c8c85989a8c9975989785968c00857d768c85858c96958585858c666685 [] [(65,.branch 9 0x8c008585858c8c8c8585858c85858c8c8c8585858c8c8c858c8c8585858c8c8c8585858c [] []),(78,.branch 2 0x8c8c8585858c85858c8c8c8585858c8c8c8585858c8c8c858c8c8585858c8c008585858c [] []),(80,.branch 2 0x7e7e7e8c8c7e7e7e7e8c8c7e8c8c8c7e7e8c7e7e7e8c8c7e7e7e7e8c8c7e7e7e7e8c007e [] []),(87,.branch 2 0x85858c8585858c8c858c8c8c85858c8585858c8c858c8c8c85858c85858585858c858585 [] []),(83,.branch 2 0x8c8c8585858c85858c8c8c8585858c8c8c8585858c8c8c858c8c8585858c8c8c8585858c [] []),(86,.branch 2 0x85858c858585008c858c8c8c85858c8585858c8c858c8c8c85858c85858585858c858585 [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_3 : Blocked b0_3 := block b0_3 plan0_3 (by decide +kernel)
def b0_2 : Board := push b0 (entry b0 (idx 265))
set_option maxRecDepth 8000 in
def plan0_2 : Plan := .branch 10 0x8c8484767d00848c8c777e8c848c8c66668c95979a8c997e848c8c98978c8c8484969584 [] [(188,.branch 2 0x848c8c8c8c8c008c8c8c8c8c848c8c8c8c8c848c8c8c8c8c848c8c8c8c8c8c8484848484 [] []),(87,.branch 2 0x848c8c8c8c8c848c8c8c8c8c848c8c8c8c8c848c8c8c8c8c848c8c8c8c8c8c8484848484 [] []),(187,.branch 9 0x848c8c84848c8c84848c8c848c84848c8c00848c8c84848c8c84848c8c84848c8c84848c [] []),(136,.branch 2 0x8c84848c8c848c84848c8c84848c8c84848c8c84848c8c008c84848c8c84848c8c84848c [] []),(184,.branch 2 0x7e7e7e8c8c7e7e7e7e8c007e8c8c8c7e7e8c7e7e7e8c8c7e7e7e7e8c8c7e7e7e7e8c8c7e [] []),(186,.branch 2 0x8c84848c8c848c84008c8c84848c8c84848c8c84848c8c848c84848c8c84848c8c84848c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_2 : Blocked b0_2 := block b0_2 plan0_2 (by decide +kernel)
def b0_1 : Board := push b0 (entry b0 (idx 274))
set_option maxRecDepth 8000 in
def plan0_1 : Plan := .branch 2 0x8c008485857498840e70967e84857074748585777470979596747e858574747085849575 [] [(169,.branch 18 0x8c84848c8c848c84848c8c00848c8c84848c8c84848c8c848c84008c8c84848c8c84848c848c8c84848c848c8c84848c8c84848c8c00848c8c84008c848c8c00848c8c84008c8c84008c8c84848c848c8c84848c8c84848c8c84848c8c84848c848c8c84008c8c84848c8c848c00848c8c848c84848c8c84848c8c84848c8c84848c8c008c84848c8c84848c8c84008c848c8c84008c848c8c00848c8c84008c8c84008c8c84848c848c8c84848c8c84848c8c848c84848c8c848c84848c8c84848c8c00848c8c00848c8c848c84848c8c84848c8c84848c [] []),(184,.branch 18 0x85858c008c858c8c858585008c008585858c8c8c8585858c8585008c8c8585858c8c8c8585858c8c8c858c8c8585858c8c8c858585008c8c8585858c85858c008c858585008c8c85008c8585858c85858c8c8c8585858c008c8585858c8c8c858c8c8585858c8c8c8585858c8c008585858c85858c8c008585858c8c8c8585858c8c8c85008c8585858c8c8c8585858c85858c8c00858c8c8585858c8c8c8585858c008c8585858c85858c8c8c8585858c008c8585858c8c8c858c8c8585858c8c8c8585858c8c008585858c85858c8c008585858c8c8c85 [] []),(170,.branch 0 0x85858c8c8c858c8c8585858c8c8c8585858c8c008585858c85858c8c8c8585858c8c8c85 [] []),(188,.branch 9 0x858c858c8c8c8c858c858500858c858c8c8c8c858c8585858c858c858585858c858c8c8c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_1 : Blocked b0_1 := block b0_1 plan0_1 (by decide +kernel)
def b0_0 : Board := push b0 (entry b0 (idx 261))
set_option maxRecDepth 8000 in
def plan0_0 : Plan := .branch 3 0x8c857e7770848570747485857e749970977e3e70980e9674708597847c700e8496954c [] [(205,.branch 2 0x8c858c858585858c858c8c8c8c858c858585858c858c8c8c8c858c858500858c858c8c8c [] []),(218,.branch 9 0x858c858c8c8c8c858c858585858c858c8c8c8c858c8585858c008c858585858c858c8c8c [] []),(225,.branch 0 0x8c84848c8c848c84848c8c84848c8c84848c8c00848c8c848c84848c8c84848c8c84848c [] []),(220,.branch 0 0x857e748c8c848c7484858574748c8584848c8c00848585748584748c8c8484858c747485 [] []),(227,.branch 0 0x85858c8c8c858c8c8585858c8c8c8585858c8c008585858c85858c8c8c8585858c8c8c85 [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_0 : Blocked b0_0 := block b0_0 plan0_0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0 : Blocked b0 :=
  splitBoard b0 4 0x8485706666850e703e777e8c9c66779b85966f70859a999897858c9695858584007c756e [261,274,265,267,268,269,276,279] (by decide +kernel)
    (children_cons no0_0 (children_cons no0_1 (children_cons no0_2 (children_cons no0_3 (children_cons no0_4 (children_cons no0_5 (children_cons no0_6 (children_cons no0_7 children_nil))))))))
end Leaf15_75
end
end W25S

namespace W25S
open W25Q W25I

theorem excludeFifteen (u : ℕ → G) (h : Realised p15 u) : False := by
  obtain ⟨v,hv,c,hc,e⟩ := canonical₁₅ u h
  have ok : okP p15 = true := by decide
  have bad := push_valid (startHit e ok) (init_valid ok hv).1
  simp only [first₁₅,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl
  · exact Leaf15_69.no0 v bad
  · exact Leaf15_138.no0 v bad
  · exact Leaf15_93.no0 v bad
  · exact Leaf15_75.no0 v bad

end W25S
end

section
namespace W25Q
open W25I W25S W25M Finset

set_option maxRecDepth 4096 in
theorem orientDouble :
    (List.range 7).all (fun i => (List.range 7).all fun j =>
      !(owned i && owned j && i != j && i+j != 7) || orbits4.any fun s =>
        signed4 s && lift3 (sigma s) (i,j,j) == (2,1,1)) = true := by
  decide +kernel

theorem signed_only (u : ℕ → G) (h : Realised p4 u)
    (i j k : ℕ) (a : signed i) (b : signed j) (c : signed k) (hit : Hit p4 u (i,j,k)) :
    ∃ v, Realised p4 v ∧ Hit p4 v (2,1,1) := by
  have dbl (l m : ℕ) (d : signed l) (e : signed m)
      (eq : lab4 u l = lab4 u m + lab4 u m) :
      ∃ v, Realised p4 v ∧ Hit p4 v (2,1,1) := by
    have nz := lab_ne h e.bound.1 e.bound.2
    have ne : l ≠ m := by
      rintro rfl
      exact nz (add_eq_left.mp eq.symm)
    have opp : l + m ≠ 7 := by
      intro bad
      have q := d.opposite u bad
      rw [eq] at q
      exact nz (triple_zero q)
    have hm : Hit p4 u (l,m,m) := by
      refine ⟨d.bound.1,e.bound.1,e.bound.1,?_⟩
      change lab4 u l = atLabel u p4.2.1 m + atLabel u p4.2.2 m
      rw [e.second,e.third,eq]
    have q := List.all_eq_true.mp (List.all_eq_true.mp orientDouble l
      (List.mem_range.mpr d.bound.1)) m (List.mem_range.mpr e.bound.1)
    have tst : (owned l && owned m && l != m && l + m != 7) = true := by
      simp only [Bool.and_eq_true,bne_iff_ne,owned_iff]
      exact ⟨⟨⟨d,e⟩,ne⟩,opp⟩
    simp only [tst,Bool.not_true,Bool.false_or,List.any_eq_true,Bool.and_eq_true,
      beq_iff_eq] at q
    obtain ⟨s,_,ok,idx⟩ := q
    obtain ⟨v,link⟩ := perm4 u s ok h
    exact ⟨_,v,idx ▸ link _ hm⟩
  have eq := hit.2.2.2
  change lab4 u i = atLabel u p4.2.1 j + atLabel u p4.2.2 k at eq
  rw [b.second,c.third] at eq
  have non : j + k ≠ 7 := by
    intro bad
    exact lab_ne h a.bound.1 a.bound.2 (eq.trans (b.opposite u bad))
  have ij : i ≠ j := by
    rintro rfl
    exact lab_ne h c.bound.1 c.bound.2 (add_eq_left.mp eq.symm)
  have ik : i ≠ k := by
    rintro rfl
    exact lab_ne h b.bound.1 b.bound.2 (add_eq_right.mp eq.symm)
  have cases : j = k ∨ i + j = 7 ∨ i + k = 7 := by
    unfold signed at a b c
    omega
  rcases cases with rfl|j'|k'
  · exact dbl i j a b eq
  · apply dbl k i c a
    calc
      _ = lab4 u i + (lab4 u j + lab4 u k) := by rw [← add_assoc,a.opposite u j',zero_add]
      _ = lab4 u i + lab4 u i := by rw [← eq]
  · apply dbl j i b a
    calc
      _ = (lab4 u j + lab4 u k) + lab4 u i := by
        rw [add_assoc,add_comm (lab4 u k),a.opposite u k',add_zero]
      _ = lab4 u i + lab4 u i := by rw [← eq]

def star4 (i : ℕ) := i == 3 || i == 4
def once (x : Cell) : Bool :=
  let a := star4 x.1
  let b := star4 x.2.1
  let c := star4 x.2.2
  (a || b || c) && !(a && (b || c)) && !(b && c)

def Thin (H : Cell → Prop) : Prop := Many (fun x => regular x ∧ H x ∧ once x = true)

theorem restr {u : ℕ → G} (g : Realised p4 u)
    (deny : ∀ v, Realised p4 v → Hit p4 v (2,1,1) → False) : Thin (Hit p4 u) := by
  obtain ⟨B,num,all,avoid⟩ := g.five
  refine ⟨B,num,?_,avoid⟩
  intro M hM
  obtain ⟨matchM,regularM⟩ := all M hM
  have size : M.card = 6 := matchM.1.trans (by decide)
  let X := marks M Prod.fst
  let Y := marks M (fun t => t.2.1)
  let Z := marks M (fun t => t.2.2)
  have a : X.card ≤ 2 := mark_card size matchM.2.1
  have b : Y.card ≤ 2 := mark_card size matchM.2.2.1
  have c : Z.card ≤ 2 := mark_card size matchM.2.2.2
  have sub : M ⊆ X ∪ (Y ∪ Z) := by
    intro t ht
    by_contra bad
    obtain ⟨reg,hit⟩ := regularM t ht
    unfold regular at reg
    simp only [mem_union,X,Y,Z,marks,mem_filter,ht,true_and] at bad
    have small : t.1 < 7 ∧ t.2.1 < 7 ∧ t.2.2 < 7 := ⟨hit.1,hit.2.1,hit.2.2.1⟩
    obtain ⟨v,hv,e⟩ := signed_only u g t.1 t.2.1 t.2.2 (by unfold signed;omega)
      (by unfold signed;omega) (by unfold signed;omega) hit
    exact deny v hv e
  have count := card_le_card sub
  have c₁ := card_union_add_card_inter X (Y ∪ Z)
  have c₂ := card_union_add_card_inter Y Z
  have n₁ : X ∩ (Y ∪ Z) = ∅ := card_eq_zero.mp (by omega)
  have n₂ : Y ∩ Z = ∅ := card_eq_zero.mp (by omega)
  refine ⟨matchM,?_⟩
  intro t ht
  have u₀ := sub ht
  have u₁ : t ∉ X ∩ (Y ∪ Z) := by rw [n₁]; simp
  have u₂ : t ∉ Y ∩ Z := by rw [n₂]; simp
  refine ⟨(regularM t ht).1,(regularM t ht).2,?_⟩
  simp only [X,Y,Z,marks,mem_union,mem_inter,mem_filter,ht,true_and] at u₀ u₁ u₂
  simp [once,star4]
  tauto

noncomputable section
variable {t : Board} {u : ℕ → G} {bs : List ℕ}

structure Tiny (t : Board) (u : ℕ → G) : Prop where
  valid : Valid t u
  thin : Thin (HitAt t u)

theorem Tiny.next {x : Form} (h : x.read u = 0) (v : Tiny t u) :
    Tiny (push t x) u := by
  have eq : HitAt (push t x) u = HitAt t u := by
    funext y
    apply propext
    simp only [HitAt,entry,Form.read_minus,Form.read_plus,sub_eq_zero,push,push_read h]
    simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add,← mul_add,mul_right_inj' x.scalar_ne]
  exact ⟨push_valid h v.valid,by rw [eq]; exact v.thin⟩

theorem start4 (v : Realised p4 u) (h : Thin (Hit p4 u))
    {x : Cell} (hit : Hit p4 u x) :
    Tiny (push (initBoard p4) (entry (initBoard p4) x)) u := by
  have ok : okP p4 = true := by decide
  apply Tiny.next (startHit hit ok)
  refine ⟨(init_valid ok v).1,?_⟩
  have eq : HitAt (initBoard p4) u = Hit p4 u := by
    simp only [okP,Bool.and_eq_true] at ok
    obtain ⟨⟨a,b⟩,c⟩ := ok
    funext y
    simp only [HitAt,Hit,entry,initBoard,Form.read_minus,Form.read_plus,sub_eq_zero,
      read_lab a,read_lab b,read_lab c]
  rw [eq]
  exact h

def trim (t : Board) (i z : ℕ) (ks : List ℕ) : Bool :=
  if i < 18 then (sweep t ks ((plane (i/6) (i%6+1)).filter once) z).length ≤ 1
  else W25M.check (sweep t ks ((allCells W25S.singles).filter once) z)

def mini : ℕ → Board → Plan → Bool
  | 0, _, _ => false
  | n+1, t, .branch i z _ kids =>
    (kids.all fun q => mini n (push t (entry t (idx q.1))) q.2) &&
      trim t i z (kids.map Prod.fst)

theorem trim_false (v : Tiny t u) (b : Bans t u bs) (i z : ℕ)
    (ok : trim t i z bs = true) : False := by
  have thin := v.thin
  unfold Thin at thin
  unfold trim at ok
  split at ok
  · rename_i hi
    have k := Nat.mod_lt i (by decide : 0 < 6)
    obtain ⟨c,d,h,g,ne,x,y⟩ := thin.two (i/6) (i%6+1) (by omega)
      (mem_Icc.mpr (by omega))
    let ls := sweep t bs ((plane (i/6) (i%6+1)).filter once) z
    have lc : c ∈ ls := keep v.valid b h.2.1 (List.mem_filter.mpr
      ⟨this_plane ⟨h.1,h.2.1⟩ x,h.2.2⟩) z
    have ld : d ∈ ls := keep v.valid b g.2.1 (List.mem_filter.mpr
      ⟨this_plane ⟨g.1,g.2.1⟩ y,g.2.2⟩) z
    have n := (List.toFinset_card_le ls).trans (of_decide_eq_true ok)
    exact ne (card_le_one.mp n _ (List.mem_toFinset.mpr lc) _ (List.mem_toFinset.mpr ld))
  · refine W25M.no_many _ ?_ ok thin
    intro c h
    exact keep v.valid b h.2.1 (List.mem_filter.mpr ⟨ordinary ⟨h.1,h.2.1⟩,h.2.2⟩) z

theorem mini_sound (n : ℕ) (p : Plan) (v : Tiny t u) (ok : mini n t p = true) : False := by
  induction n generalizing t p with
  | zero => simp [mini] at ok
  | succ n ih =>
    obtain ⟨i,z,w,kids⟩ := p
    rw [mini,Bool.and_eq_true,List.all_eq_true] at ok
    refine trim_false v ?_ i z ok.2
    intro j hj e
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hj
    exact ih _ (v.next e) (ok.1 p hp)

def SmallBad (t : Board) : Prop := ∀ u, Tiny t u → False
theorem smallBlock (t : Board) (p : Plan) (ok : mini 8 t p = true) : SmallBad t :=
  fun _ v => mini_sound 8 p v ok

def GroupBad (t : Board) (ks : List ℕ) : Prop :=
  ∀ k ∈ ks, SmallBad (push t (entry t (idx k)))

theorem smallSplit (t : Board) (i z : ℕ) (ks : List ℕ)
    (ok : trim t i z ks = true) (bs : GroupBad t ks) : SmallBad t := by
  intro u v
  refine trim_false v ?_ i z ok
  intro k hk e
  exact bs k hk u (v.next e)

theorem group_cons {t : Board} {k : ℕ} {ks : List ℕ}
    (x : SmallBad (push t (entry t (idx k)))) (xs : GroupBad t ks) :
    GroupBad t (k::ks) := by
  intro n h
  rcases List.mem_cons.mp h with rfl|e
  · exact x
  · exact xs n e
theorem group_nil {t : Board} : GroupBad t [] := by simp [GroupBad]
end
end W25Q
end

section
namespace W25Q
open W25S
noncomputable section
namespace Leaf4_155
def init : Board := initBoard ([-5,-4,1,2,4,5],[-5,-4,1,3,4,5],[-5,-4,-3,2,4,5])
def b0 : Board := push init (entry init (3, 1, 1))
def b0_3 : Board := push b0 (entry b0 (idx 194))
set_option maxRecDepth 8000 in
def plan0_3 : Plan := .branch 3 0x951a97671a986796976700956796951a [] [(244,.branch 7 0x8c978c968c8c8c008c8c8c8c8c668c95 [] [(66,.branch 18 0x8c8c8c8c8c008c8c8c8c008c8c8c008c8c008c8c8c8c8c8c8c8c8c008c8c8c8c008c8c8c8c8c8c8c8c8c8c008c8c008c8c008c8c008c8c8c8c8c8c8c8c8c8c00008c8c8c8c8c8c008c8c8c8c8c8c8c8c8c8c008c8c8c8c8c008c8c8c8c008c8c [] []),(262,.branch 9 0x8c8c8c8c8c8c8c8c8c008c8c8c8c8c8c [] []),(311,.branch 18 0x8c8c8c8c8c8c8c008c8c008c8c00008c8c8c8c8c8c8c8c8c8c8c8c008c8c8c00008c8c8c8c8c8c8c8c8c8c008c8c008c8c008c8c008c8c8c8c8c8c8c8c8c8c00008c8c8c008c8c8c8c8c8c8c8c8c8c8c8c00008c8c008c8c008c8c8c8c8c8c8c [] [])]),(232,.branch 5 0x8c668c96667c4b958c8c008c8c958c4b [] [(323,.branch 1 0x8c8c8c8c008c8c8c8c8c8c8c8c8c8c8c [] []),(332,.branch 1 0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c00 [] [])]),(240,.branch 0 0x8c968c4b4b967c66008c8c8c8c958c66 [] [(66,.branch 18 0x8c8c008c8c008c8c8c8c008c8c8c8c8c8c008c8c8c8c8c8c8c8c8c008c8c8c8c8c8c008c8c8c8c8c008c8c8c8c8c8c8c8c008c8c008c8c8c8c8c8c8c8c8c8c008c8c8c8c8c8c8c008c8c8c8c8c8c008c8c8c8c8c8c8c8c8c008c8c8c8c008c8c [] []),(94,.branch 18 0x8c8c008c8c8c8c008c8c008c8c008c8c8c8c8c8c8c8c8c8c8c8c8c008c8c8c008c8c008c8c8c8c8c008c8c8c8c8c8c8c8c008c8c008c8c8c8c8c8c8c8c8c8c008c8c8c8c008c8c8c8c8c8c8c8c8c008c8c008c8c8c008c8c008c8c8c8c8c8c8c [] [])]),(236,.branch 3 0x8c8c8c8c8c008c8c8c8c8c8c8c8c8c8c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_3 : SmallBad b0_3 := smallBlock b0_3 plan0_3 (by decide +kernel)
def b0_2 : Board := push b0 (entry b0 (idx 187))
set_option maxRecDepth 8000 in
def plan0_2 : Plan := .branch 3 0x97959867951a6796986797956796951a [] [(243,.branch 1 0x7c8c4b7c9766968c76768c77667695 [] [(108,.branch 18 0x778c7c008c7c7c8c7c8c8c7c007c8c777c7c778c008c777c777c008c8c8c007c8c007c77008c777c7c778c00777c008c7c8c8c7c8c007c778c7c7c8c7c778c00007c8c777c8c8c7c8c7c7c8c778c7c008c8c007c777c008c008c777c7c7c778c [] []),(127,.branch 18 0x778c7c7c8c007c777c8c8c7c007c8c8c7c00778c7c8c8c7c777c008c8c77007c8c007c77008c777c7c778c00777c008c7c8c8c7c8c007c778c7c7c8c7c778c00007c8c8c7c778c008c7c7c8c778c7c7c8c77007c8c7c7c8c008c777c7c00778c [] []),(131,.branch 18 0x7776768c76778c00768c8c76008c8c76767777768c76768c7776008c8c00008c8c007677008c777676778c007776008c768c8c768c0076778c76768c76778c00008c8c768c0076778c76768c7776768c8c00008c768c8c76008c777676777776 [] [])]),(232,.branch 1 0x76968c4b9695667c8c76768c8c667600 [] [(131,.branch 1 0x768c8c768c00767c8c76768c8c76768c [] []),(143,.branch 18 0x8c777c7c777c008c7c8c8c7c7c008c8c007c8c777c778c00777c008c778c7c008c7c7c8c7c778c007c8c8c7c8c007c777c8c8c7c8c007c778c7c7c8c7c778c007c008c8c008c777c8c7c7c8c8c777c7c778c7c008c007c77008c777c007c8c77 [] [])]),(244,.branch 7 0x8c9776967776008c8c76768c76668c95 [] [(66,.branch 18 0x768c77768c007677768c8c768c76008c8c00768c768c8c767776008c76778c76008c77768c76768c7776008c768c8c76768c8c768c0076778c76768c76778c008c76008c76778c008c76768c768c777676778c768c76768c008c77768c00768c [] []),(262,.branch 18 0x7c7c778c7c778c007c8c8c7c8c8c007c8c777c7c8c7c7c8c777c008c7c008c8c008c777c8c7c7c8c777c008c7c8c8c7c7c8c8c7c8c007c778c7c7c8c7c778c008c8c007c8c007c778c7c7c8c7c7c778c7c008c8c7c8c8c7c008c777c8c777c7c [] []),(311,.branch 18 0x767777767776008c768c8c768c00008c8c76767776778c007776008c768c8c00008c77768c76768c7776008c768c8c76768c8c768c0076778c76768c76778c008c00008c008c77768c76768c76777776768c8c008c007677008c77768c767677 [] [])]),(240,.branch 0 0x8c9776964b967c66008c777676958c66 [] [(66,.branch 18 0x8c8c007c8c007c777c8c8c7c7c7c778c7c008c8c7c8c8c7c777c008c8c777c7c777c008c7c8c8c7c008c777c8c7c7c8c7c8c8c7c8c007c778c7c7c8c7c778c007c7c778c7c778c008c7c7c8c8c8c007c8c777c7c8c7c7c8c008c777c7c008c8c [] []),(87,.branch 18 0x8c77007c777c008c7c8c8c7c7c00778c7c7c8c777c778c00777c008c8c8c7c00777c008c7c8c8c7c008c777c8c7c7c8c7c8c8c7c8c007c778c7c7c8c7c778c007c00778c008c777c8c7c7c8c8c77007c8c8c7c008c007c77008c777c7c7c8c77 [] []),(94,.branch 18 0x8c76008c76778c00768c8c76768c777676778c768c76768c7776008c8c00768c7776008c768c8c76008c77768c76768c768c8c768c0076778c76768c76778c00768c77768c0076778c76768c8c76008c8c00768c768c8c76008c777676778c76 [] [])])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_2 : SmallBad b0_2 := smallBlock b0_2 plan0_2 (by decide +kernel)
def b0_1 : Board := push b0 (entry b0 (idx 191))
set_option maxRecDepth 8000 in
def plan0_1 : Plan := .branch 3 0x96981a67989767961a6700956796951a [] [(211,.branch 5 0x8c668c96664b7c968c008c8c8c958c4b [] [(311,.branch 4 0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c00 [] []),(332,.branch 4 0x8c8c8c8c008c8c8c8c8c8c8c8c8c8c8c [] [])]),(244,.branch 10 0x8c978c668c8c8c008c8c8c8c8c968c95 [] [(87,.branch 18 0x8c8c8c8c8c8c008c8c008c8c8c8c008c008c8c8c8c8c8c008c8c8c8c8c8c8c8c008c8c8c8c8c8c008c8c8c8c8c008c8c8c8c008c8c8c8c8c008c8c8c8c8c8c008c008c8c8c8c8c8c8c8c8c008c8c8c8c8c8c8c008c8c8c8c008c8c8c008c8c8c [] []),(136,.branch 9 0x8c8c8c8c8c8c008c8c8c8c8c8c8c8c8c [] []),(332,.branch 18 0x8c8c8c008c8c8c008c008c8c8c8c008c008c8c8c008c8c8c8c8c8c8c8c8c8c8c008c8c8c8c8c8c008c8c8c8c8c008c8c8c8c008c8c8c8c8c008c8c8c8c8c8c008c8c8c8c8c8c8c8c8c8c8c008c8c8c008c008c8c8c8c008c008c8c8c008c8c8c [] [])]),(236,.branch 3 0x8c8c8c8c8c008c8c8c8c8c8c8c8c8c8c [] []),(243,.branch 0 0x8c958c964b7c9566008c8c8c8c4b8c66 [] [(94,.branch 18 0x8c8c8c008c8c8c008c008c8c008c8c8c8c8c8c8c008c8c8c8c8c8c8c8c8c008c8c008c8c008c8c8c8c8c8c8c8c8c8c8c8c8c008c8c8c8c8c008c8c8c8c8c8c008c8c8c8c8c8c8c8c8c8c8c008c8c8c008c008c8c8c8c008c008c8c8c8c8c8c8c [] []),(87,.branch 18 0x8c8c8c8c8c8c008c8c008c8c008c8c8c8c8c8c8c8c8c8c008c8c8c8c8c8c008c8c008c8c008c8c8c8c8c8c8c8c8c8c8c8c8c008c8c8c8c8c008c8c8c8c8c8c008c008c8c8c8c8c8c8c8c8c008c8c8c8c8c8c8c008c8c8c8c008c8c8c8c8c8c8c [] [])])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_1 : SmallBad b0_1 := smallBlock b0_1 plan0_1 (by decide +kernel)
def b0_0 : Board := push b0 (entry b0 (idx 163))
set_option maxRecDepth 8000 in
def plan0_0 : Plan := .branch 3 0x979896679897679696671a956796951a [] [(211,.branch 4 0x769677669666957c77767677774b7600 [] [(275,.branch 4 0x767777767776008c7776767777767677 [] []),(290,.branch 18 0x778c7c008c007c777c77777c7c7c77777c00778c008c777c777c7c7777777c7c777c7c777c77777c7c778c00777c008c7c77777c777c7c77777c008c7c778c00007c8c777c778c008c007c77778c7c008c77007c777c008c008c777c7c00778c [] [])]),(240,.branch 4 0x7c8c667c66979677767677774b7695 [] [(255,.branch 18 0x8c77007c777c7c777c77777c7c00778c007c8c777c77777c777c7c77778c7c00777c008c7c778c00008c777c8c007c777c77777c777c7c77777c008c7c778c007c7c7777008c777c8c007c778c77007c77777c7c8c007c77008c777c007c8c77 [] []),(274,.branch 18 0x8c77007c777c008c7c77777c7c7c7777007c8c777c778c00777c7c7777777c7c777c008c7c778c00008c777c8c007c777c77777c777c7c77777c008c7c778c007c00778c7c77777c8c007c778c77007c778c7c00777c7c77008c777c007c8c77 [] []),(275,.branch 18 0x8c76007c767c8c00767c7c76767c7c76007c8c767c76008c7c76767c7c76767c7c76008c767c8c00008c7c768c00767c767c7c767c76767c7c76008c767c8c00768c7c007c76767c8c00767c8c76007c7c00768c767c7c76008c7c76007c8c76 [] [])]),(244,.branch 10 0x779776668c0076777776767776967795 [] [(87,.branch 18 0x767c7c767c76008c767c7c768c76007c7c76767c767c8c007c76767c007c8c76008c7c768c00767c7c76767c767c7c76767c7c767c76767c7c76008c767c8c007c00768c767c7c768c00767c767c7c76768c7c007c76767c008c7c767c76767c [] []),(136,.branch 18 0x7c7c77777c778c007c77777c8c77007c77777c7c777c008c777c7c77007c8c77008c777c8c007c77777c7c777c77777c7c77777c777c7c77777c008c7c778c00778c7c00777c7c778c007c777c7c77777c00778c7c77777c008c777c77777c7c [] []),(332,.branch 18 0x768c7c008c00767c767c7c768c76007c7c00768c008c7c767c76767c007c8c76008c7c768c00767c7c76767c767c7c76767c7c767c76767c7c76008c767c8c007c76767c767c8c008c00767c768c7c00767c7c767c76008c008c7c767c00768c [] [])]),(243,.branch 0 0x779776964b7c9566008c777676957766 [] [(79,.branch 18 0x778c7c008c007c777c77777c007c8c777c00778c008c777c777c7c778c77007c8c007c77008c777c7c77777c777c7c777c77777c777c7c77777c008c7c778c007c7c77777c778c008c007c77778c7c0077777c7c777c008c008c777c7c00778c [] []),(87,.branch 18 0x77777c7c777c008c7c77777c007c8c777c7c77777c778c00777c7c778c77007c8c007c77008c777c7c77777c777c7c777c77777c777c7c77777c008c7c778c007c00778c7c77777c8c007c7777777c7c778c7c00777c7c77008c777c7c7c7777 [] []),(94,.branch 18 0x7c76767c767c8c00767c7c76007c8c76767c7c767c76008c7c76767c8c76007c8c00767c008c7c76767c7c767c76767c767c7c767c76767c7c76008c767c8c00768c7c007c76767c8c00767c7c76767c7c00768c767c7c76008c7c76767c7c76 [] [])])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_0 : SmallBad b0_0 := smallBlock b0_0 plan0_0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0 : SmallBad b0 :=
  smallSplit b0 2 0x70989670989770779670958c70778c00 [163,191,187,194] (by decide +kernel)
    (group_cons no0_0 (group_cons no0_1 (group_cons no0_2 (group_cons no0_3 group_nil))))
end Leaf4_155
end
end W25Q
namespace W25Q
open W25S
noncomputable section
namespace Leaf4_156
def init : Board := initBoard ([-5,-4,1,2,4,5],[-5,-4,1,3,4,5],[-5,-4,-3,2,4,5])
def b0 : Board := push init (entry init (3, 1, 2))
def b0_5 : Board := push b0 (entry b0 (idx 244))
set_option maxRecDepth 8000 in
def plan0_5 : Plan := .branch 3 0x8c77708c9770957770961a70951a70 [] [(232,.branch 5 0x8c668c95667c96958c8c8c8c8c4b007c [] [(332,.branch 18 0x8c8c8c008c8c8c008c8c8c8c8c8c008c008c8c8c008c8c8c8c8c8c8c8c8c8c8c008c8c8c8c8c8c008c8c8c8c8c008c8c8c8c8c8c8c8c8c8c8c8c8c008c8c008c8c8c8c8c8c8c8c8c008c8c8c8c8c8c008c008c8c8c8c008c8c008c8c008c8c8c [] []),(324,.branch 18 0x8c8c8c8c8c8c008c8c8c8c8c8c8c008c008c8c8c8c8c8c008c8c8c8c8c8c8c8c008c8c8c8c8c8c008c8c8c8c8c008c8c8c8c8c8c8c8c8c8c8c8c8c008c8c008c8c008c8c8c8c8c8c008c8c8c8c8c8c8c8c8c8c008c8c8c8c8c008c8c008c8c8c [] [])]),(212,.branch 0 0x76978c4b7c4b96668c0076778c957666 [] [(66,.branch 18 0x768c77768c0076777776008c8c76008c8c00768c768c8c7676778c0076778c76008c77768c76768c7776008c768c8c768c007677008c777676778c007776008c8c76008c76778c00008c7776768c777676778c768c76768c8c0076778c00768c [] []),(79,.branch 18 0x768c7c008c76768c7c76008c8c76007c8c76768c008c7c76767c8c00768c8c76008c7c768c76768c7c76008c768c8c768c00767c008c7c76767c8c007c76008c8c76007c768c8c76008c7c76768c7c00768c8c767c76008c8c00767c8c76768c [] []),(94,.branch 18 0x7c7c778c7c778c00777c008c8c8c007c8c777c7c8c7c7c8c7c778c007c008c8c008c777c8c7c7c8c777c008c7c8c8c7c8c007c77008c777c7c778c00777c008c8c8c007c8c007c77008c777c7c7c778c7c008c8c7c8c8c7c8c007c778c777c7c [] [])]),(236,.branch 0 0x769777967c4b95668c00767777957666 [] [(79,.branch 18 0x768c7c008c00767c7c76767c8c76007c7c00768c008c7c76767c7c76007c8c76008c7c768c00767c7c76767c767c7c767c76767c767c7c76767c8c007c76008c7c76767c767c8c00008c7c76768c7c00767c7c767c76008c8c00767c7c00768c [] []),(87,.branch 18 0x767c7c767c76008c7c76767c8c76007c7c76767c767c8c00767c7c76007c8c76008c7c768c00767c7c76767c767c7c767c76767c767c7c76767c8c007c76008c7c00768c767c7c76008c7c76767c7c76768c7c007c76767c8c00767c7c76767c [] []),(94,.branch 18 0x7c7c77777c778c00777c7c778c77007c77777c7c777c008c7c77777c007c8c77008c777c8c007c77777c7c777c77777c777c7c777c77777c7c778c00777c008c778c7c00777c7c77008c777c7c7c77777c00778c7c77777c8c007c7777777c7c [] [])])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_5 : SmallBad b0_5 := smallBlock b0_5 plan0_5 (by decide +kernel)
def b0_4 : Board := push b0 (entry b0 (idx 243))
set_option maxRecDepth 8000 in
def plan0_4 : Plan := .branch 10 0x76987766008c77701a97777697961a95 [] [(87,.branch 18 0x777776707776008c77707c96007c8c967076777770778c007677957c8c95007c8c007677008c77707677957c77707c96967c70777c95777670778c007776008c7c00958c7c957776008c777077777670968c7c00967c70778c00767770767777 [] [(268,.branch 18 0x8c8c8c8c8c8c008c8c8c8c8c008c8c8c8c8c8c8c8c8c8c008c8c008c8c00008c8c008c8c008c8c8c8c8c008c8c8c8c8c8c8c8c8c8c008c8c8c8c8c008c8c008c8c00008c8c008c8c008c8c8c8c8c8c8c8c8c8c008c8c8c8c8c008c8c8c8c8c8c [] []),(304,.branch 18 0x8c8c8c8c8c8c008c8c8c8c00008c8c008c8c8c8c8c8c8c008c8c8c8c8c8c008c8c008c8c008c8c8c8c8c8c8c8c8c8c00008c8c8c8c8c8c8c8c8c8c008c8c008c8c008c8c8c8c8c8c008c8c8c8c8c8c8c008c8c00008c8c8c8c008c8c8c8c8c8c [] [])]),(136,.branch 9 0x76958c967776008c7c7676951a7c7776 [] [(327,.branch 18 0x8c8c8c8c8c008c8c8c8c8c8c008c8c8c8c008c8c8c8c008c8c8c8c8c8c8c008c8c008c8c008c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c008c8c008c8c8c8c008c8c8c00008c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c008c8c8c008c8c [] []),(323,.branch 18 0x7c76767c767c8c007c76767c007c8c76767c7c767c76008c767c7c768c76007c8c00767c008c7c76767c7c767c76767c7c76767c767c7c76767c8c007c76008c768c7c007c76767c008c7c767c76767c7c00768c767c7c768c00767c767c7c76 [] [])]),(187,.branch 11 0x8c668c978c008c8c8c8c8c8c8c968c95 [] [(94,.branch 9 0x8c8c8c008c8c8c8c8c8c8c8c8c8c8c8c [] []),(143,.branch 18 0x8c8c8c8c8c8c008c8c8c8c8c008c8c8c8c8c8c8c8c8c8c008c8c008c8c00008c8c008c8c008c8c8c8c8c008c8c8c8c8c8c8c8c8c8c008c8c8c8c8c008c8c008c8c00008c8c008c8c008c8c8c8c8c8c8c8c8c8c008c8c8c8c8c008c8c8c8c8c8c [] []),(290,.branch 18 0x8c8c8c8c8c008c8c8c8c8c8c008c8c8c8c008c8c8c8c8c8c8c8c008c8c8c008c8c008c8c008c8c8c8c8c008c8c8c8c8c8c8c8c8c8c008c8c8c8c8c008c8c008c8c8c008c8c8c8c00008c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c008c8c8c008c8c [] [])]),(332,.branch 11 0x778c70978c007c77961a70771a709695 [] [(94,.branch 18 0x8c8c8c008c8c8c008c8c8c8c008c8c8c8c8c8c8c008c8c8c8c8c8c8c8c8c008c8c008c8c008c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c008c8c008c8c8c8c8c8c8c8c8c008c8c8c8c8c8c008c008c8c8c8c008c8c008c8c8c8c8c8c [] []),(195,.branch 18 0x8c8c8c008c8c8c8c8c8c8c00008c8c8c8c8c8c8c008c8c8c8c8c8c8c8c8c008c8c008c8c008c8c8c8c8c8c8c8c8c8c00008c8c8c8c8c8c8c8c8c8c008c8c008c8c8c8c8c8c8c8c8c008c8c8c8c8c8c00008c8c8c8c8c008c8c008c8c8c8c8c8c [] []),(290,.branch 18 0x778c7c008c007c77777c7c77007c8c777c00778c008c777c7c77777c8c77007c8c007c77008c777c7c77777c777c7c77777c7c777c77777c7c778c00777c008c7c7c77777c778c00008c777c778c7c0077777c7c777c008c8c007c777c00778c [] [])])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_4 : SmallBad b0_4 := smallBlock b0_4 plan0_4 (by decide +kernel)
def b0_3 : Board := push b0 (entry b0 (idx 236))
set_option maxRecDepth 8000 in
def plan0_3 : Plan := .branch 3 0x978c96768c0076779676761a76771a95 [] [(204,.branch 1 0x8c4b76974b7c6696008c777676668c95 [] [(108,.branch 18 0x768c8c008c76768c7776008c8c7676777776768c008c777676778c00008c8c76768c8c768c0076778c76768c76778c008c007677008c777676778c007776008c8c767677768c8c76008c7776768c8c00008c8c767776008c8c0076777776768c [] []),(127,.branch 18 0x768c8c768c00767c7c76008c8c76768c7c00768c768c8c76767c8c00007c8c76768c8c768c00767c8c76768c767c8c008c00767c008c7c76767c8c007c76008c8c76768c767c8c00008c7c76768c8c76007c8c768c76768c8c00767c7c00768c [] []),(136,.branch 18 0x7c7c8c777c8c8c7c777c008c8c8c7c00778c7c7c777c008c7c778c00007c8c8c7c8c8c7c8c007c778c7c7c8c7c778c008c007c77008c777c7c778c00777c008c8c8c7c008c7c7c8c008c777c7c7c8c77007c8c8c008c777c8c007c77778c7c7c [] [])]),(240,.branch 4 0x8c968c667c6696958c8c8c8c007c8c4b [] [(274,.branch 18 0x8c8c008c8c8c008c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c008c8c8c8c008c8c8c8c8c008c8c008c8c008c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c008c8c008c8c008c8c8c8c8c8c008c8c8c8c8c008c8c8c8c008c8c8c8c8c008c8c8c8c8c8c [] []),(290,.branch 18 0x8c8c008c8c008c8c8c8c8c8c8c8c8c8c8c008c8c8c8c008c8c8c8c8c008c8c8c8c8c008c8c008c8c008c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c008c8c008c8c8c8c008c8c8c00008c8c8c8c8c008c8c8c8c8c8c8c8c8c8c008c8c8c008c8c [] [])]),(244,.branch 0 0x769777967c4b95668c00767777957666 [] [(79,.branch 18 0x768c7c008c00767c7c76767c8c76007c7c00768c008c7c76767c7c76007c8c76008c7c768c00767c7c76767c767c7c767c76767c767c7c76767c8c007c76008c7c76767c767c8c00008c7c76768c7c00767c7c767c76008c8c00767c7c00768c [] []),(87,.branch 18 0x767c7c767c76008c7c76767c8c76007c7c76767c767c8c00767c7c76007c8c76008c7c768c00767c7c76767c767c7c767c76767c767c7c76767c8c007c76008c7c00768c767c7c76008c7c76767c7c76768c7c007c76767c8c00767c7c76767c [] []),(94,.branch 18 0x7c7c77777c778c00777c7c778c77007c77777c7c777c008c7c77777c007c8c77008c777c8c007c77777c7c777c77777c777c7c777c77777c7c778c00777c008c778c7c00777c7c77008c777c7c7c77777c00778c7c77777c8c007c7777777c7c [] [])])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_3 : SmallBad b0_3 := smallBlock b0_3 plan0_3 (by decide +kernel)
def b0_2 : Board := push b0 (entry b0 (idx 240))
set_option maxRecDepth 8000 in
def plan0_2 : Plan := .branch 9 0x669597997c6698974b966695004b7c66 [] [(327,.branch 4 0x7c008c8c7c8c95767677979695777670 [] [(275,.branch 18 0x8c8c008c8c008c8c8c8c8c8c8c8c8c8c8c008c8c8c8c008c8c8c8c8c008c8c8c8c8c008c8c008c8c008c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c008c8c008c8c8c8c008c8c8c00008c8c8c8c8c008c8c8c8c8c8c8c8c8c8c008c8c8c008c8c [] []),(267,.branch 18 0x8c8c007c8c007c77777c008c7c7c778c7c008c8c7c8c8c7c7c778c008c777c7c777c008c7c8c8c7c008c777c8c7c7c8c8c007c77008c777c7c778c00777c008c7c7c778c7c778c00008c777c8c8c007c8c777c7c8c7c7c8c8c007c777c008c8c [] []),(268,.branch 18 0x8c8c008c8c008c8c8c8c8c8c8c8c8c8c8c008c8c8c8c8c8c8c8c008c8c8c8c8c8c8c008c8c8c8c8c008c8c8c8c8c8c8c8c8c8c8c8c008c8c8c8c8c008c8c008c8c8c8c8c8c8c8c00008c8c8c8c8c008c8c8c8c8c8c8c8c8c8c008c8c8c008c8c [] [])]),(131,.branch 4 0x97778c767c767696767796957c00768c [] [(267,.branch 18 0x8c76008c76778c007776008c768c777676778c768c76768c76778c008c00768c7776008c768c8c76008c77768c76768c8c007677008c777676778c007776008c768c77768c007677008c77768c76008c8c00768c768c8c768c00767776778c76 [] []),(274,.branch 18 0x8c8c008c8c8c008c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c008c8c008c8c008c8c8c8c008c8c8c8c8c008c8c8c8c8c8c8c8c8c8c8c8c008c8c8c8c8c008c8c008c8c008c8c8c008c8c008c8c8c8c8c008c8c8c8c008c8c8c8c8c008c8c8c8c8c8c [] []),(291,.branch 18 0x8c76007c767c7c767c76767c768c7c00007c8c767c76767c767c7c767c00768c7c76008c767c8c00008c7c768c00767c7c76767c767c7c76767c8c007c76008c767c7c768c00767c008c7c768c76007c7c76767c008c7c768c00767c007c8c76 [] [])]),(324,.branch 4 0x97768c777c778c007677954b9695764b [] [(268,.branch 18 0x8c8c008c8c8c008c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c008c8c008c8c008c8c8c8c008c8c8c8c8c008c8c8c8c8c8c8c8c8c8c8c8c008c8c8c8c8c008c8c008c8c008c8c8c008c8c008c8c8c8c8c008c8c8c8c008c8c8c8c8c008c8c8c8c8c8c [] []),(263,.branch 18 0x8c8c008c8c8c008c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c008c8c8c8c008c8c8c8c8c008c8c008c8c008c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c008c8c008c8c008c8c8c8c8c8c008c8c8c8c8c008c8c8c8c008c8c8c8c8c008c8c8c8c8c8c [] []),(291,.branch 18 0x8c77007c777c008c777c7c777c7c7777007c8c777c778c007c77777c77777c7c777c008c7c778c00008c777c8c007c77777c7c777c77777c7c778c00777c008c7c00778c7c77777c008c777c8c77007c778c7c00777c7c778c007c77007c8c77 [] [])]),(275,.branch 4 0x97958c767c76008c767c4b969576764b [] [(290,.branch 18 0x8c8c008c8c008c8c8c8c8c8c8c8c8c8c8c008c8c8c8c008c8c8c8c8c008c8c8c8c8c008c8c008c8c008c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c008c8c008c8c8c8c008c8c8c00008c8c8c8c8c008c8c8c8c8c8c8c8c8c8c008c8c8c008c8c [] []),(267,.branch 18 0x8c76007c768c8c767c76008c768c7c00768c8c767c76008c767c8c008c76768c7c76008c768c8c76008c7c768c76768c8c00767c008c7c76767c8c007c76008c768c7c008c76768c008c7c768c76007c8c76768c008c7c768c00767c768c8c76 [] []),(291,.branch 18 0x8c76007c767c8c007c76767c767c7c76007c8c767c76008c767c7c767c76767c7c76008c767c8c00008c7c768c00767c7c76767c767c7c76767c8c007c76008c768c7c007c76767c008c7c768c76007c7c00768c767c7c768c00767c007c8c76 [] [])]),(323,.branch 9 0x70778c007c70968c4b957077704b7c70 [] [(131,.branch 18 0x8c76008c76778c007776008c768c777676778c768c76768c76778c008c00768c7776008c768c8c76008c77768c76768c8c007677008c777676778c007776008c768c77768c007677008c77768c76008c8c00768c768c8c768c00767776778c76 [] []),(275,.branch 18 0x8c76007c767c8c007c76767c767c7c76007c8c767c76008c767c7c767c76767c7c76008c767c8c00008c7c768c00767c7c76767c767c7c76767c8c007c76008c768c7c007c76767c008c7c768c76007c7c00768c767c7c768c00767c007c8c76 [] [])])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_2 : SmallBad b0_2 := smallBlock b0_2 plan0_2 (by decide +kernel)
def b0_1 : Board := push b0 (entry b0 (idx 212))
set_option maxRecDepth 8000 in
def plan0_1 : Plan := .branch 3 0x98977776977676967776008c76968c95 [] [(204,.branch 4 0x7796766696667c95767777767600774b [] [(274,.branch 4 0x7776767776778c007677777676777776 [] []),(290,.branch 18 0x768c7c008c00767c7c76767c7c76767c7c00768c008c7c76767c7c76767c7c76767c7c767c76767c7c76008c767c8c007c76767c767c7c76767c8c007c76008c8c76007c767c8c00008c7c76768c7c00007c8c767c76008c8c00767c7c00768c [] [])]),(232,.branch 4 0x7c8c6695667c968c8c8c8c8c958c4b [] [(279,.branch 5 0x8c8c8c008c8c8c8c8c8c8c8c8c8c8c8c [] []),(274,.branch 5 0x8c8c8c8c8c8c008c8c8c8c8c8c8c8c8c [] [])]),(243,.branch 11 0x8c668c978c008c8c8c8c8c8c8c968c95 [] [(94,.branch 9 0x8c8c8c008c8c8c8c8c8c8c8c8c8c8c8c [] []),(143,.branch 18 0x8c8c8c8c8c8c008c8c8c8c8c008c8c8c8c8c8c8c8c8c8c008c8c008c8c00008c8c008c8c008c8c8c8c8c008c8c8c8c8c8c8c8c8c8c008c8c8c8c8c008c8c008c8c00008c8c008c8c008c8c8c8c8c8c8c8c8c8c008c8c8c8c8c008c8c8c8c8c8c [] []),(290,.branch 18 0x8c8c8c8c8c008c8c8c8c8c8c008c8c8c8c008c8c8c8c8c8c8c8c008c8c8c008c8c008c8c008c8c8c8c8c008c8c8c8c8c8c8c8c8c8c008c8c8c8c8c008c8c008c8c8c008c8c8c8c00008c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c008c8c8c008c8c [] [])]),(244,.branch 0 0x76978c4b7c4b96668c0076778c957666 [] [(66,.branch 18 0x768c77768c0076777776008c8c76008c8c00768c768c8c7676778c0076778c76008c77768c76768c7776008c768c8c768c007677008c777676778c007776008c8c76008c76778c00008c7776768c777676778c768c76768c8c0076778c00768c [] []),(79,.branch 18 0x768c7c008c76768c7c76008c8c76007c8c76768c008c7c76767c8c00768c8c76008c7c768c76768c7c76008c768c8c768c00767c008c7c76767c8c007c76008c8c76007c768c8c76008c7c76768c7c00768c8c767c76008c8c00767c8c76768c [] []),(94,.branch 18 0x7c7c778c7c778c00777c008c8c8c007c8c777c7c8c7c7c8c7c778c007c008c8c008c777c8c7c7c8c777c008c7c8c8c7c8c007c77008c777c7c778c00777c008c8c8c007c8c007c77008c777c7c7c778c7c008c8c7c8c8c7c8c007c778c777c7c [] [])])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_1 : SmallBad b0_1 := smallBlock b0_1 plan0_1 (by decide +kernel)
def b0_0 : Board := push b0 (entry b0 (idx 232))
set_option maxRecDepth 8000 in
def plan0_0 : Plan := .branch 9 0x667c9799956698974b96667c004b9566 [] [(279,.branch 5 0x8c8c7c008c7c70957770979670769577 [] [(323,.branch 18 0x8c8c8c008c8c8c008c8c8c8c8c8c008c008c8c8c008c8c8c8c8c8c8c8c8c8c8c008c8c8c8c8c8c008c8c8c8c8c008c8c8c8c8c8c8c8c8c8c8c8c8c008c8c008c8c8c8c8c8c8c8c8c008c8c8c8c8c8c008c008c8c8c8c008c8c008c8c008c8c8c [] []),(316,.branch 18 0x8c8c8c008c8c8c8c8c8c8c008c8c8c8c008c8c8c008c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c008c8c8c8c8c008c8c008c8c8c8c8c8c8c8c8c8c008c8c008c8c8c8c8c8c8c8c8c008c8c8c8c8c8c008c8c8c8c8c8c008c8c008c8c008c8c8c [] []),(317,.branch 18 0x8c8c7c008c7c7c8c777c008c7c7c8c77007c8c8c008c777c7c778c00778c7c7c8c7c7c8c7c778c007c8c8c7c8c007c778c007c77008c777c7c778c00777c008c7c7c8c777c8c8c7c008c777c8c8c7c00778c7c7c777c008c8c007c77007c8c8c [] [])]),(131,.branch 9 0x767c9798957676978c00767c968c9576 [] [(279,.branch 5 0x8c8c8c008c8c8c8c8c8c8c8c8c8c8c8c [] []),(83,.branch 18 0x8c76007c767c7c767c76767c768c7c00007c8c767c76767c767c7c767c00768c7c76008c767c8c00008c7c768c00767c7c76767c767c7c76767c8c007c76008c767c7c768c00767c008c7c768c76007c7c76767c008c7c768c00767c007c8c76 [] []),(324,.branch 5 0x8c8c8c8c8c8c008c8c8c8c8c8c8c8c8c [] []),(323,.branch 18 0x8c76768c767c8c007c76008c768c8c76007c8c768c76768c767c8c007c00768c8c76768c767c8c00768c8c768c00767c8c00767c008c7c76767c8c007c76008c768c8c768c00767c008c7c768c76768c7c00768c768c8c768c00767c007c8c76 [] [])]),(324,.branch 5 0x8c779770777c008c77704b95704b9695 [] [(316,.branch 18 0x8c8c8c8c8c8c008c8c8c8c008c8c8c00008c8c8c8c8c8c008c8c8c8c8c8c8c8c8c8c8c8c8c8c8c008c8c8c8c8c008c8c008c8c8c8c8c8c8c8c8c8c008c8c008c8c008c8c8c8c8c8c008c8c8c8c8c8c8c8c8c8c00008c8c8c8c008c8c008c8c8c [] []),(305,.branch 18 0x8c8c8c8c8c8c008c8c8c8c8c8c8c008c008c8c8c8c8c8c008c8c8c8c8c8c8c8c008c8c8c8c8c8c008c8c8c8c8c008c8c8c8c8c8c8c8c8c8c8c8c8c008c8c008c8c008c8c8c8c8c8c008c8c8c8c8c8c8c8c8c8c008c8c8c8c8c008c8c008c8c8c [] []),(333,.branch 18 0x8c77007c777c008c777c7c777c7c7777007c8c777c778c007c77777c77777c7c777c008c7c778c00008c777c8c007c77777c7c777c77777c7c778c00777c008c7c00778c7c77777c008c777c8c77007c778c7c00777c7c778c007c77007c8c77 [] [])]),(275,.branch 9 0x767c8c967776008c4b76767c954b7776 [] [(83,.branch 18 0x8c767677768c8c767776008c768c8c00008c8c767776008c76778c007776768c8c76768c76778c00768c8c768c0076778c007677008c777676778c007776008c768c8c008c76768c008c77768c7676777776768c008c77768c007677008c8c76 [] []),(323,.branch 18 0x8c76007c767c8c007c76767c767c7c76007c8c767c76008c767c7c767c76767c7c76008c767c8c00008c7c768c00767c7c76767c767c7c76767c8c007c76008c768c7c007c76767c008c7c768c76007c7c00768c767c7c768c00767c007c8c76 [] [])]),(323,.branch 5 0x8c709795707c8c007c70964b704b9570 [] [(332,.branch 18 0x8c8c8c008c8c8c008c8c8c8c8c8c008c008c8c8c008c8c8c8c8c8c8c8c8c8c8c008c8c8c8c8c8c008c8c8c8c8c008c8c8c8c8c8c8c8c8c8c8c8c8c008c8c008c8c8c8c8c8c8c8c8c008c8c8c8c8c8c008c008c8c8c8c008c8c008c8c008c8c8c [] []),(317,.branch 18 0x8c76768c767c8c007c76008c768c8c76007c8c768c76768c767c8c007c00768c8c76768c767c8c00768c8c768c00767c8c00767c008c7c76767c8c007c76008c768c8c768c00767c008c7c768c76768c7c00768c768c8c768c00767c007c8c76 [] []),(333,.branch 18 0x8c76007c767c8c007c76767c767c7c76007c8c767c76008c767c7c767c76767c7c76008c767c8c00008c7c768c00767c7c76767c767c7c76767c8c007c76008c768c7c007c76767c008c7c768c76007c7c00768c767c7c768c00767c007c8c76 [] [])])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_0 : SmallBad b0_0 := smallBlock b0_0 plan0_0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0 : SmallBad b0 :=
  smallSplit b0 3 0x9a999767999867959767961a67951a00 [232,212,240,236,243,244] (by decide +kernel)
    (group_cons no0_0 (group_cons no0_1 (group_cons no0_2 (group_cons no0_3 (group_cons no0_4 (group_cons no0_5 group_nil))))))
end Leaf4_156
end
end W25Q

namespace W25Q
open W25S W25I

theorem smallFour (deny : ∀ v, Realised p4 v → Hit p4 v (2,1,1) → False)
    (u : ℕ → G) (h : Realised p4 u) : False := by
  obtain ⟨v,hv,c,hc,e⟩ := canonical₄ u h
  have bad := start4 hv (restr hv deny) e
  simp only [first₄,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl
  · exact deny v hv e
  · exact Leaf4_155.no0 v bad
  · exact Leaf4_156.no0 v bad

end W25Q
end

section
namespace W25Q
open W25I W25M W25S Finset
noncomputable section

def second₄ : List Cell := [(2,3,6),(2,3,5),(2,3,3),(2,3,4)]

def action₄ : List (List ℤ × List ℕ) := [
  ([0,1,2,3,4,5],[0,1,2,0,1,2,3,4,5,6,0,1,2,3,4,5,6,0,1,2,3,4,5,6]),
  ([0,1,2,3,-4,-5],[0,1,2,0,6,5,3,4,2,1,0,6,5,3,4,2,1,0,6,5,3,4,2,1]),
  ([0,-3,-1,2,4,5],[1,2,0,0,6,5,4,3,2,1,0,1,2,3,4,5,6,0,6,5,4,3,2,1]),
  ([0,-3,-1,2,-4,-5],[1,2,0,0,1,2,4,3,5,6,0,6,5,3,4,2,1,0,1,2,4,3,5,6]),
  ([0,-2,3,-1,4,5],[2,0,1,0,6,5,4,3,2,1,0,6,5,4,3,2,1,0,1,2,3,4,5,6]),
  ([0,-2,3,-1,-4,-5],[2,0,1,0,1,2,4,3,5,6,0,1,2,4,3,5,6,0,6,5,3,4,2,1])]

def startD : Board := push (initBoard p4) (entry (initBoard p4) (2,1,1))
def hintsD : ℕ := 0x3020000020302030000030200000003363d00000000040b02030536030203020c540200

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
theorem reduceD :
    (sweep startD [] (plane 0 2) hintsD).all (fun x =>
      x == (2,1,1) || action₄.any fun a => validC p4 a.1 a.2 &&
        fit3 p4 a.1 (2,1,1) (2,1,1) && second₄.any (fit3 p4 a.1 x)) = true := by
  decide +kernel

theorem chartD : Chart p4 := by
  constructor
  · intro u l hl i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl <;> interval_cases i <;> exact ⟨rfl,by decide⟩
  · intro u
    norm_num [p4,W25I.eval]
    abel

variable {u : ℕ → G}

theorem hitD (h : Hit p4 u (2,1,1)) (x : Cell) (g : Hit p4 u x) :
    HitAt startD u x := by
  let t := initBoard p4
  let f := entry t (2,1,1)
  have ok : okP p4 = true := by decide
  have hf : f.read u = 0 := startHit h ok
  have eq : HitAt (push t f) u = HitAt t u := by
    funext y
    apply propext
    simp only [HitAt,entry,Form.read_minus,Form.read_plus,sub_eq_zero,push,push_read hf]
    simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add,← mul_add,mul_right_inj' f.scalar_ne]
  change HitAt (push t f) u x
  rw [eq]
  exact ⟨g.1,g.2.1,g.2.2.1,startHit g ok⟩

theorem validD (r : Realised p4 u) (h : Hit p4 u (2,1,1)) : Valid startD u := by
  have ok : okP p4 = true := by decide
  exact push_valid (startHit h ok) (init_valid ok r).1

theorem canonicalD (r : Realised p4 u) (h : Hit p4 u (2,1,1)) :
    ∃ v, Realised p4 v ∧ Hit p4 v (2,1,1) ∧ ∃ x ∈ second₄, Hit p4 v x := by
  obtain ⟨c,d,hc,hd,ne,ac,ad⟩ := r.five.two 0 2 (by decide) (by decide)
  obtain ⟨x,reg,hit,ax,diff⟩ :
      ∃ x, regular x ∧ Hit p4 u x ∧ W25M.axis x 0 = 2 ∧ x ≠ (2,1,1) := by
    by_cases m : c = (2,1,1)
    · exact ⟨d,hd.1,hd.2,ad,fun e => ne (m.trans e.symm)⟩
    · exact ⟨c,hc.1,hc.2,ac,m⟩
  have atx := hitD h x hit
  have b : Bans startD u [] := by simp [Bans]
  have mem := keep (validD r h) b atx (this_plane ⟨reg,atx⟩ ax) hintsD
  have q := List.all_eq_true.mp reduceD x mem
  simp only [Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,diff,false_or] at q
  obtain ⟨⟨f,c⟩,_,⟨valid,co⟩,y,hy,ok⟩ := q
  have bounds : y.1 < 7 ∧ y.2.1 < 7 ∧ y.2.2 < 7 := by
    simp only [second₄,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl <;> decide
  exact ⟨_,chartD.change r valid,chartD.fit valid _ _ h (by decide) co,y,hy,
    chartD.fit valid _ _ hit bounds ok⟩

end
end W25Q
end

section
namespace W25S
noncomputable section
namespace Leaf4_125
def init : Board := W25Q.startD
def b0 : Board := push init (entry init (2, 3, 6))
def b0_7 : Board := push b0 (entry b0 (idx 277))
set_option maxRecDepth 8000 in
def plan0_7 : Plan := .branch 14 0x84858c954b7d7e847c96954b8c00748c7c8c751a8c8485746e757c7e8485746e8c7d7e84 [] [(318,.branch 3 0x848c8c8c8c848c848400848c8c848484848c848c8c8c8c848c848484848c848c8c8c8c84 [] []),(269,.branch 3 0x8c858c8c858c858c85008c858c858c8c858c8c858c8c858c858c85858c858c858c8c858c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_7 : Blocked b0_7 := block b0_7 plan0_7 (by decide +kernel)
def b0_6 : Board := push b0 (entry b0 (idx 275))
set_option maxRecDepth 8000 in
def plan0_6 : Plan := .branch 15 0x676e1a9897848567759998978c7d7d8c7d8c7c9596676e751a7c0085676e751a95848567 [] [(186,.branch 18 0x8c858c85858c858c858c8c00858c858c8c858c858c85858c858c858c8c858c008c85858c008c858c8c858c858c85858c8c858c85008c858c858c8c858c858c85858c858c858c8c858c858c85858c858c858c8c85858c858c8c858c858c85008c858c858c8c858c858c00858c8c858c00858c858c008c8c85858c858c8c858c858c85858c858c858c8c008c858c85008c858c858c8c858c858c00858c8c858c85858c008c858c8c858c858c85858c858c858c8c008c858c85008c858c858c8c85858c008c8c858c008c85858c008c858c8c858c858c85858c [] []),(179,.branch 3 0x8c858c85858c858c858c8c85858c858c8c858c858c00858c858c858c8c858c858c85858c [] []),(312,.branch 18 0x8c858c85858c858c858c8c00858c858c8c858c858c85858c858c008c8c858c008c85858c008c858c8c858c858c85858c8c858c85008c858c858c8c858c858c85858c858c008c8c858c008c85858c008c858c8c85858c858c8c008c858c85858c858c858c8c858c858c85858c8c858c00858c858c858c8c85858c858c8c858c858c85858c858c858c8c008c858c85008c858c858c8c858c858c00858c8c858c85858c008c858c8c858c858c85858c858c858c8c008c858c85008c858c858c8c85858c858c8c858c008c85858c008c858c8c858c858c85858c [] []),(319,.branch 3 0x848c8c8c8c848c008484848c8c848484848c848c8c8c8c848c848484848c848c8c8c8c84 [] []),(270,.branch 3 0x8c858c85858c858c858c8c85008c858c8c858c858c85858c858c858c8c858c858c85858c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_6 : Blocked b0_6 := block b0_6 plan0_6 (by decide +kernel)
def b0_5 : Board := push b0 (entry b0 (idx 274))
set_option maxRecDepth 8000 in
def plan0_5 : Plan := .branch 3 0x84998c756e6799987e6e678598978c678584756e8c0096956e677e96957c67858c957c75 [] [(218,.branch 18 0x8c84848c848c848c8c848c008c84848c008c8c84848c848c848c8c848c848c00848c848c008c8c848c848c84848c848c848c8c848c00848c8c848c848c84848c848c848c8c848c84848c8c848c848c84848c848c848c8c848c84848c8c848c008c84848c008c848c8c008c848c84008c848c848c8c848c848c84848c848c8c84848c848c848c8c848c008c84848c008c848c8c008c848c84008c848c848c8c848c84008c8c848c848c84848c848c848c8c848c008c84848c008c848c8c008c848c84008c848c8c00848c848c008c8c848c848c84848c848c [] []),(219,.branch 19 0x8c858c8c858c00858c85858c008c8c858c8c008c858c858c8c858c85858c85858c858c8c008c8c858c85008c85858c858c008c85858c858c8c858c8c858c00858c85858c008c858c85858c858c8c858c8c858c85858c85858c858c8c008c8c858c858c858c8c858c85858c85858c858c8c858c8c858c858c858c8c008c85858c85008c858c8c858c8c858c85858c00858c858c8c858c8c858c85858c00858c858c8c858c8c858c858c858c8c858c00858c85858c008c8c858c8c008c85858c85008c858c858c85008c858c8c858c8c858c85858c00858c858c008c85858c858c8c858c8c858c00858c85858c008c8c858c8c008c858c858c8c008c85858c85008c858c8c858c8c858c858c008c8c858c85008c85858c858c8c858c8c858c00858c85858c008c858c85858c008c8c858c8c008c85858c85008c858c858c85858c858c8c008c8c858c85008c85858c858c8c858c8c858c00 [0,1,2,0,3,4,5,6,1,2,0,4,5,6,1,2,3,0,3,4,5,6,1,2] []),(229,.branch 3 0x8c858c8c858c858c85858c858c008c8c858c8c858c8c858c858c85858c858c858c8c858c [] []),(236,.branch 18 0x8c84848c848c848c8c848c008c84848c008c8c84008c848c848c8c848c848c00848c848c008c8c848c848c84848c848c848c8c848c00848c8c848c848c84008c848c848c8c848c84848c8c848c848c00848c848c008c8c848c84848c8c848c848c84848c848c848c8c848c848c84848c848c848c8c848c848c84848c848c8c84848c848c848c8c848c008c84848c008c848c8c008c848c84848c848c848c8c848c84008c8c848c848c84848c848c848c8c848c008c84848c008c848c8c008c848c84848c848c8c00848c848c008c8c848c848c84848c848c [] []),(243,.branch 18 0x8c858c8c858c858c85858c008c858c8c008c8c858c8c858c858c00858c858c008c8c858c008c85858c858c858c8c858c858c85858c00858c85858c858c858c8c858c858c00858c858c008c8c858c008c85858c858c858c8c858c8c858c8c858c858c85858c858c858c8c858c8c858c8c858c858c85858c858c858c8c858c8c858c8c858c858c85858c008c858c8c008c858c85008c858c858c8c858c858c85858c85008c85858c858c858c8c858c858c85858c008c858c8c008c858c85008c858c858c8c858c8c008c8c858c008c85858c858c858c8c858c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_5 : Blocked b0_5 := block b0_5 plan0_5 (by decide +kernel)
def b0_4 : Board := push b0 (entry b0 (idx 270))
set_option maxRecDepth 8000 in
def plan0_4 : Plan := .branch 10 0x858c856d8c008c858c66858c858c854b8c85858c85978c858c858c96858c858c85958c85 [] [(87,.branch 3 0x8c858c8c858c858c85858c858c008c8c858c8c858c8c858c858c85858c858c858c8c858c [] []),(136,.branch 3 0x8c858c85858c858c858c8c85008c858c8c858c858c85858c858c858c8c858c858c85858c [] []),(185,.branch 3 0x8c858c8c858c858c85858c858c858c8c858c8c858c8c858c858c85858c858c858c8c858c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_4 : Blocked b0_4 := block b0_4 plan0_4 (by decide +kernel)
def b0_3 : Board := push b0 (entry b0 (idx 269))
set_option maxRecDepth 8000 in
def plan0_3 : Plan := .branch 14 0x8c7e8c8c7e8c7e8c7e008c7e9897678496958c7e8c8c7e8c7e8c7e7e8c7e8c7e8c8c7e8c [] [(206,.branch 18 0x8c84848c848c848c8c848c008c84848c848c8c84008c848c848c8c848c848c00848c848c008c8c848c848c84848c848c848c8c848c84848c8c008c848c84008c848c848c8c848c84848c8c848c848c00848c848c848c8c848c84848c8c848c848c84848c848c848c8c008c848c84848c848c848c8c848c848c00848c848c8c84848c848c848c8c848c008c84848c008c848c8c848c848c84848c848c848c8c848c84008c8c848c848c84848c848c848c8c848c008c84848c008c848c8c848c848c84008c848c8c00848c848c008c8c848c848c84848c848c [] []),(213,.branch 19 0x8c858c8c858c00858c85858c008c8c858c8c858c858c858c8c858c85858c00858c858c8c008c8c858c85008c85858c858c008c85858c858c8c858c8c858c00858c85858c858c858c85008c858c8c858c8c858c85858c00858c858c8c008c8c858c858c008c8c858c85008c85858c858c8c858c8c858c858c858c8c858c85858c85008c858c8c858c8c858c85858c00858c858c8c858c8c858c85858c85858c858c8c008c8c858c858c858c8c858c00858c85858c008c8c858c8c008c85858c85858c858c858c85858c858c8c858c8c858c85858c00858c858c008c85858c858c8c858c8c858c00858c85858c008c8c858c8c008c858c858c8c008c85858c85858c858c8c858c8c858c858c008c8c858c85008c85858c858c8c858c8c858c00858c85858c008c858c85858c008c8c858c8c008c85858c85008c858c858c00858c858c8c008c8c858c85008c85858c858c8c858c8c858c00 [1,0,2,0,3,4,5,6,1,2,0,4,5,6,1,2,3,0,2,1,6,5,4,3] []),(234,.branch 3 0x8c858c8c858c858c85008c858c858c8c858c8c858c8c858c858c85858c858c858c8c858c [] []),(241,.branch 3 0x848c8c008c848c84848c848c848c8c848c84848c8c848c848c84848c848c848c8c848c84 [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_3 : Blocked b0_3 := block b0_3 plan0_3 (by decide +kernel)
def b0_2 : Board := push b0 (entry b0 (idx 263))
set_option maxRecDepth 8000 in
def plan0_2 : Plan := .branch 14 0x666d8c7c4b7d7e6684977c4b4b7d8499989796008c666d749596847e666d74958c7d7e66 [] [(143,.branch 18 0x8c84848c848c848c8c848c008c84848c008c8c84008c848c848c8c848c848c00848c848c008c8c848c848c84848c848c848c8c848c00848c8c848c848c84008c848c848c8c848c84848c8c848c848c00848c848c008c8c848c84848c8c848c848c84848c848c848c8c848c848c84848c848c848c8c848c848c84848c848c8c84848c848c848c8c848c008c84848c008c848c8c008c848c84848c848c848c8c848c84008c8c848c848c84848c848c848c8c848c008c84848c008c848c8c008c848c84848c848c8c00848c848c008c8c848c848c84848c848c [] []),(192,.branch 3 0x848c8c8c8c848c008484848c8c848484848c848c8c8c8c848c848484848c848c8c8c8c84 [] []),(269,.branch 18 0x8c84848c848c848c8c848c008c84848c848c8c84008c848c848c8c848c848c00848c848c008c8c848c848c84848c848c848c8c848c84848c8c008c848c84008c848c848c8c848c84848c8c848c848c00848c848c848c8c848c84848c8c848c848c84848c848c848c8c008c848c84848c848c848c8c848c848c00848c848c8c84848c848c848c8c848c008c84848c008c848c8c848c848c84848c848c848c8c848c84008c8c848c848c84848c848c848c8c848c008c84848c008c848c8c848c848c84008c848c8c00848c848c008c8c848c848c84848c848c [] []),(213,.branch 9 0x848c8c8c8c848c848484848c8c848484848c848c8c8c8c848c840084848c848c8c8c8c84 [] []),(220,.branch 9 0x8c84848c848c848c8c848c84848c8c848c848c84008c848c848c8c848c848c84848c848c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_2 : Blocked b0_2 := block b0_2 plan0_2 (by decide +kernel)
def b0_1 : Board := push b0 (entry b0 (idx 262))
set_option maxRecDepth 8000 in
def plan0_1 : Plan := .branch 10 0x7d8c6e8c8c008c7d677d7d8c987c7d9767857d8c968c8c7d8c7d957d7d8c7d8c1a8c8c7d [] [(137,.branch 18 0x8c848484848c848c8c8c8c00848c8c8c8c848c848400848c848c8c8c8c848c008484848c008c8c8c8c848c848484848c8c848484848c848c8c8c8c848c848400848c848c8c8c8c84848c8c8c8c848c848484848c8c848484848c848c8c8c8c008c848484008c848c8c8c8c848c840084848c848c8c8c8c84008c8c8c8c848c848484848c848c8c8c8c008c848484008c848c8c8c8c848c840084848c8c008484848c008c8c8c8c848c848484848c848c8c8c8c008c848484008c848c8c8c8c84848c8c8c8c848c008484848c008c8c8c8c848c848484848c [] []),(186,.branch 15 0x8c85858c858c858c8c858c858c85858c858c8c00858c858c858c8c858c858c85858c858c [] []),(234,.branch 3 0x848c8c8c8c848c848400848c8c848484848c848c8c8c8c848c848484848c848c8c8c8c84 [] []),(237,.branch 18 0x8c858c85858c858c858c8c00858c858c8c858c858c00858c858c008c8c858c008c85858c008c858c8c858c858c85858c8c858c85858c858c858c8c858c858c00858c858c008c8c858c008c85858c008c858c8c85858c858c8c858c858c85858c858c858c8c858c858c00858c8c858c85858c858c858c8c85008c858c8c858c858c85858c858c858c8c008c858c85008c858c858c8c858c858c85858c8c008c85858c008c858c8c858c858c85858c858c858c8c008c858c85008c858c858c8c85858c008c8c858c008c85858c008c858c8c858c858c85858c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_1 : Blocked b0_1 := block b0_1 plan0_1 (by decide +kernel)
def b0_0 : Board := push b0 (entry b0 (idx 256))
set_option maxRecDepth 8000 in
def plan0_0 : Plan := .branch 9 0x667e7d8c99746d667e859799746d668c98979596008c7e7d7c959685667e7d7c958c6d66 [] [(181,.branch 18 0x8c858c85858c858c858c8c00858c858c8c858c858c00858c858c008c8c858c008c85858c008c858c8c858c858c85858c8c858c85858c858c858c8c858c858c00858c858c008c8c858c008c85858c008c858c8c85858c858c8c858c858c85858c858c858c8c858c858c00858c8c858c85858c858c858c8c85008c858c8c858c858c85858c858c858c8c008c858c85008c858c858c8c858c858c85858c8c008c85858c008c858c8c858c858c85858c858c858c8c008c858c85008c858c858c8c85858c008c8c858c008c85858c008c858c8c858c858c85858c [] []),(180,.branch 19 0x8c858c8c858c00858c85858c008c8c858c8c858c858c858c8c858c85858c00858c858c8c008c8c858c85008c85858c858c008c85858c858c8c858c8c858c00858c85858c858c858c85008c858c8c858c8c858c85858c00858c858c8c008c8c858c858c008c8c858c85008c85858c858c8c858c8c858c858c858c8c858c85858c85008c858c8c858c8c858c85858c00858c858c8c858c8c858c85858c85858c858c8c008c8c858c858c858c8c858c00858c85858c008c8c858c8c008c85858c85858c858c858c85858c858c8c858c8c858c85858c00858c858c008c85858c858c8c858c8c858c00858c85858c008c8c858c8c008c858c858c8c008c85858c85858c858c8c858c8c858c858c008c8c858c85008c85858c858c8c858c8c858c00858c85858c008c858c85858c008c8c858c8c008c85858c85008c858c858c00858c858c8c008c8c858c85008c85858c858c8c858c8c858c00 [1,0,2,0,3,4,5,6,1,2,0,4,5,6,1,2,3,0,2,1,6,5,4,3] []),(275,.branch 18 0x8c858c85858c858c858c8c00858c858c8c858c858c85858c858c008c8c858c008c85858c008c858c8c858c858c85858c8c858c85008c858c858c8c858c858c85858c858c008c8c858c008c85858c008c858c8c85858c858c8c008c858c85858c858c858c8c858c858c85858c8c858c00858c858c858c8c85858c858c8c858c858c85858c858c858c8c008c858c85008c858c858c8c858c858c00858c8c858c85858c008c858c8c858c858c85858c858c858c8c008c858c85008c858c858c8c85858c858c8c858c008c85858c008c858c8c858c858c85858c [] []),(226,.branch 9 0x8c858c8c858c858c85858c858c858c8c008c8c858c8c858c858c85858c858c858c8c858c [] []),(324,.branch 18 0x8c858c8c858c858c85858c008c858c8c008c8c858c8c858c858c00858c858c008c8c858c008c85858c858c858c8c858c858c85858c00858c85858c858c858c8c858c858c00858c858c008c8c858c008c85858c858c858c8c858c8c858c8c858c858c85858c858c858c8c858c8c858c8c858c858c85858c858c858c8c858c8c858c8c858c858c85858c008c858c8c008c858c85008c858c858c8c858c858c85858c85008c85858c858c858c8c858c858c85858c008c858c8c008c858c85008c858c858c8c858c8c008c8c858c008c85858c858c858c8c858c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_0 : Blocked b0_0 := block b0_0 plan0_0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0 : Blocked b0 :=
  splitBoard b0 4 0x8c857e8c768c766766768c6d669c769b9a768c99988c768c769796768c768c954b8c76 [256,262,263,269,270,274,275,277] (by decide +kernel)
    (children_cons no0_0 (children_cons no0_1 (children_cons no0_2 (children_cons no0_3 (children_cons no0_4 (children_cons no0_5 (children_cons no0_6 (children_cons no0_7 children_nil))))))))
end Leaf4_125
end
end W25S
namespace W25S
noncomputable section
namespace Leaf4_124
def init : Board := W25Q.startD
def b0 : Board := push init (entry init (2, 3, 5))
def b0_7 : Board := push b0 (entry b0 (idx 277))
set_option maxRecDepth 8000 in
def plan0_7 : Plan := .branch 14 0x84858c98957d7e847c974b958c00747c7c8c961a7c84746e6e757c7d8485746e8c957e84 [] [(311,.branch 3 0x8c858c8c858c858c85008c858c858c8c858c858c85858c85858c85858c858c858c8c858c [] []),(192,.branch 9 0x8c858c8c858c858c00858c858c858c8c858c858c85858c85858c85858c858c858c8c858c [] []),(269,.branch 3 0x848c8c8c8c848c848400848c8c848484848c8c848484848c8c848484848c848c8c8c8c84 [] []),(318,.branch 3 0x8c858c8c858c858c85008c858c858c8c858c858c85858c85858c85858c858c858c8c858c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_7 : Blocked b0_7 := block b0_7 plan0_7 (by decide +kernel)
def b0_6 : Board := push b0 (entry b0 (idx 275))
set_option maxRecDepth 8000 in
def plan0_6 : Plan := .branch 2 0x7d8c988c8c7d8c7d977d7d8c8c7d967d7d8c8c7d677d7d8c8c7d757d008c7d8c958c8c7d [] [(158,.branch 18 0x8c858c85858c858c858c8c00858c008c8c85858c858c8c85858c858c8c858c008c85858c008c858c8c858c858c85858c8c858c85008c8c858c85858c8c858c85858c858c858c8c858c858c00858c858c858c8c85858c858c8c85008c858c8c85858c858c8c008c858c85008c858c858c8c858c858c85858c8c858c85858c8c858c85858c8c858c85008c858c008c8c85858c008c8c858c858c00858c8c858c85858c8c008c85858c8c858c85858c858c858c8c008c858c85008c858c008c8c85858c858c8c85858c858c8c85008c858c8c858c858c85858c [] []),(179,.branch 3 0x848c8c8c8c848c848484848c8c848484848c8c848400848c8c848484848c848c8c8c8c84 [] []),(186,.branch 18 0x8c848484848c848c8c8c8c00848c8c8c8c84848c8c8c8c84848c8c8c8c848c008484848c008c8c8c8c848c848484848c8c848484008c8c848484848c8c848484848c848c8c8c8c84848c8c8c8c848c848484848c8c848484848c8c848484008c8c848400848c848c8c8c8c84848c8c8c8c848c840084848c8c848484848c8c848484848c8c848484008c848c8c8c8c84848c8c8c8c848c848400848c8c840084848c8c008484848c8c848484848c848c8c8c8c008c848484008c848c8c8c8c84848c8c8c8c84848c8c8c8c84008c8c8c8c848c848484848c [] []),(193,.branch 18 0x8c858c85858c858c858c8c00858c858c8c85858c858c8c85858c858c8c858c008c85858c008c858c8c858c858c85858c8c858c85008c8c858c85858c8c858c85858c858c858c8c858c858c85858c858c858c8c85858c858c8c85858c858c8c00858c858c8c858c858c00858c858c008c8c858c858c85858c8c858c85858c8c858c85858c8c858c85008c858c858c8c85858c858c8c858c858c00858c8c858c85858c8c008c85858c8c858c85858c858c858c8c008c858c85008c858c858c8c85858c008c8c85858c858c8c85008c858c8c858c858c85858c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_6 : Blocked b0_6 := block b0_6 plan0_6 (by decide +kernel)
def b0_5 : Board := push b0 (entry b0 (idx 274))
set_option maxRecDepth 8000 in
def plan0_5 : Plan := .branch 3 0x84998c756e6799987e6e678598978c6785847c757e9600956e677e951a7c67858c1a7c75 [] [(218,.branch 18 0x8c858c8c858c858c85858c008c858c8c008c858c85858c85858c85858c858c008c8c858c008c85858c858c858c8c858c858c85858c008c858c8c858c8c858c8c858c858c85858c858c858c8c858c858c85858c858c858c8c858c858c85858c00858c85008c858c858c8c858c858c00858c858c858c8c858c858c85858c858c858c8c858c8c858c8c008c858c85008c85858c85008c858c858c8c858c858c00858c858c008c8c858c8c858c8c858c858c85858c008c858c8c008c858c85008c858c858c8c858c858c85858c85008c85858c858c858c8c858c [] []),(220,.branch 3 0x8c858c8c858c858c85858c858c858c8c858c858c85008c85858c85858c858c858c8c858c [] []),(229,.branch 3 0x8c858c8c858c858c85858c858c008c8c858c858c85858c85858c85858c858c858c8c858c [] []),(236,.branch 8 0x848c8c848c848c84848c848c8c84848c848c8c84848c848c8c00848c848c848c8c848c84 [] []),(243,.branch 18 0x8c858c8c858c858c85858c008c858c8c008c858c85858c85858c00858c858c008c8c858c008c85858c858c858c8c858c858c85858c008c858c8c858c8c858c8c858c858c00858c858c008c8c858c008c85858c858c858c8c858c858c85858c85858c85858c858c858c8c858c858c85858c858c858c8c858c858c85858c858c858c8c858c8c858c8c008c858c85008c85858c85008c858c858c8c858c858c85858c858c008c8c858c8c858c8c858c858c85858c008c858c8c008c858c85008c858c858c8c858c858c00858c85008c85858c858c858c8c858c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_5 : Blocked b0_5 := block b0_5 plan0_5 (by decide +kernel)
def b0_4 : Board := push b0 (entry b0 (idx 270))
set_option maxRecDepth 8000 in
def plan0_4 : Plan := .branch 10 0x848c8c6d8c008c848466848c8c84844b848c8c848497848c8c848496848c848c8c958c84 [] [(87,.branch 3 0x848c8c848c848c84848c848c848c8c848c848c84848c848c8c84848c848c848c8c848c84 [] []),(136,.branch 2 0x848c8c8c8c848c848484848c8c848484848c8c848484848c8c848484008c848c8c8c8c84 [] []),(185,.branch 3 0x848c8c8c8c848c848484848c8c848484848c8c848484848c8c848484848c848c8c8c8c84 [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_4 : Blocked b0_4 := block b0_4 plan0_4 (by decide +kernel)
def b0_3 : Board := push b0 (entry b0 (idx 269))
set_option maxRecDepth 8000 in
def plan0_3 : Plan := .branch 14 0x7d8c8c8c8c7d8c7d7d007d8c9897678496958c7d7d7d7d8c8c7d7d7d7d8c7d8c8c8c8c7d [] [(206,.branch 3 0x8c858c85858c858c858c8c85858c858c8c85858c858c8c85858c858c8c858c858c00858c [] []),(213,.branch 18 0x8c848484848c848c8c8c8c00848c8c8c8c84848c8c8c8c84848c8c8c8c848c008484848c008c8c8c8c848c848484848c8c848484848c8c848400848c8c840084848c848c8c8c8c84848c8c8c8c848c008484848c8c848484848c8c848484848c8c848400848c848c8c8c8c84848c8c8c8c848c848484848c8c008484848c8c848484848c8c848484008c848c8c8c8c84848c8c8c8c848c848484848c8c840084848c8c008484848c8c848484848c848c8c8c8c008c848484008c848c8c8c8c84848c8c8c8c84848c8c8c8c84008c8c8c8c848c848484848c [] []),(234,.branch 3 0x848c8c8c8c848c848400848c8c848484848c8c848484848c8c848484848c848c8c8c8c84 [] []),(241,.branch 3 0x8c858c00858c858c858c8c85858c858c8c85858c858c8c85858c858c8c858c858c85858c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_3 : Blocked b0_3 := block b0_3 plan0_3 (by decide +kernel)
def b0_2 : Board := push b0 (entry b0 (idx 263))
set_option maxRecDepth 8000 in
def plan0_2 : Plan := .branch 8 0x848c8c988c848c848497848c8c848496848c8c848466848c8c00847d848c848c8c958c84 [] [(73,.branch 18 0x8c84848c848c848c8c848c008c84008c848c848c8c848c84848c8c008c848c00848c848c008c8c848c848c84848c848c848c8c848c848c84848c848c8c84008c848c848c8c008c84848c8c008c848c00848c848c848c8c848c848c84848c848c8c84848c848c848c8c848c84848c8c848c848c84848c848c848c8c848c008c84848c848c8c84848c008c848c8c848c84848c8c848c848c84848c848c008c8c848c848c00848c848c8c84848c848c848c8c848c008c84848c008c848c8c848c848c00848c848c848c8c008c84008c8c848c848c84848c848c [] []),(220,.branch 9 0x848c8c8c8c848c848484848c8c848484848c8c840084848c8c848484848c848c8c8c8c84 [] []),(269,.branch 18 0x8c848484848c848c8c8c8c00848c8c8c8c84848c8c8c8c84848c8c8c8c848c008484848c008c8c8c8c848c848484848c8c848484848c8c848400848c8c840084848c848c8c8c8c84848c8c8c8c848c008484848c8c848484848c8c848484848c8c848400848c848c8c8c8c84848c8c8c8c848c848484848c8c008484848c8c848484848c8c848484008c848c8c8c8c84848c8c8c8c848c848484848c8c840084848c8c008484848c8c848484848c848c8c8c8c008c848484008c848c8c8c8c84848c8c8c8c84848c8c8c8c84008c8c8c8c848c848484848c [] []),(318,.branch 18 0x8c84848c848c848c8c848c008c84848c848c848c8c008c84848c8c848c848c00848c848c008c8c848c848c84848c848c848c8c848c848c84848c848c8c84008c848c848c8c848c84848c8c848c848c00848c848c848c8c848c848c84848c848c8c84848c848c848c8c008c84848c8c848c848c84848c848c008c8c848c848c84848c848c8c84848c008c848c8c848c84848c8c848c848c84848c848c848c8c848c848c00848c848c8c84848c848c848c8c848c008c84848c008c848c8c848c848c84008c848c848c8c848c84008c8c848c848c84848c848c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_2 : Blocked b0_2 := block b0_2 plan0_2 (by decide +kernel)
def b0_1 : Board := push b0 (entry b0 (idx 256))
set_option maxRecDepth 8000 in
def plan0_1 : Plan := .branch 9 0x667e7d8c99746d667e859799746d668c9897959600857d7c7c4b9585667e7d7c4b8c6d66 [] [(181,.branch 18 0x8c858c8c858c858c85858c008c858c8c858c858c85008c85858c00858c858c008c8c858c008c85858c858c858c8c858c858c85858c858c858c8c858c8c858c8c858c858c00858c858c008c8c858c008c85858c858c858c8c858c858c85858c85858c85008c858c858c8c858c858c85858c858c858c8c858c008c85858c858c858c8c858c8c858c8c008c858c85858c85858c85858c858c858c8c858c858c00858c858c008c8c858c8c858c8c858c858c85858c008c858c8c008c858c85858c858c858c8c858c858c00858c85008c85858c858c858c8c858c [] []),(180,.branch 9 0x858c858c8c858c858c85858c858c858c8c858c008c85858c8c858c85858c858c858c8c85 [] []),(275,.branch 2 0x858c858c8c858c858c85858c8c858c85858c8c858c85858c8c858c85008c858c858c8c85 [] []),(226,.branch 9 0x8c858c8c858c858c85858c858c858c8c008c858c85858c85858c85858c858c858c8c858c [] []),(324,.branch 18 0x8c858c8c858c858c85858c008c858c8c008c858c85858c85858c00858c858c008c8c858c008c85858c858c858c8c858c858c85858c008c858c8c858c8c858c8c858c858c00858c858c008c8c858c008c85858c858c858c8c858c858c85858c85858c85858c858c858c8c858c858c85858c858c858c8c858c858c85858c858c858c8c858c8c858c8c008c858c85008c85858c85008c858c858c8c858c858c85858c858c008c8c858c8c858c8c858c858c85858c008c858c8c008c858c85008c858c858c8c858c858c00858c85008c85858c858c858c8c858c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_1 : Blocked b0_1 := block b0_1 plan0_1 (by decide +kernel)
def b0_0 : Board := push b0 (entry b0 (idx 255))
set_option maxRecDepth 8000 in
def plan0_0 : Plan := .branch 3 0x847c8c986e677c987e976785756e8c67961a95757e6e00966e677e851a9567858c849575 [] [(223,.branch 18 0x8c858c8c858c858c85858c008c858c8c858c858c85858c85858c85008c858c008c8c858c008c85858c858c858c8c858c858c85858c858c858c8c858c8c858c8c858c858c85008c858c858c8c858c858c85858c858c858c8c858c008c85858c85858c85858c008c858c8c008c858c85858c858c858c8c858c858c85858c008c858c8c858c8c858c8c008c858c00858c85858c00858c858c858c8c858c008c85858c858c008c8c858c8c858c8c858c858c85858c008c858c8c008c858c00858c858c008c8c858c858c85008c85008c85858c858c858c8c858c [] []),(226,.branch 10 0x858c85858c008c858c8c858c858c85858c858c858c8c858c8c858c8c858c858c85858c85 [] []),(234,.branch 3 0x8c858c8c858c858c85008c858c858c8c858c858c85858c85858c85858c858c858c8c858c [] []),(241,.branch 18 0x8c84848c848c848c8c848c008c84008c848c848c8c848c84848c8c008c848c00848c848c008c8c848c848c84848c848c848c8c848c848c84848c848c8c84008c848c848c8c008c84848c8c008c848c00848c848c848c8c848c848c84848c848c8c84848c848c848c8c848c84848c8c848c848c84848c848c848c8c848c008c84848c848c8c84848c008c848c8c848c84848c8c848c848c84848c848c008c8c848c848c00848c848c8c84848c848c848c8c848c008c84848c008c848c8c848c848c00848c848c848c8c008c84008c8c848c848c84848c848c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_0 : Blocked b0_0 := block b0_0 plan0_0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0 : Blocked b0 :=
  splitBoard b0 4 0x8c857e8c768c766766768c6d669c769b9a8c769998768c8c76974b768c768c96958c76 [255,256,263,269,270,274,275,277] (by decide +kernel)
    (children_cons no0_0 (children_cons no0_1 (children_cons no0_2 (children_cons no0_3 (children_cons no0_4 (children_cons no0_5 (children_cons no0_6 (children_cons no0_7 children_nil))))))))
end Leaf4_124
end
end W25S
namespace W25S
noncomputable section
namespace Leaf4_122
def init : Board := W25Q.startD
def b0 : Board := push init (entry init (2, 3, 3))
def b0_7 : Board := push b0 (entry b0 (idx 277))
set_option maxRecDepth 8000 in
def plan0_7 : Plan := .branch 7 0x7c8c7e9a8c7c8c7c7d997c8c6e747c7c9897857496957d7e8c7c74847c8c008c857e8c7c [] [(164,.branch 8 0x7d858c8c857d857d7c7c7d858c7c7d7d7c8c8c7c7d847c8c857d7c007d8584858c8c857d [] []),(165,.branch 18 0x8c7c84847c8c7c8c7e858c00847e8c8c7e8484858c8c7e847c8c7e7e8c7c8c0084847c8c008c857e8c7c8c7c84847c8c8584007c847e7e847c7c847e8c7c84847c8c7c8c7e7e8c7c847e8c8c7e847e847c0084858c7c84847c8c8c0084847c8c7e847c7c847e84858c8c7e84847e8c8c85847e847c7c847e8c7c8484008c8c7c84847c8c8584007c847e847e8c8c7e847c8c7e7e8c7c8c7c84847c8c7e847c7c847e7e847c0084858c7c84847c8c7c8c7e858c008c7c8484008c7c8c7e7e8c7c847e8c8c8584847e8c8c7e84008c857e8c7c8c7c84847c8c [] []),(211,.branch 19 0x8c858c8c858c00858c85858c008c8c858c8c858c858c858c8c008c85858c85858c858c8c008c8c858c85008c85858c858c008c85858c858c8c858c8c858c00858c00858c858c858c85858c008c8c858c8c858c85858c85858c858c8c008c8c858c858c858c8c858c85858c85008c858c8c858c8c858c858c858c8c858c85858c85858c008c8c858c8c008c85858c00858c858c8c008c8c858c85008c85858c858c8c858c8c008c858c858c8c858c00858c85858c858c8c858c8c858c85858c85858c858c858c00858c858c8c858c8c858c85858c85858c858c858c85008c858c8c858c8c858c00858c85858c008c8c858c8c008c858c858c8c008c85858c00858c858c8c858c8c858c858c858c8c858c85008c85858c858c8c858c8c858c00858c85858c008c858c85858c008c8c858c8c008c85858c85008c858c858c00858c858c8c008c8c858c85008c85858c858c8c858c8c858c00 [1,0,2,0,2,1,5,6,4,3,0,3,2,6,1,5,4,0,3,4,6,5,1,2] []),(212,.branch 18 0x8c848484848c848c8c8c8c00848c8c8c8c84848c8c8c8c84848c8c8c8c848c008484848c008c8c8c8c848c848484848c8c840084848c8c848484008c8c848484848c848c8c8c8c84848c8c8c8c848c848400848c8c848484848c8c848484848c8c848484008c848c8c8c8c84848c8c8c8c848c008484848c8c848484008c8c848484848c8c848484848c848c8c8c8c84848c8c8c8c848c840084848c8c848484848c8c848400848c8c848484848c848c8c8c8c008c848484008c848c8c8c8c84848c8c8c8c84848c8c8c8c84008c8c8c8c848c848484848c [] []),(262,.branch 2 0x848c8c8c8c848c848484848c8c848484008c8c848484848c8c848484848c848c8c8c8c84 [] []),(311,.branch 2 0x8c858c8c858c858c85858c858c858c8c008c8c858c8c858c858c85858c858c858c8c858c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_7 : Blocked b0_7 := block b0_7 plan0_7 (by decide +kernel)
def b0_6 : Board := push b0 (entry b0 (idx 270))
set_option maxRecDepth 8000 in
def plan0_6 : Plan := .branch 10 0x7c8c6e6d8c008c7c67667c8c6d667c7c67856e75989784858c7c96677c8c7c8c95858c7c [] [(88,.branch 2 0x8c858c8c858c858c85858c858c858c8c008c8c858c8c858c858c85858c858c858c8c858c [] []),(137,.branch 2 0x848c8c8c8c848c848484848c8c848484008c8c848484848c8c848484848c848c8c8c8c84 [] []),(185,.branch 3 0x84858c8c857d857d7c7c7d858c7c7d7d7c8c8c00847d7c8c857d7c7c7d857d858c8c857d [] []),(186,.branch 3 0x84858c8c856785847c7c67858c7c84677c8c8c7c8484008c85677c7c848567858c8c8584 [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_6 : Blocked b0_6 := block b0_6 plan0_6 (by decide +kernel)
def b0_5 : Board := push b0 (entry b0 (idx 268))
set_option maxRecDepth 8000 in
def plan0_5 : Plan := .branch 14 0x7d8c8c8c8c7d8c7d7d7d7d8c9897677596958c7d7d7d7d8c8c7d7d007d8c7d8c8c8c8c7d [] [(206,.branch 3 0x8c858c85858c858c858c8c85858c858c8c85858c858c8c85858c858c8c858c858c00858c [] []),(213,.branch 3 0x848c8c8c8c848c848484848c8c848484848c8c848484848c8c848400848c848c8c8c8c84 [] []),(234,.branch 18 0x8c848484848c848c8c8c8c00848c8c8c8c84848c8c8c8c84848c8c8c8c848c008484848c008c8c8c8c848c848484848c8c840084848c8c848484008c8c848484848c848c8c8c8c84848c8c8c8c848c848400848c8c848484848c8c848484848c8c848484008c848c8c8c8c84848c8c8c8c848c008484848c8c848484008c8c848484848c8c848484848c848c8c8c8c84848c8c8c8c848c840084848c8c848484848c8c848400848c8c848484848c848c8c8c8c008c848484008c848c8c8c8c84848c8c8c8c84848c8c8c8c84008c8c8c8c848c848484848c [] []),(241,.branch 3 0x8c858c00858c858c858c8c85858c858c8c85858c858c8c85858c858c8c858c858c85858c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_5 : Blocked b0_5 := block b0_5 plan0_5 (by decide +kernel)
def b0_4 : Board := push b0 (entry b0 (idx 267))
set_option maxRecDepth 8000 in
def plan0_4 : Plan := .branch 14 0x8c7e8c8c7e8c7e8c7e7e8c7e9897677596958c7e8c8c7e8c7e8c7e008c7e8c7e8c8c7e8c [] [(206,.branch 3 0x848c8c848c848c84848c848c848c8c848c84848c8c848c848c84848c848c848c8c008c84 [] []),(213,.branch 3 0x8c858c8c858c858c85858c858c858c8c858c8c858c8c858c858c85008c858c858c8c858c [] []),(234,.branch 19 0x8c858c8c858c00858c85858c008c8c858c8c858c858c858c8c008c85858c85858c858c8c008c8c858c85008c85858c858c008c85858c858c8c858c8c858c00858c00858c858c858c85858c008c8c858c8c858c85858c85858c858c8c008c8c858c858c858c8c858c85858c85008c858c8c858c8c858c858c858c8c858c85858c85858c008c8c858c8c008c85858c00858c858c8c008c8c858c85008c85858c858c8c858c8c008c858c858c8c858c00858c85858c858c8c858c8c858c85858c85858c858c858c00858c858c8c858c8c858c85858c85858c858c858c85008c858c8c858c8c858c00858c85858c008c8c858c8c008c858c858c8c008c85858c00858c858c8c858c8c858c858c858c8c858c85008c85858c858c8c858c8c858c00858c85858c008c858c85858c008c8c858c8c008c85858c85008c858c858c00858c858c8c008c8c858c85008c85858c858c8c858c8c858c00 [1,0,2,0,2,1,5,6,4,3,0,3,2,6,1,5,4,0,3,4,6,5,1,2] []),(241,.branch 18 0x8c84848c848c848c8c848c008c84008c848c8c84848c008c848c8c848c848c00848c848c008c8c848c848c84848c848c848c8c848c84848c8c848c008c84848c848c848c8c848c84848c8c008c848c84848c848c848c8c848c84848c8c848c848c84848c008c848c8c848c848c00848c848c008c8c848c848c84848c008c8c84848c848c848c8c848c848c84848c848c848c8c848c848c84008c848c848c8c848c84848c8c008c848c84848c848c848c8c848c008c84848c008c848c8c848c848c84848c848c8c84008c848c008c8c848c848c84848c848c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_4 : Blocked b0_4 := block b0_4 plan0_4 (by decide +kernel)
def b0_3 : Board := push b0 (entry b0 (idx 263))
set_option maxRecDepth 8000 in
def plan0_3 : Plan := .branch 8 0x746d7e8c984c4d7466841a98984c748497968c848466848c7e7d7c00746d667e958c4d74 [] [(74,.branch 2 0x8c84848c848c848c8c848c848c84848c008c8c84848c848c848c8c848c848c84848c848c [] []),(218,.branch 9 0x8c84848c848c848c8c848c84848c8c848c848c84848c008c848c8c848c848c84848c848c [] []),(219,.branch 9 0x848c8c8c8c848c848484848c8c848484848c8c848484008c8c848484848c848c8c8c8c84 [] []),(317,.branch 14 0x8c848c8c848c848c84848c84848c84848c848c848c8c848c848c84008c848c848c8c848c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_3 : Blocked b0_3 := block b0_3 plan0_3 (by decide +kernel)
def b0_2 : Board := push b0 (entry b0 (idx 262))
set_option maxRecDepth 8000 in
def plan0_2 : Plan := .branch 2 0x7d8c988c8c7d8c7d977d7d8c8c7d757d008c8c7d677d7d8c8c7d967d7d8c7d8c958c8c7d [] [(158,.branch 10 0x858c858c8c008c858c85858c858c858c8c858c858c85858c8c858c85858c858c858c8c85 [] []),(165,.branch 18 0x8c848484848c848c8c8c8c00848c8c8c8c84848c8c8c8c84848c8c8c8c848c008484848c008c8c8c8c848c848484848c8c848484848c8c848484848c8c848400848c848c8c8c8c84848c8c8c8c848c848484848c8c848484848c8c008484848c8c848484008c848c8c8c8c84848c8c8c8c848c848484848c8c848484008c8c848484848c8c840084848c848c8c8c8c84848c8c8c8c848c840084848c8c008484848c8c848400848c8c848484848c848c8c8c8c008c848484008c848c8c8c8c84848c8c8c8c84848c8c8c8c84008c8c8c8c848c848484848c [] []),(186,.branch 3 0x848c8c8c8c848c848484848c8c848484848c8c848484008c8c848484848c848c8c8c8c84 [] []),(193,.branch 3 0x8c858c85858c858c858c8c85858c858c8c85858c858c8c00858c858c8c858c858c85858c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_2 : Blocked b0_2 := block b0_2 plan0_2 (by decide +kernel)
def b0_1 : Board := push b0 (entry b0 (idx 256))
set_option maxRecDepth 8000 in
def plan0_1 : Plan := .branch 8 0x746d668c1a4c4d746d85951a4c4d748c96958c858c66858c7e7d7c00746d667e7d8c4d74 [] [(268,.branch 9 0x858c858c8c858c858c85858c858c858c8c858c858c85008c8c858c85858c858c858c8c85 [] []),(219,.branch 9 0x8c858c8c858c858c85858c858c858c8c858c8c858c8c008c858c85858c858c858c8c858c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_1 : Blocked b0_1 := block b0_1 plan0_1 (by decide +kernel)
def b0_0 : Board := push b0 (entry b0 (idx 255))
set_option maxRecDepth 8000 in
def plan0_0 : Plan := .branch 2 0x8c7e988c7e8c7e8c977e8c7e8c7e758c008c8c7e678c7e8c7e8c967e8c7e8c7e958c7e8c [] [(158,.branch 18 0x8c84848c848c848c8c848c008c84848c848c8c84848c848c848c8c008c848c00848c848c008c8c848c848c84848c848c848c8c848c84848c8c848c848c84848c848c848c8c008c84848c8c848c848c84848c848c848c8c848c00008c8c848c848c84848c008c848c8c848c848c84848c848c848c8c848c848c84848c008c8c84848c848c848c8c848c848c84008c848c848c8c848c848c84008c848c008c8c848c84848c8c008c848c84848c848c848c8c848c008c84848c008c848c8c848c848c00848c848c8c84848c848c008c8c848c848c84848c848c [] []),(165,.branch 19 0x8c858c8c858c00858c85858c008c8c858c8c858c858c858c8c858c85858c85008c858c8c008c8c858c85008c85858c858c008c85858c858c8c858c8c858c00858c85858c858c858c85858c858c8c858c8c858c85858c85008c858c8c008c8c858c858c858c8c858c85858c85858c858c8c858c8c858c008c008c8c858c85858c85858c008c8c858c8c008c85858c00858c858c8c858c8c858c85858c85858c858c8c858c8c008c858c858c8c858c00858c00858c858c8c858c8c858c85858c85858c858c858c00858c858c8c858c8c858c85008c85858c858c858c85008c858c8c858c8c858c00858c85858c008c8c858c8c008c858c858c8c008c85858c00858c858c8c008c8c858c858c858c8c858c85008c85858c858c8c858c8c858c00858c85858c008c858c85858c008c8c858c8c008c85858c85008c858c858c85858c858c8c008c8c858c85008c85858c858c8c858c8c858c00 [0,2,1,0,3,4,6,5,1,2,0,4,5,1,6,2,3,0,3,4,6,5,1,2] []),(186,.branch 3 0x8c858c8c858c858c85858c858c858c8c858c8c858c8c008c858c85858c858c858c8c858c [] []),(193,.branch 3 0x848c8c848c848c84848c848c848c8c848c84848c8c848c008c84848c848c848c8c848c84 [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_0 : Blocked b0_0 := block b0_0 plan0_0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0 : Blocked b0 :=
  splitBoard b0 4 0x8c857e8c768c766766768c6d669c764c4d4d749b769a998c769897768c768c96958c76 [255,256,262,263,267,268,270,277] (by decide +kernel)
    (children_cons no0_0 (children_cons no0_1 (children_cons no0_2 (children_cons no0_3 (children_cons no0_4 (children_cons no0_5 (children_cons no0_6 (children_cons no0_7 children_nil))))))))
end Leaf4_122
end
end W25S
namespace W25S
noncomputable section
namespace Leaf4_123
def init : Board := W25Q.startD
def b0 : Board := push init (entry init (2, 3, 4))
def b0_5 : Board := push b0 (entry b0 (idx 312))
set_option maxRecDepth 8000 in
def plan0_5 : Plan := .branch 13 0x858c97858c858c85968c858c858c95858c85858c7c858c858c85668c858c008c6d858c85 [] [(226,.branch 2 0x8c858c8c858c858c85858c858c858c8c858c8c858c8c858c858c85858c858c858c8c858c [] []),(275,.branch 2 0x8c858c85858c858c858c8c85858c858c8c858c858c85858c858c858c8c858c858c00858c [] []),(324,.branch 2 0x8c858c8c858c858c85858c858c858c8c858c8c858c8c858c858c85008c858c858c8c858c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_5 : Blocked b0_5 := block b0_5 plan0_5 (by decide +kernel)
def b0_4 : Board := push b0 (entry b0 (idx 311))
set_option maxRecDepth 8000 in
def plan0_4 : Plan := .branch 13 0x7e8c7e968c7e8c7e8c977e8c6e6796954c4d6e757c7e84858c7e8c757e8c008c7e4d8c7e [] [(219,.branch 2 0x84858c84857585840085758584858c7585848c7e848c7e8c85757e85848575858c848584 [] []),(317,.branch 3 0x8c858c8c858c858c85858c858c858c8c008c8c858c8c858c858c85858c858c858c8c858c [] []),(268,.branch 3 0x848c8c848c848c84848c848c848c8c848c848c84848c848c8c84848c848c848c8c848c84 [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_4 : Blocked b0_4 := block b0_4 plan0_4 (by decide +kernel)
def b0_3 : Board := push b0 (entry b0 (idx 263))
set_option maxRecDepth 8000 in
def plan0_3 : Plan := .branch 13 0x848c978c8c848c849684848c8c849584848c8c847c84848c8c846684848c008c6d8c8c84 [] [(226,.branch 2 0x848c8c8c8c848c848484848c8c848484848c8c848484848c8c848484848c848c8c8c8c84 [] []),(275,.branch 2 0x848c8c8c8c848c848484848c8c848484848c8c848484848c8c848400848c848c8c8c8c84 [] []),(324,.branch 2 0x848c8c848c848c84848c848c848c8c848c848c84848c848c8c84848c848c848c8c848c84 [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_3 : Blocked b0_3 := block b0_3 plan0_3 (by decide +kernel)
def b0_2 : Board := push b0 (entry b0 (idx 262))
set_option maxRecDepth 8000 in
def plan0_2 : Plan := .branch 13 0x7d8c8c978c7d8c7d7d967d8c6e6796954c4d6e757c7d84858c7d7d757d8c008c8c4d8c7d [] [(219,.branch 2 0x84858c85857585840084758585847d7584858c7d847d7d8c85757d84848575858c858584 [] []),(268,.branch 2 0x848c8c8c8c848c008484848c8c848484848c8c848484848c8c848484848c848c8c8c8c84 [] []),(317,.branch 3 0x8c858c85858c858c858c8c85858c858c8c008c858c85858c858c858c8c858c858c85858c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_2 : Blocked b0_2 := block b0_2 plan0_2 (by decide +kernel)
def b0_1 : Board := push b0 (entry b0 (idx 165))
set_option maxRecDepth 8000 in
def plan0_1 : Plan := .branch 3 0x84858c968567858476976785954b666797968c00847d768c8567764b848567858c958584 [] [(230,.branch 4 0x8c857e8c768c767e85768c84858c7685848584768c84858c768485768c768c85848c76 [] []),(241,.branch 4 0x8c85848c768c766d85768c6d858c7685848584768c84858c768485768c768c85848c76 [] []),(234,.branch 2 0x84858c8c858485847c7c84858c7c84847c8c8c7c74847c8c8584007c848584858c8c8574 [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_1 : Blocked b0_1 := block b0_1 plan0_1 (by decide +kernel)
def b0_0 : Board := push b0 (entry b0 (idx 164))
set_option maxRecDepth 8000 in
def plan0_0 : Plan := .branch 13 0x768c99988c768c769796768c7e6776954c4d7e7d7c7684858c76677d768c008c854d8c76 [] [(219,.branch 3 0x84858c8c858485847c7c84858c7c84847c8c8c7c7d84008c85847c7c848584858c8c857d [] []),(268,.branch 3 0x848c8c8c8c848c848484848c8c848484848c8c848484848c8c848484848c848c8c8c8c84 [] []),(275,.branch 2 0x848c8c8c8c848c848484848c8c848484848c8c848484848c8c848400848c848c8c8c8c84 [] []),(317,.branch 3 0x8c858c8c858c858c85858c858c858c8c858c8c858c8c858c858c85858c858c858c8c858c [] []),(324,.branch 2 0x8c858c8c858c858c85858c858c858c8c858c8c858c8c858c858c85008c858c858c8c858c [] [])]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0_0 : Blocked b0_0 := block b0_0 plan0_0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem no0 : Blocked b0 :=
  splitBoard b0 7 0x768c9a998c768c769897768c6e67764b4c4d6e75969584858c766766768c008c857e8c76 [164,165,262,263,311,312] (by decide +kernel)
    (children_cons no0_0 (children_cons no0_1 (children_cons no0_2 (children_cons no0_3 (children_cons no0_4 (children_cons no0_5 children_nil))))))
end Leaf4_123
end
end W25S

namespace W25S
open W25Q W25I

theorem excludeDouble (u : ℕ → G) (h : Realised p4 u) (edge : Hit p4 u (2,1,1)) : False := by
  obtain ⟨v,hv,g,c,hc,e⟩ := canonicalD h edge
  have bad := push_valid (hitD g c e).2.2.2 (validD hv g)
  simp only [second₄,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl
  · exact Leaf4_125.no0 v bad
  · exact Leaf4_124.no0 v bad
  · exact Leaf4_122.no0 v bad
  · exact Leaf4_123.no0 v bad

end W25S
end

section
namespace W25S
open W25Q W25I

theorem exclude (p : Pattern) (hp : p ∈ short) (u : ℕ → G) (h : Realised p u) : False := by
  have ok : okP p = true := List.all_eq_true.mp (by decide : short.all okP = true) _ hp
  have bad := (init_valid ok h).2
  simp only [short,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact W25Q.smallFour excludeDouble u h
  · exact Leaf7.no0 u bad
  · exact excludeFifteen u h
  · exact Leaf25.no0 u bad
  · exact Leaf27.no0 u bad
  · exact Leaf34.no0 u bad
  · exact Leaf36.no0 u bad
  · exact Leaf41.no0 u bad

theorem seven : W24KRows.SevenGoal := by
  intro X G R x S V A B d
  obtain ⟨p,hp,u,h⟩ := d.realised
  exact exclude p hp u h

end W25S
end

section
namespace W25M
open W24KRows Finset
open scoped Classical

theorem fromSeven (h : W24KRows.SevenGoal) :
    OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro X gc L cap flat low c M G g fam sep priv small Z zs lim pair total per used
    x xZ S cover R hr two full uniq others cond bound cert force A a B _b _ab xa _xb _b5 a7
  have d : Block X G R x S :=
    ⟨gc,cap,flat,low,g,fam,sep,priv,small,zs,lim,pair,total,per,used,xZ,cover,hr,
      two,full,uniq,others,cond,bound,cert,force⟩
  obtain ⟨V,P,Q,n⟩ := d.normal
  have ap : A = P := by
    have mem : A ∈ insert Q (insert P (insert V (S ∩ R))) := by
      rw [← n.eq]
      exact (mem_sdiff.mp a).1
    simp only [mem_insert] at mem
    rcases mem with aq | eq | av | ins
    · have e := n.b5
      rw [← aq,a7.1] at e
      contradiction
    · exact eq
    · exact (xa (av.symm ▸ n.xv)).elim
    · exact ((mem_sdiff.mp a).2 (mem_inter.mp ins).1).elim
  refine h (n.seven ?_)
  intro ad
  have sz := d.small_size a xa
  rw [← ap] at ad
  rw [sdiff_eq_self_of_disjoint ad,a7.1] at sz
  contradiction

end W25M
end

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 := W25M.fromSeven W25S.seven
