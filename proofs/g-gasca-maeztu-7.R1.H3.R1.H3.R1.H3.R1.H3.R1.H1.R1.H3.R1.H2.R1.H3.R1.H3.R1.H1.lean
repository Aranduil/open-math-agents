import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
import Mathlib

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

end
end W24KRows
end

open W24KRows Finset
open scoped Classical

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro X gc L cap flat low c M G g fam sep priv small Z zs lim pair total per used x xZ S cover R hr two full uniq others cond bound cert force
  have d : Block X G R x S :=
    ⟨gc,cap,flat,low,g,fam,sep,priv,small,zs,lim,pair,total,per,used,xZ,cover,hr,
      two,full,uniq,others,cond,bound,cert,force⟩
  obtain ⟨V,A,B,h⟩ := d.normal
  refine ⟨A,h.a,B,h.b,h.ab,h.xa,h.xb,h.b5,?_⟩
  by_cases e : Disjoint A (U (S∩R))
  · have m := d.small_size h.a h.xa
    rw [sdiff_eq_self_of_disjoint e] at m
    exact Or.inl m
  exact Or.inr ⟨(h.seven e).size,(h.seven e).users⟩
