import OMAStatements.S_mo_283624
import Mathlib

section
open OMA.S_mo_283624 Matrix
namespace Prism
variable {G k M : Type*} [Group G] [Field k] [AddCommGroup M] [Module k M]
variable {n : ℕ}

def P (z : G) (x : Fin n → G) (i : Fin n) (j : Fin (n+1)) : G :=
  if h : j.val ≤ i.val then x ⟨j.val, by omega⟩
  else z * x ⟨j.val - 1, by omega⟩

def cut (z : G) (x : Fin n → G) (r : ℕ) (j : Fin n) :=
  if j.val < r then x j else z * x j

lemma faces (z : G) (x : Fin n → G) (i : Fin n) :
    P z x i ∘ i.castSucc.succAbove = cut z x i.val ∧
    P z x i ∘ i.succ.succAbove = cut z x (i.val+1) := by
  constructor <;> funext j <;>
    simp [Fin.succAbove, cut, P, Fin.lt_def, apply_ite Fin.val, -Fin.val_fin_lt] <;>
    split_ifs <;> first | rfl | omega

lemma face (z : G) (x : Fin (n+1) → G) (f : (Fin (n+1) → G) → M) (s a : Fin (n+1))
    (b : Fin (n+2)) (t : Fin n)
    (h : s.val = t.val+1 ∧ a.val = b.val ∧ a.val ≤ t.val ∨
      s.val = t.val ∧ a.val+1 = b.val ∧ t.val < a.val) :
    (-1 : k)^s.val • (-1 : k)^b.val • f (P z x s ∘ b.succAbove) =
      -((-1 : k)^a.val • (-1 : k)^t.val • f (P z (x ∘ a.succAbove) t)) := by
  have e : P z x s ∘ b.succAbove = P z (x ∘ a.succAbove) t := by
    funext r
    simp only [Function.comp_apply, P, Fin.succAbove]
    (simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, apply_ite Fin.val]; repeat' split)
    all_goals
      first | rfl | omega | (congr 1; first | omega | (congr 1; apply Fin.ext; simp; omega))
  rw [e, smul_smul, smul_smul, ← neg_smul, ← pow_add, ← pow_add,
    show s.val + b.val = a.val + t.val + 1 by omega, pow_succ, mul_neg_one]

lemma prism (ρ : G →* (M →ₗ[k] M)) (z : G) (l : k) (hl : ∀ m, ρ z m = l • m)
    (f : (Fin (n+1) → G) → M) (he : IsEquivariantCochain ρ f) (hf : barDiff (k := k) f = 0)
    (x : Fin (n+1) → G) :
    (l-1) • f x =
    ∑ a : Fin (n+1), ∑ b : Fin n, (-1 : k)^a.val •
      ((-1 : k)^b.val • f (P z (x ∘ a.succAbove) b)) := by
  rw [sub_smul, one_smul, ← hl, ← he]
  have tel := Finset.sum_range_sub' (fun r => f (cut z x r)) (n+1)
  rw [← Fin.sum_univ_eq_sum_range fun r => f (cut z x r) - f (cut z x (r+1)),
    show cut z x 0 = fun i => z * x i from rfl,
    show cut z x (n+1) = x by funext i; simp [cut, i.isLt]] at tel
  rw [← tel, ← Fintype.sum_prod_type', ← Equiv.sum_comp (Function.Involutive.toPerm
    (fun p : Fin (n+1) × Fin n => (p.1.succAbove p.2, p.2.predAbove p.1)) fun p => by
      simp [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := congrArg ((-1 : k)^i.val • ·) (congrFun hf (P z x i))
  simp only [barDiff, Pi.zero_apply, smul_zero] at e
  rw [Fin.sum_univ_succAbove _ i.castSucc, Fin.sum_univ_succAbove _ i,
    show i.castSucc.succAbove i = i.succ by simp [Fin.succAbove], (faces z x i).1,
    (faces z x i).2] at e
  have t (j : Fin n) := face (k := k) z x f i (i.succAbove j)
    (i.castSucc.succAbove (i.succAbove j)) (j.predAbove i) (by
      simp [Fin.succAbove, Fin.predAbove, Fin.lt_def, apply_ite Fin.val, apply_dite Fin.val,
        -Fin.val_fin_lt]
      split_ifs <;> omega)
  simp only [smul_add, Finset.smul_sum, t] at e
  simp [smul_smul, pow_succ, ← mul_pow] at e
  rw [← sub_eq_zero]
  simp [sub_eq_add_neg, add_assoc, smul_smul]
  exact e

lemma vanish (ρ : G →* (M →ₗ[k] M)) (z : G) (l : k)
    (hz : ∀ g, z * g = g * z) (hl : ∀ m, ρ z m = l • m) (hne : l ≠ 1)
    (q : ℕ) : VanishingCohomology ρ q := by
  have hn := sub_ne_zero.mpr hne
  cases q with
  | zero =>
    intro f he hf
    funext x
    have h := prism ρ z l hl f he hf x
    simpa [hn] using h
  | succ q =>
    intro f he hf
    refine ⟨fun x => (l-1)⁻¹ • ∑ i, (-1 : k)^i.val • f (P z x i), fun g x => ?_, ?_⟩
    · have e i : P z (fun j => g * x j) i = fun j => g * P z x i j := by
        funext j
        unfold P
        split <;> simp [← mul_assoc, hz g]
      simp [e, he g]
    · funext x
      rw [← inv_smul_smul₀ hn (f x), prism ρ z l hl f he hf x]
      simp [barDiff, Finset.smul_sum, smul_comm (_ : k) (l-1)⁻¹]

open MvPolynomial

lemma scalePoly (n m d : ℕ) (t : kˣ) (p : homogeneousSubmodule (Fin m × Fin n) k d) :
    tautHomRep n m d (scalarGL n t) p = (t : k)^d • p := by
  apply Subtype.ext
  change tautPolyAction (scalarGL n t) p.val = (t : k)^d • p.val
  rw [p.val.as_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hx (a : Fin m × Fin n) :
      tautPolyAction (scalarGL n t) (X a) = (t : k) • X a := by
    simp [tautPolyAction, scalarGL, Matrix.one_apply]
  rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
  simp only [map_pow, hx, Algebra.smul_def, algebraMap_eq, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← p.property.degree_eq_sum_deg_support hs]
  simp [tautPolyAction, mul_left_comm]

variable [CharP k 2]
open Matrix.GeneralLinearGroup

def coc (g : GL (Fin 2) k) : k × k :=
  let A := g.val
  let r : k := ↑((GeneralLinearGroup.det g)⁻¹)
  (r * (A 0 0 * A 0 1), r * (A 1 0 * A 1 1))

lemma coc_mul (g h : GL (Fin 2) k) :
    coc (g*h) = coc g + frobTwistRep k g (coc h) := by
  have hs := h.det_ne_zero
  rw [det_fin_two] at hs
  apply Prod.ext <;> simp [coc, frobTwistRep, Matrix.mul_apply, det_fin_two] <;> grind

lemma nonvanish (t : k) (ht : t ≠ 0) (ht' : t ≠ 1) :
    ¬ VanishingCohomology (frobTwistRep k) 1 := by
  intro h
  let f := fun x : Fin 2 → GL (Fin 2) k => coc (x 1) - coc (x 0)
  obtain ⟨b, hb, e⟩ := h f (fun g x => by simp [f, coc_mul, map_sub]) (by
    funext x
    simp [barDiff, Fin.sum_univ_three, f, Fin.succAbove])
  have key (g : GL (Fin 2) k) : coc g = frobTwistRep k g (b fun _ => 1) - b fun _ => 1 := by
    have a : ![1, g] ∘ Fin.succ = fun _ => g * 1 := by
      funext i; fin_cases i; simp
    have c : ![1, g] ∘ (1 : Fin 2).succAbove = fun _ => 1 := by
      funext i; fin_cases i; rfl
    have this := congrFun e ![1, g]
    simp [barDiff, Fin.sum_univ_two] at this
    rw [a, c, hb g fun _ => 1] at this
    simpa [f, coc, sub_eq_add_neg] using this.symm
  let D := GeneralLinearGroup.mkOfDetNeZero !![t, 0; 0, (1 : k)] (by simp [det_fin_two, ht])
  let U := GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, (1 : k)] (by simp [det_fin_two])
  have hd := congrArg Prod.snd (key D)
  have hu := congrArg Prod.fst (key U)
  have d : D.val = !![t, 0; 0, 1] := rfl
  have u : U.val = !![1, 1; 0, 1] := rfl
  simp [coc, frobTwistRep, GeneralLinearGroup.val_det_apply, d, u, det_fin_two,
    eq_comm (a := (0:k)), sub_eq_zero, mul_left_eq_self₀, ht'] at hd hu
  simp [hd] at hu

end Prism

open Prism

theorem OMA.solution : type_of% @OMA.S_mo_283624.main := by
  refine ⟨vanish, ?_, fun ⟨t, ht, ht'⟩ => ⟨fun s => LinearMap.ext fun v => by
    apply Prod.ext <;>
      simp [frobTwistRep, scalarGL, GeneralLinearGroup.val_det_apply, det_fin_two,
        sq, ← mul_assoc], nonvanish t ht ht'⟩⟩
  intro k _ _ n m
  refine ⟨fun g c => by simp [tautPolyAction], fun d hd q => ?_⟩
  classical
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (insert 0 (Polynomial.nthRootsFinset d (1 : k)))
  simp [Polynomial.mem_nthRootsFinset hd] at ht
  exact vanish _ (scalarGL n (Units.mk0 t ht.1)) (t^d)
    (fun g => Units.ext (by simp [scalarGL])) (scalePoly n m d _) ht.2 q

end
