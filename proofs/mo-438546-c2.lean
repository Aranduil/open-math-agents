import OMAStatements.S_mo_438546_c2
import Mathlib

namespace OMA.P_mo_438546_c2

open OMA.S_mo_438546_c2 LaurentPolynomial

lemma gen_one {α K : Type*} [Monoid K] {f : α → K} {F : Set (List α)}
    (hF : ∀ w ∈ F, (w.map f).prod = 1) {w : List α} (hw : Generated F w) : (w.map f).prod = 1 := by
  induction hw with
  | empty => rfl
  | base w hw => exact hF w hw
  | _ => simp_all

lemma to_generated {α : Type*} {F : Set (List α)} {w : List α} (h : InsertionGenerated F w) :
    Generated F w :=
  h.rec .empty .base (fun u v _ _ => .concat u v) fun x a y _ _ => .insert x a y

section general

variable {n d : ℕ} {M : Fin n → Matrix (Fin d) (Fin d) ℂ}

lemma gen_primes (w : List (Fin n)) (hid : IsIdentity M w) :
    InsertionGenerated {z | IsPrime M z} w := by
  by_cases h0 : w = []
  · exact h0 ▸ .empty
  by_cases hp : IsPrime M w
  · exact .base w hp
  obtain ⟨x, a, y, rfl, ha, ha0, hl⟩ : ∃ x a y, w = x ++ a ++ y ∧ IsIdentity M a ∧ a ≠ [] ∧
      a.length < w.length := by_contra fun hc => hp ⟨hid, h0, hc⟩
  have := List.length_pos_iff.2 ha0
  refine .insert x a y (gen_primes _ ?_) (gen_primes a ha)
  unfold IsIdentity at ha hid ⊢
  simpa [ha] using hid
termination_by w.length
decreasing_by all_goals (subst w; simp only [List.length_append] at *; omega)

lemma prime_mem {F : Set (List (Fin n))} (hF : ∀ w ∈ F, IsIdentity M w) {w : List (Fin n)}
    (h : InsertionGenerated F w) (hp : IsPrime M w) : w ∈ F := by
  have key : ∀ x a y : List (Fin n), InsertionGenerated F a → (IsPrime M (x ++ y) → x ++ y ∈ F) →
      (IsPrime M a → a ∈ F) → IsPrime M (x ++ a ++ y) → x ++ a ++ y ∈ F := by
    intro x a y ha h1 h2 hp
    by_cases ha0 : a = []
    · subst ha0; simp at hp ⊢; exact h1 hp
    by_cases h0 : x = [] ∧ y = []
    · obtain ⟨rfl, rfl⟩ := h0; simp at hp ⊢; exact h2 hp
    refine absurd ⟨x, a, y, rfl, gen_one hF (to_generated ha), ha0, ?_⟩ hp.2.2
    cases x <;> cases y <;> simp_all <;> omega
  induction h with
  | empty => exact absurd rfl hp.2.1
  | base w hw => exact hw
  | concat u v hu _ ihu ihv => exact key [] u v hu ihv ihu hp
  | insert x a y _ ha ih1 ih2 => exact key x a y ha ih1 ih2 hp

end general

def act {H : Type*} [Group H] (h : ℤ → H) (s : Fin 4) : Function.End (ℤ × H) := fun p =>
  ![(p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, h p.1 * p.2), (p.1, (h p.1)⁻¹ * p.2)] s

noncomputable def hT (q : ℤ) : Multiplicative ℤ[T;T⁻¹] := .ofAdd (T q)

noncomputable def st (w : List (Fin 4)) : ℤ × Multiplicative ℤ[T;T⁻¹] := (w.map (act hT)).prod • (0, 1)

noncomputable def A (p : ℤ × Multiplicative ℤ[T;T⁻¹]) : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹] :=
  !![T (-p.1), T (-p.1) * p.2.toAdd; 0, 1]

noncomputable def mat (x : ℂˣ) (s : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  (A (act hT s (0, 1))).map (eval₂ (Int.castRingHom ℂ) x)

lemma id_iff {x : ℂˣ} (hx : Transcendental ℤ (x : ℂ)) (w : List (Fin 4)) :
    IsIdentity (mat x) w ↔ st w = (0, 1) := by
  have inj : Function.Injective (eval₂ (Int.castRingHom ℂ) x) := by
    refine (injective_iff_map_eq_zero _).2 fun f h => ?_
    obtain ⟨m, p, hp⟩ := f.exists_T_pow
    have := congrArg (eval₂ (Int.castRingHom ℂ) x) hp
    rw [eval₂_toLaurent, map_mul, h, zero_mul] at this
    rw [transcendental_iff.1 hx p this, map_zero] at hp
    exact (isUnit_T _).mul_left_eq_zero.1 hp.symm
  have key : ∀ s p, A (act hT s (0, 1)) * A p = A (act hT s p) := by
    intro s p
    fin_cases s <;> simp [A, act, hT, -T_mul, mul_add, ← mul_assoc, ← T_add, sub_eq_add_neg,
      add_comm]
  have prod : (w.map fun s => A (act hT s (0, 1))).prod = A (st w) := by
    induction w with
    | nil => change 1 = A (0, 1); simp [A, Matrix.one_fin_two]
    | cons s w ih =>
      rw [List.map_cons, List.prod_cons, ih]
      exact key s _
  have e : w.map (mat x) = (w.map fun s => A (act hT s (0, 1))).map
      (eval₂ (Int.castRingHom ℂ) x).mapMatrix := by simp [mat]
  rw [IsIdentity, e, ← map_list_prod, prod, map_eq_one_iff _ (Matrix.map_injective inj)]
  have T1 : ∀ n, (T n : ℤ[T;T⁻¹]) = 1 ↔ n = 0 := fun n =>
    AddMonoidAlgebra.single_left_inj one_ne_zero
  simp [A, Matrix.one_fin_two, Prod.ext_iff, T1, (isUnit_T _).ne_zero]

lemma run_local (h : ℤ → Equiv.Perm (Fin 3)) (κ g : Equiv.Perm (Fin 3)) (q0 r : ℤ)
    (w : List (Fin 4)) (hh : ∀ q : ℤ, |q| ≤ w.length → h (r + q) = κ ^ (T q : ℤ[T;T⁻¹]).coeff q0) :
    (w.map (act h)).prod • (r, g) = (r + (st w).1, κ ^ (st w).2.toAdd.coeff q0 * g) ∧
      |(st w).1| ≤ w.length := by
  induction w with
  | nil => rw [show st [] = (0, 1) from rfl]; simp
  | cons s w ih =>
    obtain ⟨h1, h2⟩ := ih fun q hq => hh q (by simp; omega)
    have h3 := hh _ (h2.trans (by simp))
    rw [List.map_cons, List.prod_cons, mul_smul, h1, show st (s :: w) = act hT s (st w) from rfl]
    rw [abs_le] at h2 ⊢
    fin_cases s <;> simp [act, hT, h3, zpow_add, mul_assoc] <;> omega

def lamp (K q : ℤ) : Equiv.Perm (Fin 3) :=
  if q = 0 then Equiv.swap 0 1 else if q = K then Equiv.swap 1 2 else 1

lemma short_trivial (N : ℕ) (w : List (Fin 4)) (hw : w.length ≤ N) (h0 : st w = (0, 1)) :
    (w.map (act (lamp (2 * N + 1)))).prod = 1 := by
  funext ⟨r, g⟩
  obtain ⟨κ, q0, h⟩ : ∃ κ q0, ∀ q : ℤ, |q| ≤ N →
      lamp (2 * N + 1) (r + q) = κ ^ (T q : ℤ[T;T⁻¹]).coeff q0 := by
    by_cases hr : |r| ≤ N
    · refine ⟨Equiv.swap 0 1, -r, fun q hq => ?_⟩
      rw [abs_le] at hq hr
      simp only [lamp, T_apply]; split_ifs <;> first | omega | simp
    · refine ⟨Equiv.swap 1 2, 2 * N + 1 - r, fun q hq => ?_⟩
      rw [not_le, lt_abs] at hr
      rw [abs_le] at hq
      simp only [lamp, T_apply]; split_ifs <;> first | omega | simp
  have := (run_local _ κ g q0 r w fun q hq => h q (hq.trans (mod_cast hw))).1
  simp [h0] at this; exact this

lemma run_rep {H : Type*} [Group H] (h : ℤ → H) (k : ℕ) (p : ℤ × H) :
    ((List.replicate k 0).map (act h)).prod • p = (p.1 + k, p.2) ∧
    ((List.replicate k 1).map (act h)).prod • p = (p.1 - k, p.2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.map_cons, List.prod_cons, mul_smul, ih]
    simp [act, add_assoc, sub_sub]

def comm (k : ℕ) : List (Fin 4) :=
  2 :: (List.replicate k 0 ++ 2 :: (List.replicate k 1 ++ 3 :: (List.replicate k 0 ++
    3 :: List.replicate k 1)))

lemma comm_apply {H : Type*} [Group H] (h : ℤ → H) (k : ℕ) (r : ℤ) (g : H) :
    ((comm k).map (act h)).prod • (r, g) = (r, h r * h (r - k) * (h r)⁻¹ * (h (r - k))⁻¹ * g) := by
  simp only [comm, List.map_cons, List.map_append, List.prod_cons, List.prod_append, mul_smul,
    run_rep]
  simp [act, mul_assoc]

theorem not_generated {x : ℂˣ} (hx : Transcendental ℤ (x : ℂ)) (F : Set (List (Fin 4)))
    (hf : F.Finite) (hF : ∀ w ∈ F, IsIdentity (mat x) w) :
    ∃ w, IsIdentity (mat x) w ∧ ¬ Generated F w := by
  obtain ⟨N, hN⟩ := (hf.image List.length).bddAbove
  refine ⟨comm (2 * N + 1), (id_iff hx _).2 ((comm_apply ..).trans (by simp [mul_inv_cancel_comm])),
    fun hg => ?_⟩
  have h := comm_apply (lamp (2 * N + 1)) (2 * N + 1) (2 * N + 1) 1
  rw [gen_one (f := act (lamp (2 * N + 1))) (fun w hw =>
    short_trivial N w (hN ⟨w, hw, rfl⟩) ((id_iff hx _).1 (hF w hw))) hg, one_smul] at h
  simp [lamp, show (2 * N + 1 : ℤ) ≠ 0 by omega, Prod.ext_iff] at h
  revert h
  decide

theorem not_regular {x : ℂˣ} (hx : Transcendental ℤ (x : ℂ)) :
    ¬ Language.IsRegular ({w | IsIdentity (mat x) w} : Language (Fin 4)) := by
  intro h
  have key : ∀ j k : ℕ, IsIdentity (mat x) (List.replicate j 0 ++ List.replicate k 1) ↔ j = k := by
    intro j k
    rw [id_iff hx, st, List.map_append, List.prod_append, mul_smul, (run_rep ..).2, (run_rep ..).1]
    simp [Prod.ext_iff]; omega
  obtain ⟨j, k, hjk, he⟩ := h.finite_range_leftQuotient.exists_lt_map_eq_of_forall_mem
    (f := fun j : ℕ => Language.leftQuotient
      ({w | IsIdentity (mat x) w} : Language (Fin 4)) (List.replicate j 0))
    fun _ => Set.mem_range_self _
  exact hjk.ne ((key j k).1 ((congrArg (List.replicate k 1 ∈ ·) he).mpr ((key k k).2 rfl)))

lemma exists_transcendental : ∃ x : ℂˣ, Transcendental ℤ (x : ℂ) := by
  have h := (transcendental_algebraMap_iff (S := ℝ) (A := ℂ) (algebraMap ℝ ℂ).injective).2
    (transcendental_liouvilleNumber (le_refl 2))
  refine ⟨Units.mk0 _ ?_, h⟩
  exact fun h0 => h (h0 ▸ isAlgebraic_zero)

end OMA.P_mo_438546_c2

open OMA.P_mo_438546_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_438546_c2.main := by
  refine ⟨fun n d M => ⟨fun w => ⟨gen_primes w, fun h => gen_one (fun w hw => hw.1) (to_generated h)⟩,
    fun F hF h z hz => prime_mem hF (h z hz.1) hz⟩, ?_⟩
  obtain ⟨x, hx⟩ := exists_transcendental
  refine ⟨mat x, fun hfin => ?_, not_generated hx, not_regular hx⟩
  obtain ⟨w, hw, hn⟩ := not_generated hx _ hfin fun w hw => hw.1
  exact hn (to_generated (gen_primes w hw))
