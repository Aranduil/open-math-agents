import OMAStatements.S_mo_445347_c2
import Mathlib

/-!
Proof for mo-445347-c2: when is the dual of an embedded Eulerian graph bipartite.

Credit: @pankajarm. Part 5 is a published result (Dunshee and Ellingham, arXiv 2501.00596,
Lemma 4.4 and Corollary 4.5, after Bonnington, Conder, Morton and McKenna 2002); parts 2 to 4 are
the ZMod 2 cellular homology of the surface. The proof here is written from scratch for the
dart form of the statement.

Plan.
1. Orbit quotients: two darts give the same vertex, edge or face iff they lie in one cycle of the
   permutation (`quot_eq_iff`, `edge_eq_iff`); an orbit has `minimalPeriod` elements
   (`card_class`).
2. Part 1: colour each dart by the colour of its face; the face of `next d` is the face of
   `rev d`.
3. Part 2: the dual is bipartite iff the chain of all edges is a sum of face boundaries
   (`bip_iff`); by the Fredholm alternative over ZMod 2 (double annihilator in the space of
   functions on edges) that holds iff the chain pairs to zero with every cycle of the dual map
   (`one_mem_iff`). The vertex stars pair to the degrees modulo 2 (`stars_iff`), and a symmetric
   chain pairs to its number of edges modulo 2 (`count_iff`).
4. Part 3: for any connected map, dim Z + V + F = dim B + E + 2 (`dim_formula`): the incidence map
   from edges to vertices has image the vectors of sum zero (connectivity), the face boundary map
   has kernel the constants; applied to the dual map this gives dim Z* = dim B* + 2g, and a basis
   of a complement of B* in Z* is the family. Part 4 is the case g = 0.
5. Part 5: pair the darts at each vertex by a fixed-point-free involution `τ`; the darts carry a
   colouring `out` reversed by `rev` and by `τ`, chosen by comparing the least elements of the
   cycles of `τ * rev` through `d` and `rev d`, which are different cycles (`not_sameCycle_rev`);
   at each vertex the rotation sends each out-dart to its partner and each in-dart to the next
   out-dart (`st`), so `out` alternates around every vertex and part 1 applies. The converse uses
   part 2's inclusion of face boundaries in the cycle space.
-/

open Finset

namespace OMA.P445
open OMA.S_mo_445347_c2

section basics
variable {D : Type*}

theorem quot_eq_iff [Finite D] (σ : Equiv.Perm D) (x y : D) :
    (Quot.mk (fun a b : D => b = σ a) x = Quot.mk _ y) ↔ σ.SameCycle x y := by
  constructor
  · intro h
    have := Quot.eqvGen_exact h
    clear h
    induction this with
    | rel a b hab => subst hab; exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
    | refl a => exact Equiv.Perm.SameCycle.refl _ _
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih ((Equiv.Perm.SameCycle.refl _ _).trans ⟨n, by simp⟩)]
      apply Quot.sound
      rw [pow_succ', Equiv.Perm.mul_apply]

theorem edge_eq_iff (rev : Equiv.Perm D) (hrev : ∀ d, rev (rev d) = d) (x y : D) :
    (Quot.mk (fun a b : D => b = rev a) x = Quot.mk _ y) ↔ (y = x ∨ y = rev x) := by
  constructor
  · intro h
    have := Quot.eqvGen_exact h
    clear h
    induction this with
    | rel a b hab => exact Or.inr hab
    | refl a => exact Or.inl rfl
    | symm a b _ ih =>
      rcases ih with h | h
      · exact Or.inl h.symm
      · right; rw [h, hrev]
    | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with h1 | h1 <;> rcases ih2 with h2 | h2 <;> subst h1 <;> subst h2
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · left; rw [hrev]
  · rintro (h | h)
    · rw [h]
    · exact Quot.sound h

theorem sameCycle_pow (σ : Equiv.Perm D) (x : D) (n : ℕ) : σ.SameCycle x ((σ ^ n) x) :=
  ⟨n, by simp⟩

theorem minimalPeriod_pos' [Finite D] (σ : Equiv.Perm D) (x : D) :
    0 < Function.minimalPeriod σ x := by
  apply Function.minimalPeriod_pos_of_mem_periodicPts
  refine ⟨orderOf σ, orderOf_pos σ, ?_⟩
  show (σ^[orderOf σ]) x = x
  rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl

theorem card_class [Fintype D] [DecidableEq D] (σ : Equiv.Perm D) (a : D) :
    (univ.filter (fun d => σ.SameCycle a d)).card = Function.minimalPeriod σ a := by
  have hp := minimalPeriod_pos' σ a
  have himg : univ.filter (fun d => σ.SameCycle a d) =
      (range (Function.minimalPeriod σ a)).image (fun n => (σ ^ n) a) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_range]
    constructor
    · intro h
      obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
      refine ⟨n % Function.minimalPeriod σ a, Nat.mod_lt _ hp, ?_⟩
      rw [Equiv.Perm.coe_pow, Equiv.Perm.coe_pow, Function.iterate_mod_minimalPeriod_eq]
    · rintro ⟨n, -, rfl⟩
      exact sameCycle_pow σ a n
  rw [himg, card_image_of_injOn, card_range]
  intro i hi j hj hij
  have := Function.iterate_injOn_Iio_minimalPeriod (f := σ) (x := a)
  apply this
  · simpa using hi
  · simpa using hj
  · simpa [Equiv.Perm.coe_pow] using hij

theorem sum_class_apply [Fintype D] [DecidableEq D] {M : Type*} [AddCommMonoid M]
    (σ : Equiv.Perm D) (a : D) (f : D → M) :
    ∑ d ∈ univ.filter (fun d => σ.SameCycle a d), f (σ d) =
      ∑ d ∈ univ.filter (fun d => σ.SameCycle a d), f d := by
  apply Finset.sum_nbij' σ σ.symm
  · intro d hd; simpa [Equiv.Perm.sameCycle_apply_right] using hd
  · intro d hd; simpa [Equiv.Perm.sameCycle_symm_apply_right] using hd
  · intro d _; simp
  · intro d _; simp
  · intro d _; rfl

end basics

/-! Part 1, the parent criterion. -/

theorem part1 {D : Type*} (rev next : Equiv.Perm D) (hrev : ∀ d, rev (rev d) = d) :
    BipartiteDual rev next ↔
      ∃ outgoing : D → Bool, (∀ d, outgoing (rev d) = !(outgoing d)) ∧
        (∀ d, outgoing (next d) = !(outgoing d)) := by
  constructor
  · rintro ⟨color, hc⟩
    refine ⟨fun d => color (Quot.mk _ d), hc, fun d => ?_⟩
    have : (Quot.mk (fun a b : D => b = next (rev a)) (next d)) = Quot.mk _ (rev d) :=
      (Quot.sound (by rw [hrev])).symm
    simp only
    rw [this, hc]
  · rintro ⟨o, h1, h2⟩
    refine ⟨Quot.lift o (fun a b hab => ?_), fun d => h1 d⟩
    subst hab
    rw [h2, h1, Bool.not_not]

end OMA.P445

namespace OMA.P445
open OMA.S_mo_445347_c2

noncomputable local instance instFQ {D : Type*} [Finite D] (r : D → D → Prop) :
    Fintype (Quot r) := Fintype.ofFinite _

section pairing
variable {D : Type} [Fintype D] [DecidableEq D]

theorem mem_Z (rev σ : Equiv.Perm D) (x : D → ZMod 2) :
    x ∈ cycleSpace rev σ ↔ (∀ d, x (rev d) = x d) ∧
      ∀ d0, ∑ d ∈ univ.filter (fun d => σ.SameCycle d0 d), x d = 0 := by
  simp [cycleSpace, Submodule.mem_inf, LinearMap.mem_ker, funext_iff, sub_eq_zero]

omit [Fintype D] [DecidableEq D] in
theorem sym_out (rev : Equiv.Perm D) (hrev : ∀ d, rev (rev d) = d) (x : D → ZMod 2)
    (hx : ∀ d, x (rev d) = x d) (d : D) :
    x (Quot.out (Quot.mk (fun a b : D => b = rev a) d)) = x d := by
  have h := (edge_eq_iff rev hrev _ _).1 (Quot.out_eq (Quot.mk (fun a b : D => b = rev a) d))
  generalize Quot.out (Quot.mk (fun a b : D => b = rev a) d) = o at h ⊢
  rcases h with h | h
  · rw [h]
  · rw [h, hx]

theorem fiber_sum (rev : Equiv.Perm D) (hrev : ∀ d, rev (rev d) = d) (hfp : ∀ d, rev d ≠ d)
    {M : Type*} [AddCommMonoid M] (g : D → M) :
    ∑ e : Edge rev, (g (Quot.out e) + g (rev (Quot.out e))) = ∑ d, g d := by
  classical
  rw [← Finset.sum_fiberwise univ (fun d => (Quot.mk _ d : Edge rev)) g]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  have hf : univ.filter (fun d => (Quot.mk _ d : Edge rev) = e) =
      {Quot.out e, rev (Quot.out e)} := by
    ext d
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    conv_lhs => rw [← Quot.out_eq e]
    rw [eq_comm, edge_eq_iff rev hrev]
  rw [hf, sum_pair (hfp _).symm]

/-- The pairing of a symmetric chain with a face boundary is its sum over the face. -/
theorem pair_fb (rev σ : Equiv.Perm D) (hrev : ∀ d, rev (rev d) = d) (hfp : ∀ d, rev d ≠ d)
    (y : D → ZMod 2) (hy : ∀ d, y (rev d) = y d) (d0 : D) :
    ∑ e : Edge rev, faceBoundary rev σ d0 (Quot.out e) * y (Quot.out e) =
      ∑ d ∈ univ.filter (fun d => (σ * rev).SameCycle d0 d), y d := by
  rw [sum_filter, ← fiber_sum rev hrev hfp]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  simp only [faceBoundary, add_mul, ite_mul, one_mul, zero_mul, hy]

omit [DecidableEq D] in
theorem lin_sum (rev : Equiv.Perm D) (x : D → ZMod 2) :
    (∑ e : Edge rev, LinearMap.proj (R := ZMod 2) (φ := fun _ : D => ZMod 2) (Quot.out e)) x =
      ∑ e : Edge rev, x (Quot.out e) := by
  simp [LinearMap.sum_apply]

/-- The dual is bipartite iff the chain of all edges is a sum of face boundaries. -/
theorem bip_iff (rev next : Equiv.Perm D) :
    BipartiteDual rev next ↔ (fun _ => (1 : ZMod 2)) ∈ boundarySpace rev next := by
  classical
  rw [boundarySpace, Submodule.mem_span_range_iff_exists_fun]
  set φ := next * rev with hφ
  have hface : ∀ x y : D, (Quot.mk (fun a b : D => b = next (rev a)) x = Quot.mk _ y) ↔
      φ.SameCycle x y := fun x y => quot_eq_iff φ x y
  constructor
  · rintro ⟨color, hc⟩
    let rep : Face rev next → D := Quot.out
    let c : D → ZMod 2 := fun i =>
      if i = rep (Quot.mk _ i) ∧ color (Quot.mk _ i) = true then 1 else 0
    have hg : ∀ d, ∑ i, c i * (if φ.SameCycle i d then 1 else 0) =
        if color (Quot.mk _ d) = true then 1 else 0 := by
      intro d
      have hr : (Quot.mk _ (rep (Quot.mk _ d)) : Face rev next) = Quot.mk _ d := Quot.out_eq _
      rw [Finset.sum_eq_single (rep (Quot.mk _ d))]
      · have h1 : φ.SameCycle (rep (Quot.mk _ d)) d := (hface _ _).1 hr
        simp only [c, h1, if_true, mul_one, hr]
        by_cases hcd : color (Quot.mk _ d) = true <;> simp [hcd]
      · intro i _ hi
        by_cases hs : φ.SameCycle i d
        · have hm : (Quot.mk _ i : Face rev next) = Quot.mk _ d := (hface _ _).2 hs
          have : ¬ (i = rep (Quot.mk _ i) ∧ color (Quot.mk _ i) = true) := by
            rintro ⟨h, -⟩; exact hi (h.trans (by rw [hm]))
          simp [c, this]
        · simp [hs]
      · intro h; exact absurd (mem_univ _) h
    refine ⟨c, funext fun d => ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, faceBoundary, mul_add,
      sum_add_distrib]
    rw [hg, hg, hc]
    cases color (Quot.mk _ d) <;> decide
  · rintro ⟨c, hc⟩
    let g : D → ZMod 2 := fun d => ∑ i, c i * (if φ.SameCycle i d then 1 else 0)
    have hgi : ∀ a b, φ.SameCycle a b → g a = g b := by
      intro a b hab
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have : φ.SameCycle i a ↔ φ.SameCycle i b := ⟨fun h => h.trans hab, fun h => h.trans hab.symm⟩
      simp only [this]
    have hsum : ∀ d, g d + g (rev d) = 1 := by
      intro d
      have := congrFun hc d
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, faceBoundary, mul_add,
        sum_add_distrib] at this
      exact this
    refine ⟨Quot.lift (fun d => decide (g d = 1)) (fun a b hab => ?_), fun d => ?_⟩
    · subst hab
      rw [hgi a (next (rev a)) (Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _))]
    · show decide (g (rev d) = 1) = !decide (g d = 1)
      have := hsum d
      generalize g d = a at this ⊢
      generalize g (rev d) = b at this ⊢
      revert a b; decide


/-- The all-edges chain is a sum of face boundaries iff it pairs to zero with every
cycle of the dual (Fredholm alternative over `ZMod 2`). -/
theorem one_mem_iff (rev next : Equiv.Perm D) (hrev : ∀ d, rev (rev d) = d)
    (hfp : ∀ d, rev d ≠ d) :
    (fun _ => (1 : ZMod 2)) ∈ boundarySpace rev next ↔
      ∀ y ∈ cycleSpace rev (next * rev), ∑ e : Edge rev, y (Quot.out e) = 0 := by
  classical
  constructor
  · intro h1 y hy
    have hys := ((mem_Z rev _ y).1 hy)
    let Lp : (D → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      ∑ e : Edge rev, y (Quot.out e) • LinearMap.proj (R := ZMod 2) (φ := fun _ : D => ZMod 2)
        (Quot.out e)
    have hLp : ∀ x, Lp x = ∑ e : Edge rev, y (Quot.out e) * x (Quot.out e) := by
      intro x; simp [Lp, LinearMap.sum_apply]
    have hle : boundarySpace rev next ≤ LinearMap.ker Lp := by
      rw [boundarySpace, Submodule.span_le]
      rintro _ ⟨d0, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, hLp]
      simp_rw [mul_comm (y _)]
      rw [pair_fb rev next hrev hfp y hys.1 d0]
      exact hys.2 d0
    have := hle h1
    simpa [LinearMap.mem_ker, hLp] using this
  · intro H
    let ι : (Edge rev → ZMod 2) →ₗ[ZMod 2] (D → ZMod 2) :=
      LinearMap.funLeft (ZMod 2) (ZMod 2) (fun d : D => (Quot.mk _ d : Edge rev))
    let fbh : D → Edge rev → ZMod 2 := fun d0 e => faceBoundary rev next d0 (Quot.out e)
    have hfbsym : ∀ d0 d, faceBoundary rev next d0 (rev d) = faceBoundary rev next d0 d := by
      intro d0 d; simp only [faceBoundary, hrev]; rw [add_comm]
    have hι : ∀ d0, ι (fbh d0) = faceBoundary rev next d0 := by
      intro d0; funext d
      simp only [ι, fbh, LinearMap.funLeft_apply]
      exact sym_out rev hrev _ (hfbsym d0) d
    have h1 : (fun _ : Edge rev => (1 : ZMod 2)) ∈ Submodule.span (ZMod 2) (Set.range fbh) := by
      rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
      intro φ hφ
      rw [Submodule.mem_dualAnnihilator] at hφ
      let y : D → ZMod 2 := fun d => φ (fun j => if (Quot.mk _ d : Edge rev) = j then 1 else 0)
      have hφx : ∀ z : Edge rev → ZMod 2, φ z = ∑ e : Edge rev, z e * y (Quot.out e) := by
        intro z
        rw [LinearMap.pi_apply_eq_sum_univ φ z]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        simp only [y, Quot.out_eq, smul_eq_mul]
      have hysym : ∀ d, y (rev d) = y d := by
        intro d
        have : (Quot.mk (fun a b : D => b = rev a) (rev d)) = Quot.mk _ d :=
          ((edge_eq_iff rev hrev d (rev d)).2 (Or.inr rfl)).symm
        simp only [y, this]
      have hy : y ∈ cycleSpace rev (next * rev) := by
        rw [mem_Z]
        refine ⟨hysym, fun d0 => ?_⟩
        rw [← pair_fb rev next hrev hfp y hysym d0, ← hφx (fbh d0)]
        exact hφ _ (Submodule.subset_span ⟨d0, rfl⟩)
      have := H y hy
      rw [hφx]
      simpa using this
    have h2 := Submodule.mem_map_of_mem (f := ι) h1
    rw [Submodule.map_span] at h2
    have h3 : ι '' Set.range fbh = Set.range (faceBoundary rev next) := by
      ext x; simp [hι]
    rw [h3] at h2
    rw [boundarySpace]; exact h2

theorem count_iff (rev : Equiv.Perm D) (hrev : ∀ d, rev (rev d) = d) (hfp : ∀ d, rev d ≠ d)
    (y : D → ZMod 2) (hy : ∀ d, y (rev d) = y d) :
    (∑ e : Edge rev, y (Quot.out e) = 0) ↔ 4 ∣ (univ.filter (fun d => y d = 1)).card := by
  classical
  have h01 : ∀ a : ZMod 2, a = if a = 1 then 1 else 0 := by decide
  have hc : (univ.filter (fun d => y d = 1)).card =
      2 * (univ.filter (fun e : Edge rev => y (Quot.out e) = 1)).card := by
    rw [card_eq_sum_ones, sum_filter, ← fiber_sum rev hrev hfp, card_eq_sum_ones, sum_filter,
      mul_sum]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [hy]; split_ifs <;> rfl
  have hs : ∑ e : Edge rev, y (Quot.out e) =
      ((univ.filter (fun e : Edge rev => y (Quot.out e) = 1)).card : ZMod 2) := by
    rw [card_eq_sum_ones, sum_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    generalize y (Quot.out e) = a; revert a; decide
  rw [hs, hc, ZMod.natCast_eq_zero_iff]
  omega

theorem stars_iff (rev next : Equiv.Perm D) (hrev : ∀ d, rev (rev d) = d)
    (hfp : ∀ d, rev d ≠ d) :
    boundarySpace rev (next * rev) ≤
        LinearMap.ker (∑ e : Edge rev,
          LinearMap.proj (R := ZMod 2) (φ := fun _ : D => ZMod 2) (Quot.out e)) ↔
      Eulerian next := by
  classical
  have hperm : next * rev * rev = next := by
    ext d; simp [Equiv.Perm.mul_apply, hrev]
  have key : ∀ d0, (∑ e : Edge rev,
      LinearMap.proj (R := ZMod 2) (φ := fun _ : D => ZMod 2) (Quot.out e))
        (faceBoundary rev (next * rev) d0) =
      ((Function.minimalPeriod next d0 : ℕ) : ZMod 2) := by
    intro d0
    rw [lin_sum]
    have := pair_fb rev (next * rev) hrev hfp (fun _ => 1) (fun _ => rfl) d0
    simp only [mul_one] at this
    rw [this, hperm, sum_const, nsmul_eq_mul, mul_one, card_class]
  rw [boundarySpace, Submodule.span_le]
  constructor
  · intro h d0
    have := h ⟨d0, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, key] at this
    exact ZMod.natCast_eq_zero_iff_even.1 this
  · rintro h _ ⟨d0, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, key]
    exact ZMod.natCast_eq_zero_iff_even.2 (h d0)

theorem part2 (rev next : Equiv.Perm D) (hrev : ∀ d, rev (rev d) = d) (hfp : ∀ d, rev d ≠ d)
    {I : Type} (c : I → D → ZMod 2)
    (hc : Submodule.span (ZMod 2) (Set.range c) ⊔ boundarySpace rev (next * rev) =
      cycleSpace rev (next * rev)) :
    BipartiteDual rev next ↔
      Eulerian next ∧ ∀ i, 4 ∣ (univ.filter (fun d => c i d = 1)).card := by
  classical
  set L := ∑ e : Edge rev, LinearMap.proj (R := ZMod 2) (φ := fun _ : D => ZMod 2) (Quot.out e)
  have hZ : (∀ y ∈ cycleSpace rev (next * rev), ∑ e : Edge rev, y (Quot.out e) = 0) ↔
      cycleSpace rev (next * rev) ≤ LinearMap.ker L := by
    constructor
    · intro h y hy; rw [LinearMap.mem_ker, lin_sum]; exact h y hy
    · intro h y hy; have := h hy; rwa [LinearMap.mem_ker, lin_sum] at this
  have hci : ∀ i, c i ∈ cycleSpace rev (next * rev) := fun i =>
    hc ▸ Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)
  rw [bip_iff, one_mem_iff rev next hrev hfp, hZ, ← hc, sup_le_iff, stars_iff rev next hrev hfp,
    Submodule.span_le, and_comm]
  refine and_congr Iff.rfl ?_
  constructor
  · intro h i
    have := h ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, lin_sum] at this
    exact (count_iff rev hrev hfp _ ((mem_Z rev _ _).1 (hci i)).1).1 this
  · rintro h _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, lin_sum]
    exact (count_iff rev hrev hfp _ ((mem_Z rev _ _).1 (hci i)).1).2 (h i)

end pairing
end OMA.P445

namespace OMA.P445
open OMA.S_mo_445347_c2

noncomputable local instance instFQ2 {D : Type*} [Finite D] (r : D → D → Prop) :
    Fintype (Quot r) := Fintype.ofFinite _

section dims
open Classical
variable {D : Type} [Fintype D] [DecidableEq D]

theorem sum_edge_class (rev : Equiv.Perm D) (hrev : ∀ d, rev (rev d) = d)
    (hfp : ∀ d, rev d ≠ d) {M : Type*} [AddCommMonoid M] (g : D → M) (d0 : D) :
    ∑ d, (if (Quot.mk (fun a b : D => b = rev a) d : Edge rev) = Quot.mk _ d0 then g d else 0) =
      g d0 + g (rev d0) := by
  rw [← sum_filter]
  have : univ.filter (fun d => (Quot.mk (fun a b : D => b = rev a) d : Edge rev) =
      Quot.mk _ d0) = {d0, rev d0} := by
    ext d; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    rw [edge_eq_iff rev hrev]
    constructor <;> rintro (h | h) <;> subst h <;> simp [hrev]
  rw [this, sum_pair (hfp d0).symm]

/-- The vertex-edge incidence map. -/
noncomputable def incA (rev σ : Equiv.Perm D) :
    (Edge rev → ZMod 2) →ₗ[ZMod 2] (Vert σ → ZMod 2) :=
  LinearMap.pi fun v => ∑ d, (if (Quot.mk _ d : Vert σ) = v then (1 : ZMod 2) else 0) •
    LinearMap.proj (R := ZMod 2) (φ := fun _ : Edge rev => ZMod 2) (Quot.mk _ d)

omit [DecidableEq D] in
theorem incA_apply (rev σ : Equiv.Perm D) (z : Edge rev → ZMod 2) (v : Vert σ) :
    incA rev σ z v = ∑ d, if (Quot.mk _ d : Vert σ) = v then z (Quot.mk _ d) else 0 := by
  simp only [incA, LinearMap.pi_apply, LinearMap.sum_apply, ite_smul, one_smul, zero_smul]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  split_ifs <;> rfl

/-- The edge-face incidence map. -/
noncomputable def incN (rev σ : Equiv.Perm D) :
    (Face rev σ → ZMod 2) →ₗ[ZMod 2] (Edge rev → ZMod 2) :=
  LinearMap.pi fun e => ∑ d, (if (Quot.mk _ d : Edge rev) = e then (1 : ZMod 2) else 0) •
    LinearMap.proj (R := ZMod 2) (φ := fun _ : Face rev σ => ZMod 2) (Quot.mk _ d)

omit [DecidableEq D] in
theorem incN_apply (rev σ : Equiv.Perm D) (c : Face rev σ → ZMod 2) (e : Edge rev) :
    incN rev σ c e = ∑ d, if (Quot.mk _ d : Edge rev) = e then c (Quot.mk _ d) else 0 := by
  simp only [incN, LinearMap.pi_apply, LinearMap.sum_apply, ite_smul, one_smul, zero_smul]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  split_ifs <;> rfl

theorem sumF_apply {W : Type*} [Fintype W] (w : W → ZMod 2) :
    (∑ v : W, LinearMap.proj (R := ZMod 2) (φ := fun _ : W => ZMod 2) v) w = ∑ v, w v := by
  simp [LinearMap.sum_apply]

noncomputable def iota (rev : Equiv.Perm D) : (Edge rev → ZMod 2) →ₗ[ZMod 2] (D → ZMod 2) :=
  LinearMap.funLeft (ZMod 2) (ZMod 2) (fun d : D => (Quot.mk _ d : Edge rev))

omit [Fintype D] [DecidableEq D] in
theorem iota_inj (rev : Equiv.Perm D) : Function.Injective (iota rev) :=
  LinearMap.funLeft_injective_of_surjective _ _ _ (fun e => Quot.exists_rep e)

theorem Z_eq (rev σ : Equiv.Perm D) (hrev : ∀ d, rev (rev d) = d) :
    cycleSpace rev σ = (LinearMap.ker (incA rev σ)).map (iota rev) := by
  have hv : ∀ d0 (f : D → ZMod 2), ∑ d, (if (Quot.mk _ d : Vert σ) = Quot.mk _ d0 then f d else 0)
      = ∑ d ∈ univ.filter (fun d => σ.SameCycle d0 d), f d := by
    intro d0 f
    rw [sum_filter]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    have : ((Quot.mk (fun a b : D => b = σ a) d : Vert σ) = Quot.mk _ d0) ↔ σ.SameCycle d0 d := by
      rw [quot_eq_iff]; exact ⟨fun h => h.symm, fun h => h.symm⟩
    simp only [this]
  have hmk : ∀ d, (Quot.mk (fun a b : D => b = rev a) (rev d) : Edge rev) = Quot.mk _ d :=
    fun d => ((edge_eq_iff rev hrev d (rev d)).2 (Or.inr rfl)).symm
  ext x
  rw [mem_Z, Submodule.mem_map]
  constructor
  · rintro ⟨hs, hz⟩
    refine ⟨fun e => x (Quot.out e), ?_, ?_⟩
    · rw [LinearMap.mem_ker]; funext v
      obtain ⟨d0, rfl⟩ := Quot.exists_rep v
      rw [incA_apply]
      simp only [sym_out rev hrev x hs]
      rw [hv d0 x]; exact hz d0
    · funext d; exact sym_out rev hrev x hs d
  · rintro ⟨z, hz, rfl⟩
    rw [LinearMap.mem_ker] at hz
    refine ⟨fun d => ?_, fun d0 => ?_⟩
    · simp [iota, LinearMap.funLeft_apply, hmk]
    · have := congrFun hz (Quot.mk _ d0)
      rw [incA_apply, hv d0] at this
      simpa [iota, LinearMap.funLeft_apply] using this

theorem range_A (rev σ : Equiv.Perm D) (hrev : ∀ d, rev (rev d) = d) (hfp : ∀ d, rev d ≠ d)
    (hcon : MapConnected rev σ) (x0 : D) :
    LinearMap.range (incA rev σ) =
      LinearMap.ker (∑ v : Vert σ, LinearMap.proj (R := ZMod 2) (φ := fun _ : Vert σ => ZMod 2) v) := by
  have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker, sumF_apply]
    simp_rw [incA_apply]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, mem_univ, if_true]
    rw [← fiber_sum rev hrev hfp]
    refine Finset.sum_eq_zero (fun e _ => ?_)
    have : (Quot.mk (fun a b : D => b = rev a) (rev (Quot.out e)) : Edge rev) =
        Quot.mk _ (Quot.out e) :=
      ((edge_eq_iff rev hrev _ _).2 (Or.inr rfl)).symm
    rw [this]; exact h2 _
  · let S := LinearMap.range (incA rev σ)
    let δ : Vert σ → (Vert σ → ZMod 2) := fun v j => if v = j then 1 else 0
    have hedge : ∀ d, δ (Quot.mk _ d) + δ (Quot.mk _ (rev d)) ∈ S := by
      intro d
      refine ⟨fun e => if e = Quot.mk _ d then 1 else 0, ?_⟩
      funext v
      rw [incA_apply]
      rw [show (∑ x, if (Quot.mk _ x : Vert σ) = v then
            (if (Quot.mk (fun a b : D => b = rev a) x : Edge rev) = Quot.mk _ d then
              (1 : ZMod 2) else 0) else 0) =
          ∑ x, if (Quot.mk (fun a b : D => b = rev a) x : Edge rev) = Quot.mk _ d then
            (if (Quot.mk _ x : Vert σ) = v then 1 else 0) else 0 from
        Finset.sum_congr rfl (fun x _ => by split_ifs <;> rfl)]
      rw [sum_edge_class rev hrev hfp]
      rfl
    have h2' : ∀ f : Vert σ → ZMod 2, f + f = 0 := fun f => funext fun v => h2 (f v)
    have hpair : ∀ x y : D, δ (Quot.mk _ x) + δ (Quot.mk _ y) ∈ S := by
      intro x y
      induction hcon x y with
      | rel a b hab =>
        rcases hab with rfl | rfl
        · exact hedge a
        · have : (Quot.mk (fun a b : D => b = σ a) (σ a) : Vert σ) = Quot.mk _ a :=
            (Quot.sound (r := fun a b : D => b = σ a) rfl).symm
          rw [this, h2']; exact S.zero_mem
      | refl a => rw [h2']; exact S.zero_mem
      | symm a b _ ih => rw [add_comm]; exact ih
      | trans a b c _ _ ih1 ih2 =>
        have := S.add_mem ih1 ih2
        have e : δ (Quot.mk _ a) + δ (Quot.mk _ b) + (δ (Quot.mk _ b) + δ (Quot.mk _ c)) =
            δ (Quot.mk _ a) + δ (Quot.mk _ c) := by
          rw [add_assoc, ← add_assoc (δ (Quot.mk _ b)), h2', zero_add]
        rwa [e] at this
    intro w hw
    rw [LinearMap.mem_ker, sumF_apply] at hw
    have hw' : w = ∑ v, w v • (δ v + δ (Quot.mk _ x0)) := by
      simp only [smul_add, sum_add_distrib, ← Finset.sum_smul, hw, zero_smul, add_zero]
      exact pi_eq_sum_univ w
    rw [hw']
    refine Submodule.sum_mem _ (fun v _ => Submodule.smul_mem _ _ ?_)
    have := hpair (Quot.out v) x0
    rwa [Quot.out_eq] at this


theorem fb_eq (rev σ : Equiv.Perm D) (hrev : ∀ d, rev (rev d) = d) (hfp : ∀ d, rev d ≠ d)
    (d0 : D) : faceBoundary rev σ d0 =
      iota rev (incN rev σ (fun j => if (Quot.mk _ d0 : Face rev σ) = j then 1 else 0)) := by
  have hf : ∀ x y : D, ((Quot.mk (fun a b : D => b = σ (rev a)) x : Face rev σ) = Quot.mk _ y) ↔
      (σ * rev).SameCycle x y := fun x y => quot_eq_iff (σ * rev) x y
  funext d
  simp only [iota, LinearMap.funLeft_apply, incN_apply]
  rw [sum_edge_class rev hrev hfp
    (fun x => if (Quot.mk _ d0 : Face rev σ) = Quot.mk _ x then (1 : ZMod 2) else 0) d]
  simp only [faceBoundary, hf]

theorem B_eq (rev σ : Equiv.Perm D) (hrev : ∀ d, rev (rev d) = d) (hfp : ∀ d, rev d ≠ d) :
    boundarySpace rev σ = (LinearMap.range (incN rev σ)).map (iota rev) := by
  apply le_antisymm
  · rw [boundarySpace, Submodule.span_le]
    rintro _ ⟨d0, rfl⟩
    rw [fb_eq rev σ hrev hfp d0]
    exact Submodule.mem_map_of_mem (LinearMap.mem_range_self _ _)
  · rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    rw [pi_eq_sum_univ c, map_sum, map_sum]
    refine Submodule.sum_mem _ (fun f _ => ?_)
    rw [map_smul, map_smul]
    refine Submodule.smul_mem _ _ ?_
    have : f = (Quot.mk _ (Quot.out f) : Face rev σ) := (Quot.out_eq f).symm
    rw [this, ← fb_eq rev σ hrev hfp]
    exact Submodule.subset_span ⟨_, rfl⟩

theorem ker_N (rev σ : Equiv.Perm D) (hrev : ∀ d, rev (rev d) = d) (hfp : ∀ d, rev d ≠ d)
    (hcon : MapConnected rev σ) (x0 : D) :
    LinearMap.ker (incN rev σ) = Submodule.span (ZMod 2) {fun _ => 1} := by
  have hN : ∀ c d, incN rev σ c (Quot.mk _ d) =
      c (Quot.mk _ d) + c (Quot.mk _ (rev d)) := by
    intro c d; rw [incN_apply, sum_edge_class rev hrev hfp (fun x => c (Quot.mk _ x)) d]
  apply le_antisymm
  · intro c hc
    rw [LinearMap.mem_ker] at hc
    have hr : ∀ d, c (Quot.mk _ (rev d)) = c (Quot.mk _ d) := by
      intro d
      have := hN c d
      rw [hc, Pi.zero_apply] at this
      have key : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
      exact key _ _ this.symm
    have hall : ∀ x y : D, c (Quot.mk _ x) = c (Quot.mk _ y) := by
      intro x y
      induction hcon x y with
      | rel a b hab =>
        rcases hab with rfl | rfl
        · exact (hr a).symm
        · have : (Quot.mk (fun a b : D => b = σ (rev a)) (σ a) : Face rev σ) =
              Quot.mk _ (rev a) :=
            (Quot.sound (r := fun a b : D => b = σ (rev a)) (by rw [hrev])).symm
          rw [this, hr]
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
    rw [Submodule.mem_span_singleton]
    refine ⟨c (Quot.mk _ x0), funext fun f => ?_⟩
    obtain ⟨d, rfl⟩ := Quot.exists_rep f
    simp [hall x0 d]
  · rw [Submodule.span_le]
    rintro _ rfl
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    funext e
    obtain ⟨d, rfl⟩ := Quot.exists_rep e
    rw [hN, Pi.zero_apply]; exact (by decide : (1 : ZMod 2) + 1 = 0)

theorem dim_formula (rev σ : Equiv.Perm D) (hrev : ∀ d, rev (rev d) = d) (hfp : ∀ d, rev d ≠ d)
    (hcon : MapConnected rev σ) (x0 : D) :
    Module.finrank (ZMod 2) (cycleSpace rev σ) + Nat.card (Vert σ) + Nat.card (Face rev σ) =
      Module.finrank (ZMod 2) (boundarySpace rev σ) + Nat.card (Edge rev) + 2 := by
  have hZ : Module.finrank (ZMod 2) (cycleSpace rev σ) =
      Module.finrank (ZMod 2) (LinearMap.ker (incA rev σ)) := by
    rw [Z_eq rev σ hrev]
    exact (Submodule.equivMapOfInjective _ (iota_inj rev) _).finrank_eq.symm
  have hB : Module.finrank (ZMod 2) (boundarySpace rev σ) =
      Module.finrank (ZMod 2) (LinearMap.range (incN rev σ)) := by
    rw [B_eq rev σ hrev hfp]
    exact (Submodule.equivMapOfInjective _ (iota_inj rev) _).finrank_eq.symm
  have h1 := LinearMap.finrank_range_add_finrank_ker (incA rev σ)
  have h3 := LinearMap.finrank_range_add_finrank_ker (incN rev σ)
  set sF := (∑ v : Vert σ, LinearMap.proj (R := ZMod 2) (φ := fun _ : Vert σ => ZMod 2) v)
  have h2 := LinearMap.finrank_range_add_finrank_ker sF
  have hsurj : LinearMap.range sF = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro a
    refine ⟨fun j => if (Quot.mk _ x0 : Vert σ) = j then a else 0, ?_⟩
    rw [sumF_apply, Finset.sum_ite_eq]; simp
  rw [hsurj, finrank_top, Module.finrank_self, ← range_A rev σ hrev hfp hcon x0] at h2
  rw [ker_N rev σ hrev hfp hcon x0, finrank_span_singleton] at h3
  · simp only [Module.finrank_fintype_fun_eq_card] at h1 h2 h3
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    omega
  · intro h
    have := congrFun h (Quot.mk _ x0)
    exact one_ne_zero this

end dims
end OMA.P445

namespace OMA.P445
open OMA.S_mo_445347_c2

section parts34
variable {D : Type} [Fintype D] [DecidableEq D]

theorem fb_mem (rev σ : Equiv.Perm D) (hrev : ∀ d, rev (rev d) = d) (d0 : D) :
    faceBoundary rev σ d0 ∈ cycleSpace rev σ := by
  have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
  rw [mem_Z]
  refine ⟨fun d => ?_, fun d1 => ?_⟩
  · simp only [faceBoundary, hrev]; rw [add_comm]
  · simp only [faceBoundary]
    rw [sum_add_distrib]
    have hs : ∀ d, ((σ * rev).SameCycle d0 (rev d)) ↔ (σ * rev).SameCycle d0 (σ d) := by
      intro d
      have : (σ * rev).SameCycle (rev d) (σ d) := by
        have := (Equiv.Perm.sameCycle_apply_right (f := σ * rev) (x := rev d) (y := rev d)).2
          (Equiv.Perm.SameCycle.refl _ _)
        simpa [Equiv.Perm.mul_apply, hrev] using this
      exact ⟨fun h => h.trans this, fun h => h.trans this.symm⟩
    simp only [hs]
    rw [sum_class_apply σ d1 (fun d => if (σ * rev).SameCycle d0 d then (1 : ZMod 2) else 0)]
    exact h2 _

theorem B_le_Z (rev σ : Equiv.Perm D) (hrev : ∀ d, rev (rev d) = d) :
    boundarySpace rev σ ≤ cycleSpace rev σ := by
  rw [boundarySpace, Submodule.span_le]
  rintro _ ⟨d0, rfl⟩
  exact fb_mem rev σ hrev d0

omit [Fintype D] [DecidableEq D] in
theorem dual_connected (rev next : Equiv.Perm D) (hrev : ∀ d, rev (rev d) = d)
    (hcon : MapConnected rev next) : MapConnected rev (next * rev) := by
  intro x y
  induction hcon x y with
  | rel a b hab =>
    rcases hab with rfl | rfl
    · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
    · have h1 : Relation.EqvGen (fun a b : D => b = rev a ∨ b = (next * rev) a) a (rev a) :=
        Relation.EqvGen.rel _ _ (Or.inl rfl)
      have h2 : Relation.EqvGen (fun a b : D => b = rev a ∨ b = (next * rev) a) (rev a)
          (next a) := Relation.EqvGen.rel _ _ (Or.inr (by rw [Equiv.Perm.mul_apply, hrev]))
      exact h1.trans _ _ _ h2
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2

theorem part3 (rev next : Equiv.Perm D) (hrev : ∀ d, rev (rev d) = d) (hfp : ∀ d, rev d ≠ d)
    (hne : Nonempty D) (hcon : MapConnected rev next) (g : ℕ)
    (hg : Nat.card (Vert next) + Nat.card (Face rev next) + 2 * g = Nat.card (Edge rev) + 2) :
    ∃ c : Fin (2 * g) → D → ZMod 2,
      Submodule.span (ZMod 2) (Set.range c) ⊔ boundarySpace rev (next * rev) =
        cycleSpace rev (next * rev) := by
  obtain ⟨x0⟩ := hne
  have hdim := dim_formula rev (next * rev) hrev hfp (dual_connected rev next hrev hcon) x0
  have hV : Nat.card (Vert (next * rev)) = Nat.card (Face rev next) := rfl
  have hrel : (fun a b : D => b = (next * rev) (rev a)) = (fun a b : D => b = next a) := by
    funext a b; simp [Equiv.Perm.mul_apply, hrev]
  have hF : Nat.card (Face rev (next * rev)) = Nat.card (Vert next) := by
    show Nat.card (Quot (fun a b : D => b = (next * rev) (rev a))) = _
    rw [hrel]
  rw [hV, hF] at hdim
  set Z := cycleSpace rev (next * rev)
  set B := boundarySpace rev (next * rev)
  have hBZ : B ≤ Z := B_le_Z rev _ hrev
  have hfr : Module.finrank (ZMod 2) Z = Module.finrank (ZMod 2) B + 2 * g := by omega
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (B.comap Z.subtype)
  have hB' : Module.finrank (ZMod 2) (B.comap Z.subtype) = Module.finrank (ZMod 2) B :=
    (Submodule.comapSubtypeEquivOfLe hBZ).finrank_eq
  have hCd : Module.finrank (ZMod 2) C = 2 * g := by
    have := Submodule.finrank_add_eq_of_isCompl hC
    omega
  let b := Module.finBasisOfFinrankEq (ZMod 2) C hCd
  refine ⟨fun i => (((b i : C) : Z) : D → ZMod 2), le_antisymm ?_ ?_⟩
  · refine sup_le ?_ hBZ
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ((b i : C) : Z).2
  · intro x hx
    have htop : (⟨x, hx⟩ : Z) ∈ B.comap Z.subtype ⊔ C := by rw [hC.sup_eq_top]; trivial
    obtain ⟨y, hy, z, hzC, hyz⟩ := Submodule.mem_sup.1 htop
    have hx' : x = (y : D → ZMod 2) + (z : D → ZMod 2) := by
      have := congrArg Subtype.val hyz; simpa using this.symm
    rw [hx']
    refine Submodule.add_mem _ (Submodule.mem_sup_right hy) (Submodule.mem_sup_left ?_)
    have hs := b.sum_repr ⟨z, hzC⟩
    have hs' := congrArg (fun w : C => ((w : Z) : D → ZMod 2)) hs
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hs'
    rw [← hs']
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

theorem part4 {D : Type} [Finite D] (rev next : Equiv.Perm D) (hrev : ∀ d, rev (rev d) = d)
    (hfp : ∀ d, rev d ≠ d) (hcon : MapConnected rev next)
    (h2 : Nat.card (Vert next) + Nat.card (Face rev next) = Nat.card (Edge rev) + 2) :
    Eulerian next ↔ BipartiteDual rev next := by
  classical
  let _ := Fintype.ofFinite D
  rcases isEmpty_or_nonempty D with hD | hD
  · constructor
    · intro _; exact ⟨fun _ => true, fun d => isEmptyElim d⟩
    · intro _ d; exact isEmptyElim d
  · obtain ⟨c, hc⟩ := part3 rev next hrev hfp hD hcon 0 (by simpa using h2)
    rw [part2 rev next hrev hfp c hc]
    simp

end parts34
end OMA.P445

namespace OMA.P445
open OMA.S_mo_445347_c2

section build
variable {D V : Type}

/-- A permutation of `D` acting fibrewise through an identification with a sigma type. -/
def liftP {X : V → Type} (Φ : D ≃ Σ v, X v) (s : ∀ v, Equiv.Perm (X v)) : Equiv.Perm D :=
  (Φ.trans (Equiv.sigmaCongrRight s)).trans Φ.symm

theorem liftP_apply {X : V → Type} (Φ : D ≃ Σ v, X v) (s : ∀ v, Equiv.Perm (X v)) (d : D) :
    Φ (liftP Φ s d) = ⟨(Φ d).1, s _ (Φ d).2⟩ := by
  simp [liftP]

theorem liftP_pow {X : V → Type} (Φ : D ≃ Σ v, X v) (s : ∀ v, Equiv.Perm (X v)) (d : D) (n : ℕ) :
    Φ ((liftP Φ s ^ n) d) = ⟨(Φ d).1, (s (Φ d).1 ^ n) (Φ d).2⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, liftP_apply, ih, pow_succ', Equiv.Perm.mul_apply]

/-- Each fibre of a map from a finite type, of even size, identified with `Fin k × Bool`. -/
theorem fibre_equiv [Finite D] (vert : D → V) (heven : ∀ v, Even (Nat.card {d // vert d = v})) :
    ∃ (k : V → ℕ) (Φ : D ≃ Σ v, Fin (k v) × Bool), ∀ d, (Φ d).1 = vert d := by
  classical
  have hk : ∀ v, Nat.card {d // vert d = v} = Nat.card {d // vert d = v} / 2 * 2 := by
    intro v; obtain ⟨r, hr⟩ := heven v; omega
  let e : ∀ v, {d // vert d = v} ≃ Fin (Nat.card {d // vert d = v} / 2) × Bool := fun v =>
    (Finite.equivFin _).trans ((finCongr (hk v)).trans
      (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finTwoEquiv)))
  exact ⟨_, (Equiv.sigmaFiberEquiv vert).symm.trans (Equiv.sigmaCongrRight e), fun d => rfl⟩

theorem not_sameCycle_rev (rev τ : Equiv.Perm D) (hrev : ∀ d, rev (rev d) = d)
    (hfp : ∀ d, rev d ≠ d) (hτ : ∀ d, τ (τ d) = d) (hτfp : ∀ d, τ d ≠ d) (x : D) :
    ¬ (τ * rev).SameCycle x (rev x) := by
  set ρ := τ * rev with hρ
  have hinv : ∀ y, ρ⁻¹ y = rev (τ y) := by
    intro y
    rw [Equiv.Perm.inv_eq_iff_eq, hρ, Equiv.Perm.mul_apply, hrev, hτ]
  have hconj : rev * ρ * rev = ρ⁻¹ := by
    ext y; rw [hinv]; simp only [hρ, Equiv.Perm.mul_apply, hrev]
  have hrevinv : rev⁻¹ = rev := by
    ext y; rw [Equiv.Perm.inv_eq_iff_eq, hrev]
  have hz : ∀ j : ℤ, rev * ρ ^ j * rev = ρ ^ (-j) := by
    intro j
    have := conj_zpow (a := rev) (b := ρ) (i := j)
    rw [hrevinv, hconj, inv_zpow'] at this
    exact this.symm
  have hap : ∀ (j : ℤ) y, rev ((ρ ^ j) y) = (ρ ^ (-j)) (rev y) := by
    intro j y
    have := congrArg (fun f : Equiv.Perm D => f (rev y)) (hz j)
    simpa [Equiv.Perm.mul_apply, hrev] using this
  have hmul : ∀ (a b : ℤ) y, (ρ ^ a) ((ρ ^ b) y) = (ρ ^ (a + b)) y := by
    intro a b y; rw [zpow_add, Equiv.Perm.mul_apply]
  rintro ⟨i, hi⟩
  obtain ⟨l, hl | hl⟩ := Int.even_or_odd' i
  · apply hfp ((ρ ^ l) x)
    rw [hap, ← hi, hl, hmul]
    congr 2; ring
  · apply hτfp (rev ((ρ ^ l) x))
    have h1 : rev ((ρ ^ l) x) = (ρ ^ (1 + l)) x := by
      rw [hap, ← hi, hl, hmul]; congr 2; ring
    have h2 : (ρ ^ (1 + l)) x = ρ ((ρ ^ l) x) := by rw [zpow_one_add]; rfl
    have h3 : ρ ((ρ ^ l) x) = τ (rev ((ρ ^ l) x)) := rfl
    exact (h3.symm.trans h2.symm).trans h1.symm

theorem exists_out [Finite D] (rev τ : Equiv.Perm D) (hrev : ∀ d, rev (rev d) = d)
    (hfp : ∀ d, rev d ≠ d) (hτ : ∀ d, τ (τ d) = d) (hτfp : ∀ d, τ d ≠ d) :
    ∃ out : D → Bool, (∀ d, out (rev d) = !(out d)) ∧ ∀ d, out (τ d) = !(out d) := by
  classical
  let _ := Fintype.ofFinite D
  set ρ := τ * rev with hρ
  let enc := Fintype.equivFin D
  let m : D → ℕ := fun x => sInf ((fun a => ((enc a : Fin _) : ℕ)) '' {a | ρ.SameCycle x a})
  have hmem : ∀ x, ∃ a, ρ.SameCycle x a ∧ ((enc a : Fin _) : ℕ) = m x := by
    intro x
    have := Nat.sInf_mem (s := (fun a => ((enc a : Fin _) : ℕ)) '' {a | ρ.SameCycle x a})
      ⟨_, x, Equiv.Perm.SameCycle.refl _ _, rfl⟩
    obtain ⟨a, ha, he⟩ := this
    exact ⟨a, ha, he⟩
  have hm1 : ∀ x y, ρ.SameCycle x y → m x = m y := by
    intro x y hxy
    have : {a | ρ.SameCycle x a} = {a | ρ.SameCycle y a} := by
      ext a; exact ⟨fun h => hxy.symm.trans h, fun h => hxy.trans h⟩
    simp only [m, this]
  have hm2 : ∀ x, m x ≠ m (rev x) := by
    intro x h
    obtain ⟨a, ha, hae⟩ := hmem x
    obtain ⟨b, hb, hbe⟩ := hmem (rev x)
    have hab : a = b := enc.injective (Fin.ext (by rw [hae, hbe, h]))
    subst hab
    exact not_sameCycle_rev rev τ hrev hfp hτ hτfp x (ha.trans hb.symm)
  have hflip : ∀ a b : ℕ, a ≠ b → decide (b < a) = !decide (a < b) := by
    intro a b h
    rcases lt_or_gt_of_ne h with h | h
    · simp [h, not_lt.2 h.le]
    · simp [h, not_lt.2 h.le]
  refine ⟨fun x => decide (m x < m (rev x)), fun d => ?_, fun d => ?_⟩
  · simp only [hrev]; exact hflip _ _ (hm2 d)
  · have h1 : m (τ d) = m (rev d) := by
      apply (hm1 _ _ _).symm
      have := (Equiv.Perm.sameCycle_apply_right (f := ρ) (x := rev d) (y := rev d)).2
        (Equiv.Perm.SameCycle.refl _ _)
      simpa [hρ, Equiv.Perm.mul_apply, hrev] using this
    have h2 : m (rev (τ d)) = m d := by
      apply (hm1 _ _ _)
      have := (Equiv.Perm.sameCycle_apply_right (f := ρ) (x := rev (τ d)) (y := rev (τ d))).2
        (Equiv.Perm.SameCycle.refl _ _)
      simpa [hρ, Equiv.Perm.mul_apply, hrev, hτ] using this
    simp only [h1, h2]
    exact hflip _ _ (hm2 d)

/-- One step of the rotation on `Fin j × Bool`: out-dart to in-dart, in-dart to the next
out-dart. -/
def st (j : ℕ) : Equiv.Perm (Fin j × Bool) where
  toFun p := if p.2 then (p.1, false) else (finRotate j p.1, true)
  invFun p := if p.2 then ((finRotate j).symm p.1, false) else (p.1, true)
  left_inv p := by
    rcases p with ⟨a, _ | _⟩
    · show (if true = true then ((finRotate j).symm (finRotate j a), false) else _) = (a, false)
      simp only [if_true, Equiv.symm_apply_apply]
    · rfl
  right_inv p := by
    rcases p with ⟨a, _ | _⟩
    · rfl
    · show (if false = true then _ else (finRotate j ((finRotate j).symm a), true)) = (a, true)
      simp only [Bool.false_eq_true, if_false, Equiv.apply_symm_apply]

theorem st_snd (j : ℕ) (p : Fin j × Bool) : (st j p).2 = !p.2 := by
  rcases p with ⟨a, _ | _⟩ <;> rfl

theorem st_trans (j : ℕ) (a b : Fin j × Bool) : ∃ n : ℕ, (st j ^ n) a = b := by
  rcases j with _ | n
  · exact a.1.elim0
  have hstep1 : ∀ i : Fin (n + 1), (st (n + 1)).SameCycle (i, true) (i, false) := by
    intro i
    have := (Equiv.Perm.sameCycle_apply_right (f := st (n + 1)) (x := (i, true))
      (y := (i, true))).2 (Equiv.Perm.SameCycle.refl _ _)
    simpa [st] using this
  have hstep2 : ∀ i : Fin n, (st (n + 1)).SameCycle (i.castSucc, false) (i.succ, true) := by
    intro i
    have := (Equiv.Perm.sameCycle_apply_right (f := st (n + 1)) (x := (i.castSucc, false))
      (y := (i.castSucc, false))).2 (Equiv.Perm.SameCycle.refl _ _)
    have he : finRotate (n + 1) i.castSucc = i.succ := by
      rw [finRotate_apply, Fin.coeSucc_eq_succ]
    simpa [st, he] using this
  have hall : ∀ i : Fin (n + 1), (st (n + 1)).SameCycle (0, true) (i, true) := by
    intro i
    induction i using Fin.induction with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ i ih => exact (ih.trans (hstep1 _)).trans (hstep2 i)
  have hall' : ∀ p : Fin (n + 1) × Bool, (st (n + 1)).SameCycle (0, true) p := by
    rintro ⟨i, _ | _⟩
    · exact (hall i).trans (hstep1 i)
    · exact hall i
  exact ((hall' a).symm.trans (hall' b)).exists_nat_pow_eq

end build
end OMA.P445

namespace OMA.P445
open OMA.S_mo_445347_c2

section rot
variable {D V : Type}

theorem exists_rot [Finite D] (vert : D → V) (τ : Equiv.Perm D) (out : D → Bool)
    (hτv : ∀ d, vert (τ d) = vert d) (hτ : ∀ d, τ (τ d) = d) (hoτ : ∀ d, out (τ d) = !(out d)) :
    ∃ next : Equiv.Perm D, (∀ d, vert (next d) = vert d) ∧
      (∀ d d', vert d = vert d' → next.SameCycle d d') ∧ ∀ d, out (next d) = !(out d) := by
  classical
  let O : V → Type := fun v => {d // vert d = v ∧ out d = true}
  let f : ∀ v, {d // vert d = v} ≃ O v × Bool := fun v =>
    { toFun := fun d => (if h : out d.1 = true then ⟨d.1, d.2, h⟩ else
          ⟨τ d.1, by rw [hτv]; exact d.2, by rw [hoτ]; simpa using h⟩, out d.1)
      invFun := fun p => if p.2 then ⟨p.1.1, p.1.2.1⟩ else ⟨τ p.1.1, by rw [hτv]; exact p.1.2.1⟩
      left_inv := by
        rintro ⟨d, hd⟩
        by_cases h : out d = true
        · simp [h]
        · simp [h, hτ]
      right_inv := by
        rintro ⟨⟨o, ho1, ho2⟩, b⟩
        cases b
        · have h1 : out (τ o) = false := by rw [hoτ, ho2]; rfl
          simp [h1, hτ]
        · simp [ho2] }
  let e : ∀ v, {d // vert d = v} ≃ Fin (Nat.card (O v)) × Bool := fun v =>
    (f v).trans (Equiv.prodCongr (Finite.equivFin (O v)) (Equiv.refl Bool))
  let Ψ : D ≃ Σ v, Fin (Nat.card (O v)) × Bool :=
    (Equiv.sigmaFiberEquiv vert).symm.trans (Equiv.sigmaCongrRight e)
  have hΨ1 : ∀ d, (Ψ d).1 = vert d := fun d => rfl
  have hΨ2 : ∀ d, (Ψ d).2.2 = out d := fun d => rfl
  refine ⟨liftP Ψ (fun v => st (Nat.card (O v))), fun d => ?_, fun d d' hdd => ?_, fun d => ?_⟩
  · rw [← hΨ1, liftP_apply, hΨ1]
  · have h1 : (Ψ d).1 = (Ψ d').1 := by rw [hΨ1, hΨ1, hdd]
    have key : ∃ n : ℕ, (⟨(Ψ d).1, (st _ ^ n) (Ψ d).2⟩ : Σ v, Fin (Nat.card (O v)) × Bool) =
        Ψ d' := by
      generalize Ψ d = p at h1 ⊢
      generalize Ψ d' = q at h1 ⊢
      rcases p with ⟨v, a⟩
      rcases q with ⟨w, b⟩
      simp only at h1
      subst h1
      obtain ⟨n, hn⟩ := st_trans _ a b
      exact ⟨n, by rw [hn]⟩
    obtain ⟨n, hn⟩ := key
    refine ⟨n, ?_⟩
    rw [zpow_natCast]
    apply Ψ.injective
    rw [liftP_pow, hn]
  · rw [← hΨ2, ← hΨ2, liftP_apply, st_snd]

theorem eul_of_bip [Fintype D] [DecidableEq D] (rev next : Equiv.Perm D)
    (hrev : ∀ d, rev (rev d) = d) (hb : BipartiteDual rev next) : Eulerian next := by
  have h1 := B_le_Z rev next hrev ((bip_iff rev next).1 hb)
  rw [mem_Z] at h1
  intro d0
  have := h1.2 d0
  rw [sum_const, nsmul_eq_mul, mul_one, card_class] at this
  exact ZMod.natCast_eq_zero_iff_even.1 this

theorem part5 [Finite D] (rev : Equiv.Perm D) (vert : D → V) (hrev : ∀ d, rev (rev d) = d)
    (hfp : ∀ d, rev d ≠ d) :
    (∀ v, Even (Nat.card {d // vert d = v})) ↔
      ∃ next : Equiv.Perm D, (∀ d, vert (next d) = vert d) ∧
        (∀ d d', vert d = vert d' → next.SameCycle d d') ∧ BipartiteDual rev next := by
  classical
  constructor
  · intro heven
    obtain ⟨k, Φ, hΦ⟩ := fibre_equiv vert heven
    let τ := liftP Φ (fun v => Equiv.prodCongr (Equiv.refl (Fin (k v))) Equiv.boolNot)
    have hτv : ∀ d, vert (τ d) = vert d := by
      intro d; rw [← hΦ (τ d), liftP_apply, hΦ]
    have hτ : ∀ d, τ (τ d) = d := by
      intro d
      have key : ∀ (z : Σ v, Fin (k v) × Bool),
          (⟨z.1, Prod.map id not (Prod.map id not z.2)⟩ : Σ v, Fin (k v) × Bool) = z := by
        rintro ⟨v, a, b⟩; simp
      simp [τ, liftP, Equiv.boolNot]
      rw [key, Equiv.symm_apply_apply]
    have hτfp : ∀ d, τ d ≠ d := by
      intro d h
      have := congrArg (fun z : (Σ v, Fin (k v) × Bool) => z.2.2) (congrArg Φ h)
      rw [liftP_apply] at this
      simp [Equiv.boolNot] at this
    obtain ⟨out, ho1, ho2⟩ := exists_out rev τ hrev hfp hτ hτfp
    obtain ⟨next, hn1, hn2, hn3⟩ := exists_rot vert τ out hτv hτ ho2
    exact ⟨next, hn1, hn2, (part1 rev next hrev).2 ⟨out, ho1, hn3⟩⟩
  · rintro ⟨next, hv, ht, hb⟩ v
    let _ := Fintype.ofFinite D
    have he := eul_of_bip rev next hrev hb
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    by_cases h : ∃ d, vert d = v
    · obtain ⟨d, hd⟩ := h
      have hf : univ.filter (fun d' => vert d' = v) = univ.filter (fun d' => next.SameCycle d d') := by
        ext d'
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · intro h'; exact ht d d' (hd.trans h'.symm)
        · intro h'
          obtain ⟨n, rfl⟩ := h'.exists_nat_pow_eq
          rw [← hd]
          induction n with
          | zero => simp
          | succ n ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, hv, ih ((Equiv.Perm.SameCycle.refl _ _).trans
              ⟨n, by simp⟩)]
      rw [hf, card_class]
      exact he d
    · push Not at h
      have : univ.filter (fun d' => vert d' = v) = ∅ := by
        ext d'; simp [h d']
      rw [this, card_empty]; exact ⟨0, rfl⟩

end rot
end OMA.P445

theorem OMA.solution : type_of% @OMA.S_mo_445347_c2.main :=
  ⟨fun rev next hrev => OMA.P445.part1 rev next hrev,
   fun rev next hrev hfp _ _ _ c hc => OMA.P445.part2 rev next hrev hfp c hc,
   fun rev next hrev hfp hne hcon g hg => OMA.P445.part3 rev next hrev hfp hne hcon g hg,
   fun rev next hrev hfp hcon h2 => OMA.P445.part4 rev next hrev hfp hcon h2,
   fun rev vert hrev hfp => OMA.P445.part5 rev vert hrev hfp⟩
