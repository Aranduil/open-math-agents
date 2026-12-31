import OMAStatements.S_mo_429329
import Mathlib

-- Credit: @Qwert-ly
/-!
Three strands and the crossing numbers of a kernel word.

On three strands the central element has weight zero for the grading
deg(q) = 1, deg(t) = -3. After cyclic reduction, each mixed block raises
the weight of the last coordinate by exactly one.
-/

namespace OMA.R_mo_429329_R2
open OMA.S_mo_429329
open scoped Matrix
noncomputable section

private abbrev gen {n : ℕ} (i : Generator n) : BraidGroup n :=
  PresentedGroup.of (rels := artinRelators n) i

private def Realizes {n p : ℕ} (ρ : BraidGroup n →* (Matrices n p)ˣ) : Prop :=
  ∀ i : Generator n, (ρ (gen i)).val = generatorMatrix p i

lemma letters {n : ℕ} {P : BraidGroup n → Prop}
    (one : P 1) (pos : ∀ i g, P g → P (gen i * g))
    (neg : ∀ i g, P g → P ((gen i)⁻¹ * g)) (g : BraidGroup n) : P g := by
  have h : g ∈ Subgroup.closure (Set.range (@gen n)) := by
    rw [show Set.range (@gen n) = Set.range (PresentedGroup.of (rels := artinRelators n)) from rfl,
      PresentedGroup.closure_range_of]
    exact Subgroup.mem_top _
  exact Subgroup.closure_induction_left (p := fun x _ => P x) one
    (by rintro _ ⟨i, rfl⟩ g _ hg; exact pos i g hg)
    (by rintro _ ⟨i, rfl⟩ g _ hg; exact neg i g hg) h

lemma inject_of_kernel {U V : Type} [Group U] [Group V] (r : U →* V)
    (h : ∀ g, r g = 1 → g = 1) : Function.Injective r := by
  intro x y e
  exact mul_inv_eq_one.mp (h (x * y⁻¹) (by rw [map_mul, map_inv, e, mul_inv_cancel]))

namespace Three
private abbrev G := BraidGroup 3
private def a : G := gen (n := 3) 0
private def b : G := gen (n := 3) 1
private def X := a * b * a
private def Y := a * b
private def Z := X * X

lemma braid : a * b * a = b * a * b := by
  have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := artinRelators 3)
    (x := FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0)
    (y := FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)
    ⟨0, 1, Or.inr ⟨rfl, rfl⟩⟩
  simp only [map_mul] at h
  exact h

lemma cube : Y * Y * Y = Z := by
  unfold Z Y X
  calc
    _ = a * b * a * (b * a * b) := by simp only [mul_assoc]
    _ = _ := by rw [← braid]

lemma zx : Commute Z X := by unfold Z; exact (Commute.refl X).mul_left (Commute.refl X)
lemma zy : Commute Z Y := by
  rw [← cube]
  exact ((Commute.refl Y).mul_left (Commute.refl Y)).mul_left (Commute.refl Y)

-- The two nonidentity syllables of order three are represented by Y and Y².
private abbrev S := Option Bool
private def letter : S → G
  | none => X
  | some false => Y
  | some true => Y * Y

private def ev (w : List S) := (w.map letter).prod
@[simp] lemma ev_nil : ev [] = 1 := rfl
@[simp] lemma ev_cons (s : S) (w : List S) : ev (s :: w) = letter s * ev w := rfl
@[simp] lemma ev_append (u v : List S) : ev (u ++ v) = ev u * ev v := by simp [ev]

lemma ze (w : List S) : Commute Z (ev w) := by
  induction w with
  | nil => exact Commute.one_right _
  | cons s w ih =>
    apply Commute.mul_right _ ih
    rcases s with _ | (_ | _)
    · exact zx
    · exact zy
    · exact zy.mul_right zy

lemma ax : a = Y * Y * X * Z⁻¹ := by
  rw [show Y * Y * X = Z * a by rw [← cube]; simp [X, Y, mul_assoc]]
  have ha : a = Y⁻¹ * X := by unfold X Y; group
  have hc : Commute Z a := by rw [ha]; exact zy.inv_right.mul_right zx
  rw [hc.eq, mul_inv_cancel_right]

lemma bx : b = X * (Y * Y) * Z⁻¹ := by
  have hb : b = X⁻¹ * (Y * Y) := by unfold X Y; group
  rw [hb, mul_assoc, ← (zy.mul_right zy).inv_left.eq, ← mul_assoc]
  unfold Z
  group

lemma rep (g : G) : ∃ w : List S, ∃ k : ℤ, g = ev w * Z ^ k := by
  have step (u : List S) (d : ℤ) (g : G) (hg : ∃ w : List S, ∃ k : ℤ, g = ev w * Z ^ k) :
      ∃ w : List S, ∃ k : ℤ, ev u * Z ^ d * g = ev w * Z ^ k := by
    obtain ⟨v, k, rfl⟩ := hg
    refine ⟨u ++ v, d+k, ?_⟩
    rw [ev_append, zpow_add, ← mul_assoc, mul_assoc (ev u) (Z ^ d), ((ze v).zpow_left d).eq]
    simp only [mul_assoc]
  apply letters (P := fun g => ∃ w : List S, ∃ k : ℤ, g = ev w * Z ^ k) _ _ _ g
  · exact ⟨[], 0, by simp⟩
  · intro i g h
    fin_cases i
    · change ∃ w : List S, ∃ k : ℤ, a * g = ev w * Z ^ k
      rw [ax]
      simpa [letter, zpow_neg] using step [some true, none] (-1) g h
    · change ∃ w : List S, ∃ k : ℤ, b * g = ev w * Z ^ k
      rw [bx]
      simpa [letter, zpow_neg] using step [none, some true] (-1) g h
  · intro i g h
    fin_cases i
    · change ∃ w : List S, ∃ k : ℤ, a⁻¹ * g = ev w * Z ^ k
      have e : a⁻¹ = X * Y * Z⁻¹ := by
        rw [mul_assoc, ← zy.inv_left.eq, ← mul_assoc]
        unfold Z X Y
        group
      rw [e]
      simpa [letter, zpow_neg] using step [none, some false] (-1) g h
    · change ∃ w : List S, ∃ k : ℤ, b⁻¹ * g = ev w * Z ^ k
      have e : b⁻¹ = Y * X * Z⁻¹ := by
        unfold Z X Y
        rw [braid]
        group
      rw [e]
      simpa [letter, zpow_neg] using step [some false, none] (-1) g h


private def block (d : Bool) : G := if d then a else b⁻¹

lemma block_eq (d : Bool) : letter (some d) * X = block d * Z := by
  cases d
  · change Y * X = b⁻¹ * Z
    unfold Z X Y
    rw [braid]
    group
  · change Y * Y * X = a * Z
    exact (eq_mul_inv_iff_mul_eq.mp ax).symm

private def blocks (l : List Bool) := (l.map block).prod

section
variable {T : Type} [Group T] (r : G →* T)

-- A counterexample is recorded up to a central power. Choose the least
-- number of syllables, so rotation is free but adjacent equal factors
-- (two X syllables or two powers of Y) are impossible.
private def bad (w : List S) : Prop :=
  ∃ k : ℤ, r (ev w * Z ^ k) = 1 ∧ ev w * Z ^ k ≠ 1

private def shortest (w : List S) : Prop :=
  bad r w ∧ ∀ v, bad r v → w.length ≤ v.length

lemma rotate {u v : List S} (h : shortest r (u ++ v)) : shortest r (v ++ u) := by
  refine ⟨?_, fun w hw => by simpa [Nat.add_comm] using h.2 w hw⟩
  obtain ⟨k, he, hn⟩ := h.1
  refine ⟨k, ?_, ?_⟩
  have e : ev (v ++ u) * Z ^ k = (ev u)⁻¹ * (ev (u ++ v) * Z ^ k) * ev u := by
    rw [ev_append, ev_append, mul_assoc _ (ev u) (Z ^ k), ← ((ze u).zpow_left k).eq]
    group
  · rw [e, map_mul, map_mul, he, map_inv, mul_one, inv_mul_cancel]
  · intro h'
    apply hn
    have e' : ev (u ++ v) * Z ^ k = ev u * (ev (v ++ u) * Z ^ k) * (ev u)⁻¹ := by
      rw [ev_append, ev_append, mul_assoc _ (ev u) (Z ^ k), ← ((ze u).zpow_left k).eq]
      group
    rw [e', h', mul_one, mul_inv_cancel]

lemma shorten {s t : S} {w : List S} (h : shortest r (s :: t :: w))
    (v : List S) (d : ℤ) (hv : v.length < 2)
    (e : letter s * letter t = ev v * Z ^ d) : False := by
  obtain ⟨k, he, hn⟩ := h.1
  have hm := h.2 (v ++ w) (by
    refine ⟨d+k, ?_⟩
    have eq : ev (s :: t :: w) * Z ^ k = ev (v ++ w) * Z ^ (d+k) := by
      rw [ev_cons, ev_cons, ← mul_assoc, e, ev_append, zpow_add,
        mul_assoc (ev v) (Z ^ d), ((ze w).zpow_left d).eq]
      simp only [mul_assoc]
    rw [← eq]
    exact ⟨he, hn⟩)
  simp only [List.length_cons, List.length_append] at hm
  omega

lemma noXX {w : List S} (h : shortest r (none :: none :: w)) : False :=
  shorten r h [] 1 (by decide) (by simp [Z, letter])

lemma noYY {s t : Bool} {w : List S} (h : shortest r (some s :: some t :: w)) : False := by
  cases s <;> cases t
  · exact shorten r h [some true] 0 (by decide) (by simp [letter])
  · exact shorten r h [] 1 (by decide) (by simp [letter, ← mul_assoc, cube])
  · exact shorten r h [] 1 (by decide) (by simp [letter, cube])
  · exact shorten r h [some false] 1 (by decide) (by simp [letter, ← cube, mul_assoc])

-- Move the already parsed prefix to the end. Its initial Y-syllable
-- prevents a dangling Y-syllable at the end of the part still to read.
lemma parse (w : List S) (u : List S) (d : Bool) (h : shortest r ((some d :: w) ++ u))
    (hu : ∃ f v, u = some f :: v) :
    ∃ l : List Bool, l ≠ [] ∧ ev (some d :: w) = blocks l * Z ^ l.length := by
  cases w with
  | nil =>
    obtain ⟨f, v, rfl⟩ := hu
    exact (noYY r h).elim
  | cons s w =>
    cases s with
    | some => exact (noYY r h).elim
    | none =>
      cases w with
      | nil => exact ⟨[d], by simp, by simpa [blocks, show letter none = X from rfl] using block_eq d⟩
      | cons t w =>
        cases t with
        | none =>
          have hr := rotate r (u := [some d]) (v := none :: none :: (w ++ u)) h
          exact (noXX r hr).elim
        | some t =>
          have hr := rotate r (u := [some d, none]) (v := (some t :: w) ++ u) h
          rw [List.append_assoc] at hr
          obtain ⟨l, _, hl⟩ := parse w (u ++ [some d, none]) t hr (by
            obtain ⟨f, v, rfl⟩ := hu
            exact ⟨f, _, rfl⟩)
          refine ⟨d :: l, by simp, ?_⟩
          change letter (some d) * (X * ev (some t :: w)) =
            block d * blocks l * Z ^ (l.length + 1)
          rw [← mul_assoc, block_eq, mul_assoc, (ze _).eq, hl, pow_succ]
          simp only [mul_assoc]

lemma periodic (hz : ∀ k : ℤ, r (Z ^ k) = 1 → k = 0) (s : S) (h : bad r [s]) : False := by
  obtain ⟨k, he, -⟩ := h
  simp only [ev_cons, ev_nil, mul_one] at he
  have aux (g : G) (d m : ℕ) (hc : Commute Z g) (hg : g ^ d = Z ^ m)
      (hr : r (g * Z ^ k) = 1) : (m : ℤ) + k*d = 0 := by
    apply hz
    rw [zpow_add, zpow_natCast, ← hg, zpow_mul, zpow_natCast,
      ← (hc.symm.zpow_right k).mul_pow, map_pow, hr, one_pow]
  rcases s with _ | (_ | _)
  · have := aux X 2 1 zx (by rw [pow_two, pow_one]; rfl) he
    omega
  · have := aux Y 3 1 zy (by rw [pow_succ, pow_two, pow_one, cube]) he
    omega
  · have := aux (Y * Y) 3 2 (zy.mul_right zy)
      (by rw [← pow_two, ← pow_mul, show 2*3 = 3*2 by decide, pow_mul,
        show Y^3 = Z by rw [pow_succ, pow_two, cube]]) he
    omega

lemma startY (hz : ∀ k : ℤ, r (Z ^ k) = 1 → k = 0)
    (hm : ∀ l : List Bool, l ≠ [] → ∀ k : ℤ, r (blocks l * Z ^ k) ≠ 1)
    (d : Bool) (w : List S) (h : shortest r (some d :: w)) : False := by
  cases w with
  | nil => exact periodic r hz _ h.1
  | cons t w =>
    cases t with
    | some => exact noYY r h
    | none =>
      obtain ⟨k, he, _⟩ := h.1
      cases w with
      | nil =>
        apply hm [d] (by simp) (1+k)
        simpa [blocks, show letter none = X from rfl, block_eq, zpow_add, mul_assoc] using he
      | cons t w =>
        cases t with
        | none => exact noXX r (rotate r (u := [some d]) (v := none :: none :: w) h)
        | some t =>
          have hr := rotate r (u := [some d, none]) (v := some t :: w) h
          obtain ⟨l, hn, hl⟩ := parse r w [some d, none] t hr ⟨d, _, rfl⟩
          have hrot := hr.1
          obtain ⟨j, hj, _⟩ := hrot
          apply hm (l ++ [d]) (by simp) ((l.length : ℤ) + 1 + j)
          rw [ev_append, hl, show ev [some d, none] = block d * Z by
            simpa [show letter none = X from rfl] using block_eq d] at hj
          have hc : Commute Z (block d) := by
            have e := ze [some d, none]
            rw [show ev [some d, none] = block d * Z by
              simpa [show letter none = X from rfl] using block_eq d] at e
            exact mul_right_cancel (show Z * block d * Z = block d * Z * Z by
              rw [mul_assoc, e.eq])
          rw [← mul_assoc _ (block d), mul_assoc _ (Z ^ l.length), (hc.pow_left _).eq] at hj
          simpa [blocks, zpow_add, mul_assoc] using hj

lemma faithful (hz : ∀ k : ℤ, r (Z ^ k) = 1 → k = 0)
    (hm : ∀ l : List Bool, l ≠ [] → ∀ k : ℤ, r (blocks l * Z ^ k) ≠ 1) :
    Function.Injective r := by
  classical
  apply inject_of_kernel r
  intro g hg
  by_contra hn
  obtain ⟨w, k, rfl⟩ := rep g
  have ex : ∃ n, ∃ v : List S, v.length = n ∧ bad r v := ⟨_, w, rfl, k, hg, hn⟩
  obtain ⟨v, hv, hb⟩ := Nat.find_spec ex
  have h : shortest r v := ⟨hb, fun u hu => by rw [hv]; exact Nat.find_min' ex ⟨u, rfl, hu⟩⟩
  cases v with
  | nil =>
    obtain ⟨j, hj, hne⟩ := hb
    simp only [ev_nil, one_mul] at hj hne
    exact hne (by rw [hz j hj, zpow_zero])
  | cons s v =>
    cases s with
    | some d => exact startY r hz hm d v h
    | none =>
      cases v with
      | nil => exact periodic r hz _ hb
      | cons t v =>
        cases t with
        | none => exact noXX r h
        | some d => exact startY r hz hm d _ (rotate r (u := [none]) (v := some d :: v) h)

end
end Three


private def mon (p : ℕ) (i j : ℤ) : Laurent p := AddMonoidAlgebra.single (i,j) 1

lemma mon_mul (p : ℕ) (i j k l : ℤ) :
    mon p i j * mon p k l = mon p (i+k) (j+l) := by
  simp [mon, AddMonoidAlgebra.single_mul_single]

lemma mon_unit (p : ℕ) (i j : ℤ) : IsUnit (mon p i j) := by
  exact ⟨⟨mon p i j, mon p (-i) (-j), by rw [mon_mul, add_neg_cancel, add_neg_cancel]; rfl,
    by rw [mon_mul, neg_add_cancel, neg_add_cancel]; rfl⟩, rfl⟩

lemma mon_pow (p : ℕ) (i j : ℤ) (m : ℕ) :
    mon p i j ^ m = mon p (m*i) (m*j) := by
  induction m with
  | zero => simp only [Nat.cast_zero, zero_mul, pow_zero]; rfl
  | succ m ih => rw [pow_succ, ih, mon_mul]; simp [add_mul]

namespace Three

private def pairs : Fin 3 ≃ PairIndex 3 where
  toFun := ![⟨(0,1), by decide⟩, ⟨(0,2), by decide⟩, ⟨(1,2), by decide⟩]
  invFun s := if s.val.1 = 0 then (if s.val.2 = 1 then 0 else 1) else 2
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by
    rintro ⟨⟨i,j⟩,h⟩
    fin_cases i <;> fin_cases j <;> first | rfl | exact (False.elim (by revert h; decide))

private abbrev M (R : Type) := Matrix (Fin 3) (Fin 3) R
private def idx (p : ℕ) := Matrix.reindexRingEquiv (Laurent p) pairs.symm

section
variable {R : Type} [CommRing R]
private def A (q t : R) : M R := !![-(t*q^2), 0, q^2-q; 0, 0, q; 0, 1, 1-q]
private def B (q t : R) : M R := !![0, q, 0; 1, 1-q, 0; 0, -(q^2-q)*t, -(t*q^2)]
private def D (u v : R) : M R := !![1-u, 1, 0; u, 0, 0; u^2-u, 0, -(v*u^2)]
private def Half (q t : R) : M R :=
  !![0, -t*q^2*(q^2-q), -t*q^4; 0, -t*q^3, 0; -t*q^2, -t*q^2*(1-q), 0]

lemma aba (q t : R) : A q t * B q t * A q t = Half q t := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [A,B,Half, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

lemma bab (q t : R) : B q t * A q t * B q t = Half q t := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [A,B,Half, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

lemma full (q t : R) : Half q t * Half q t = (q^6*t^2) • (1 : M R) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Half, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

lemma detA (q t : R) : (A q t).det = t*q^3 := by
  simp [A, Matrix.det_fin_three]
  ring

lemma detB (q t : R) : (B q t).det = t*q^3 := by
  simp [B, Matrix.det_fin_three]
  ring
end

variable (p : ℕ)
private abbrev q := mon p 1 0
private abbrev t := mon p 0 1
private abbrev u := mon p (-1) 0
private abbrev v := mon p 0 (-1)

lemma matA : idx p (generatorMatrix (n := 3) p 0) = A (q p) (t p) := by
  apply Matrix.ext
  intro i j
  change generatorMatrix p (0 : Generator 3) (pairs i) (pairs j) = _
  fin_cases i <;> fin_cases j <;>
    norm_num [generatorMatrix, basisEntry, A, pairs, q, t, mon]

lemma matB : idx p (generatorMatrix (n := 3) p 1) = B (q p) (t p) := by
  apply Matrix.ext
  intro i j
  change generatorMatrix p (1 : Generator 3) (pairs i) (pairs j) = _
  fin_cases i <;> fin_cases j <;>
    norm_num [generatorMatrix, basisEntry, B, pairs, q, t, mon]
  ring

lemma invB : B (q p) (t p) * D (u p) (v p) = 1 := by
  have h : mon p 0 0 = 1 := rfl
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [B, D, Matrix.mul_apply, Fin.sum_univ_succ,
      q,t,u,v, pow_two, sub_mul, mul_sub, mon_mul, h]

lemma unitGen (i : Generator 3) : IsUnit (generatorMatrix p i) := by
  suffices hu : IsUnit (idx p (generatorMatrix p i)) by
    simpa using hu.map (idx p).symm
  rw [Matrix.isUnit_iff_isUnit_det]
  have h : IsUnit (t p * q p ^ 3) := (mon_unit p 0 1).mul ((mon_unit p 1 0).pow 3)
  fin_cases i
  · change IsUnit (idx p (generatorMatrix p (0 : Generator 3))).det
    rw [matA, detA]; exact h
  · change IsUnit (idx p (generatorMatrix p (1 : Generator 3))).det
    rw [matB, detB]; exact h

lemma exists_rep : ∃ ρ : G →* (Matrices 3 p)ˣ, Realizes ρ := by
  let f := fun i => (unitGen p i).unit
  have rel : ∀ w ∈ artinRelators 3, FreeGroup.lift f w = 1 := by
    rintro w ⟨i, j, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
    · omega
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
      have hi : i = 0 := Fin.ext (by change i.val = 0; omega)
      have hj : j = 1 := Fin.ext (by change j.val = 1; omega)
      subst i j
      apply Units.ext
      apply (idx p).injective
      simp only [Units.val_mul, f, IsUnit.unit_spec, map_mul, matA, matB, aba, bab]
  exact ⟨PresentedGroup.toGroup rel, fun i => by rw [gen, PresentedGroup.toGroup.of]; rfl⟩

variable {p} (ρ : G →* (Matrices 3 p)ˣ) (h : Realizes ρ)

private def mat (g : G) := idx p (ρ g).val
@[simp] lemma mat_mul (g f : G) : mat ρ (g*f) = mat ρ g * mat ρ f := by
  simp [mat]
include h

lemma matZ : mat ρ Z = mon p 6 2 • (1 : M (Laurent p)) := by
  have e : q p ^ 6 * t p ^ 2 = mon p 6 2 := by rw [q,t,mon_pow,mon_pow,mon_mul]; norm_num
  simp only [Z, X, mat_mul]
  simp only [mat, a, b, h _, matA, matB, aba, full, e]

lemma matD : mat ρ b⁻¹ = D (u p) (v p) := by
  have e : mat ρ b = B (q p) (t p) := by rw [mat,b,h,matB]
  have f : mat ρ b⁻¹ * mat ρ b = 1 := by rw [← mat_mul, inv_mul_cancel]; simp [mat]
  calc
    _ = mat ρ b⁻¹ * (mat ρ b * D (u p) (v p)) := by rw [e, invB, mul_one]
    _ = _ := by rw [← mul_assoc, f, one_mul]

lemma matZpow (k : ℤ) : mat ρ (Z ^ k) = mon p (6*k) (2*k) • (1 : M (Laurent p)) := by
  induction k using Int.induction_on with
  | zero => simp [mat, show mon p 0 0 = 1 from rfl]
  | succ i ih =>
    rw [zpow_add, zpow_one, mat_mul, ih, matZ ρ h, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, smul_smul, mon_mul]
    simp [mul_add]
  | pred i ih =>
    have e : mat ρ (Z ^ (-(i:ℤ)-1)) * mat ρ Z = mat ρ (Z ^ (-(i:ℤ))) := by
      rw [← mat_mul, zpow_sub_one, inv_mul_cancel_right]
    have f : mon p 6 2 * mon p (-6) (-2) = 1 := by rw [mon_mul]; norm_num; rfl
    rw [matZ ρ h, ih, Matrix.mul_smul, mul_one] at e
    calc
      _ = mon p (-6) (-2) • (mon p 6 2 • mat ρ (Z ^ (-(i:ℤ)-1))) := by
        rw [smul_smul, mul_comm, f, one_smul]
      _ = _ := by rw [e, smul_smul, mon_mul]; congr 2 <;> ring
end Three


namespace Three
variable {p : ℕ}
private def bounded (x : Laurent p) (m : ℤ) :=
  ∀ i j : ℤ, m < i - 3*j → x.coeff (i,j) = 0

private def leading (x : Laurent p) (m : ℤ) :=
  ∃ i j : ℤ, m = i - 3*j ∧ x.coeff (i,j) ≠ 0

-- For the last column, allow one extra weight in the first row.
-- At the next highest weight in row three there is a unique contributing
-- term. It comes from -q in A or from -t⁻¹q⁻² in D = B⁻¹.
private def good (N : M (Laurent p)) (m : ℤ) : Prop :=
  bounded (N 0 2) (m+1) ∧ bounded (N 1 2) m ∧ bounded (N 2 2) m ∧ leading (N 2 2) m

lemma shift (x : Laurent p) (a b i j : ℤ) :
    (mon p a b * x).coeff (i,j) = x.coeff (i-a,j-b) := by
  simp [mon, AddMonoidAlgebra.coeff_single_mul_apply, sub_eq_neg_add]

lemma raiseA {N : M (Laurent p)} {m : ℤ} (h : good N m) :
    good (A (q p) (t p) * N) (m+1) := by
  obtain ⟨hx, hy, hz, i, j, hm, hn⟩ := h
  simp [good, A, Matrix.mul_apply, Fin.sum_univ_succ, sub_mul, q, t, mon_pow, mon_mul]
  refine ⟨?_, ?_, ?_, i+1, j, by omega, ?_⟩
  · intro a b hab
    simp [shift, hx _ _ (by omega : m+1 < (a-2)-3*(b-1)),
      hz _ _ (by omega : m < (a-2)-3*b), hz _ _ (by omega : m < (a-1)-3*b)]
  · intro a b hab
    simp [shift, hz _ _ (by omega : m < (a-1)-3*b)]
  · intro a b hab
    simp [shift, hy _ _ (by omega : m < a-3*b) , hz _ _ (by omega : m < a-3*b),
      hz _ _ (by omega : m < (a-1)-3*b)]
  · simp [shift, hz _ _ (by omega : m < i+1-3*j), hy _ _ (by omega : m < i+1-3*j), hn]

lemma raiseD {N : M (Laurent p)} {m : ℤ} (h : good N m) :
    good (D (u p) (v p) * N) (m+1) := by
  obtain ⟨hx, hy, hz, i, j, hm, hn⟩ := h
  simp [good, D, Matrix.mul_apply, Fin.sum_univ_succ, sub_mul, u, v, mon_pow, mon_mul]
  refine ⟨?_, ?_, ?_, i-2, j-1, by omega, ?_⟩
  · intro a b hab
    simp [shift, hx _ _ (by omega : m+1 < a-3*b), hx _ _ (by omega : m+1 < a+1-3*b),
      hy _ _ (by omega : m < a-3*b)]
  · intro a b hab
    simp [shift, hx _ _ (by omega : m+1 < a+1-3*b)]
  · intro a b hab
    simp [shift, hx _ _ (by omega : m+1 < a+2-3*b), hx _ _ (by omega : m+1 < a+1-3*b),
      hz _ _ (by omega : m < a+2-3*(b+1))]
  · simp [shift, hx _ _ (by omega : m+1 < i-3*(j-1)),
      hx _ _ (by omega : m+1 < i-1-3*(j-1)), hn, show i-2+1 = i-1 by omega]

variable [Fact p.Prime] (ρ : G →* (Matrices 3 p)ˣ) (h : Realizes ρ)
include h
lemma detectZ (k : ℤ) (he : ρ (Z^k) = 1) : k = 0 := by
  have e := matZpow ρ h k
  rw [mat, he, Units.val_one, map_one] at e
  have f := congrArg (fun N : M (Laurent p) => (N 2 2).coeff (0,0)) e
  by_contra hn
  have hk : 2*k ≠ 0 := by omega
  simp [mon, Finsupp.single_apply, hk, AddMonoidAlgebra.one_def] at f
  exact f rfl

lemma growth (l : List Bool) (k : ℤ) : good (mat ρ (blocks l * Z^k)) l.length := by
  induction l with
  | nil =>
    rw [show blocks [] = 1 from rfl, one_mul, matZpow ρ h]
    refine ⟨?_, ?_, ?_, 6*k, 2*k, by simp; ring, ?_⟩
    · intro i j _; simp
    · intro i j _; simp
    · intro i j hij
      have hn : (6*k, 2*k) ≠ (i,j) := by
        intro e
        simp only [Prod.mk.injEq] at e
        simp at hij
        omega
      simp [mon, hn]
    · simp [mon]
  | cons d l ih =>
    rw [show blocks (d :: l) = block d * blocks l from rfl, mul_assoc,
      mat_mul, List.length_cons, Nat.cast_add, Nat.cast_one]
    cases d
    · rw [show block false = b⁻¹ from rfl, matD ρ h]
      exact raiseD ih
    · rw [show block true = a from rfl, show mat ρ a = A (q p) (t p) by rw [mat,a,h,matA]]
      exact raiseA ih

lemma inj : Function.Injective ρ := by
  apply faithful ρ (detectZ ρ h)
  intro l hl k he
  obtain ⟨i,j,hm,hn⟩ := (growth ρ h l k).2.2.2
  rw [mat, he, Units.val_one, map_one, Matrix.one_apply_eq] at hn
  have hpos := List.length_pos_of_ne_nil hl
  have hne : (0 : ℤ × ℤ) ≠ (i,j) := by
    change ((0,0) : ℤ × ℤ) ≠ _
    simp only [ne_eq, Prod.mk.injEq]
    omega
  exact hn (by rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    if_neg hne])
end Three


lemma one_strand (p : ℕ) : ∃ ρ : BraidGroup 1 →* (Matrices 1 p)ˣ, Realizes ρ ∧ Function.Injective ρ := by
  refine ⟨1, fun i => Fin.elim0 i, ?_⟩
  have h : ∀ x : BraidGroup 1, x = 1 :=
    letters (P := fun x => x = 1) rfl (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  exact fun x y _ => (h x).trans (h y).symm

namespace Two
private def pair : PairIndex 2 := ⟨(0,1), by decide⟩
lemma unique_pair (s : PairIndex 2) : s = pair := by
  rcases s with ⟨⟨i,j⟩,h⟩
  change i.val < j.val at h
  apply Subtype.ext
  change (i,j) = ((0,1) : Fin 2 × Fin 2)
  exact Prod.ext (Fin.ext (by change i.val = 0; omega)) (Fin.ext (by change j.val = 1; omega))

variable (p : ℕ)
lemma two_matrix (i : Generator 2) : generatorMatrix p i = (-mon p 2 1) • (1 : Matrices 2 p) := by
  apply Matrix.ext
  intro r s
  rw [unique_pair r, unique_pair s]
  fin_cases i
  have h : mon p 0 1 * mon p 1 0 ^ 2 = mon p 2 1 := by rw [mon_pow, mon_mul]; norm_num
  change -(mon p 0 1 * mon p 1 0 ^ 2) * (1 : Laurent p) = _
  rw [h, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]

lemma two_rep : ∃ ρ : BraidGroup 2 →* (Matrices 2 p)ˣ, Realizes ρ := by
  let C := fun i j : ℤ => (-mon p i j) • (1 : Matrices 2 p)
  have e (i j : ℤ) : C i j * C (-i) (-j) = 1 := by
    unfold C
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, neg_mul_neg, mon_mul,
      add_neg_cancel, add_neg_cancel, show mon p 0 0 = 1 from rfl, one_smul]
  let f : Generator 2 → (Matrices 2 p)ˣ := fun _ =>
    ⟨C 2 1, C (-2) (-1), e 2 1, by simpa using e (-2) (-1)⟩
  have hr : ∀ w ∈ artinRelators 2, FreeGroup.lift f w = 1 := by
    rintro w ⟨i, j, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> omega
  exact ⟨PresentedGroup.toGroup hr, fun i => by rw [gen, PresentedGroup.toGroup.of, two_matrix]⟩

lemma two_inj [Fact p.Prime] (ρ : BraidGroup 2 →* (Matrices 2 p)ˣ) (h : Realizes ρ) :
    Function.Injective ρ := by
  let a := gen (n := 2) 0
  have cy (g : BraidGroup 2) : ∃ k : ℤ, g = a ^ k := by
    apply letters (P := fun x => ∃ k : ℤ, x = a ^ k) _ _ _ g
    · exact ⟨0, by simp⟩
    · rintro i g ⟨k, rfl⟩
      fin_cases i
      exact ⟨1+k, by rw [zpow_add, zpow_one]; rfl⟩
    · rintro i g ⟨k, rfl⟩
      fin_cases i
      exact ⟨-1+k, by rw [zpow_add, zpow_neg_one]; rfl⟩
  have detect (m : ℕ) (he : ρ (a ^ m) = 1) : m = 0 := by
    have eq : (ρ (a ^ m)).val = (-mon p 2 1) ^ m • (1 : Matrices 2 p) := by
      rw [map_pow, Units.val_pow_eq_pow_val, show (ρ a).val = _ from h 0, two_matrix]
      clear he
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ih, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, pow_succ]
    rw [he, Units.val_one] at eq
    by_contra hn
    have eq' := congrArg (fun N : Matrices 2 p => N pair pair) eq
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at eq'
    have sq := congrArg (fun x : Laurent p => x^2) eq'
    rw [one_pow, ← pow_mul, mul_comm m 2, pow_mul, neg_sq, ← pow_mul, mon_pow] at sq
    rw [show (1 : Laurent p) = mon p 0 0 from rfl] at sq
    have c := congrArg (fun x : Laurent p => x.coeff (0,0)) sq
    simp [mon, hn] at c
  apply inject_of_kernel ρ
  intro g hg
  obtain ⟨k,rfl⟩ := cy g
  cases k with
  | ofNat m =>
    change ρ (a ^ (m:ℤ)) = 1 at hg
    rw [zpow_natCast] at hg
    rw [show Int.ofNat m = (m:ℤ) from rfl, detect m hg, Nat.cast_zero, zpow_zero]
  | negSucc m =>
    rw [zpow_negSucc, map_inv, inv_eq_one] at hg
    have := detect _ hg
    omega
end Two


namespace Cross
variable {n p : ℕ}

private def forgetQ (p : ℕ) : Laurent p →+* Laurent p :=
  AddMonoidAlgebra.mapDomainRingHom (ZMod p) ((0 : (ℤ × ℤ) →+ ℤ).prod (AddMonoidHom.snd ℤ ℤ))

lemma forget_mon (i j : ℤ) : forgetQ p (mon p i j) = mon p 0 j := by
  change AddMonoidAlgebra.mapDomain (fun x : ℤ × ℤ => (0,x.2)) (mon p i j) = _
  rw [mon, AddMonoidAlgebra.mapDomain_single]
  rfl

private abbrev state := (ℕ × ℕ) × ℤ
private abbrev token (n : ℕ) := Generator n × Bool

private def step (l : token n) (s : state) : state :=
  let i := l.1.val
  let f := Equiv.swap i (i+1)
  ((f s.1.1, f s.1.2), if min s.1.1 s.1.2 = i ∧ max s.1.1 s.1.2 = i+1 then
    if l.2 then s.2+1 else s.2-1 else s.2)

private def valid (n : ℕ) (s : state) : Prop :=
  s.1.1 < n ∧ s.1.2 < n ∧ s.1.1 ≠ s.1.2 ∧ (s.1.1 < s.1.2 ↔ s.2 % 2 = 0)

lemma step_valid (l : token n) (s : state) (hs : valid n s) : valid n (step l s) := by
  rcases l with ⟨i,d⟩
  rcases s with ⟨⟨j,k⟩,e⟩
  simp only [valid, step, Equiv.swap_apply_def] at hs ⊢
  have hi := i.isLt
  change i.val < n-1 at hi
  split_ifs <;> omega

lemma undo (i : Generator n) (s : state) : step (i,true) (step (i,false) s) = s := by
  rcases s with ⟨⟨j,k⟩,e⟩
  simp only [step, Equiv.swap_apply_self, Bool.false_eq_true, ↓reduceIte]
  congr 1
  simp only [Equiv.swap_apply_def]
  split_ifs <;> omega

private def E (p n i j : ℕ) : PairIndex n → Laurent p := basisEntry p i j

-- The antisymmetric sign records the sign of each crossing. The exponent
-- records the signed count even in characteristic two. The parity in
-- valid remembers the order of the two labels independently of the sign.
private def vector (p n : ℕ) (s : state) : PairIndex n → Laurent p :=
  mon p 0 s.2 • (E p n s.1.1 s.1.2 - E p n s.1.2 s.1.1)

lemma vanish (p n : ℕ) {i j : ℕ} (h : j ≤ i) : E p n i j = 0 := by
  funext r
  have hr := r.property
  simp only [E, basisEntry, Pi.zero_apply, if_neg (show ¬(r.val.1.val = i ∧ r.val.2.val = j) by omega)]

lemma ordered (p n i j : ℕ) (k : ℤ) (h : i < j) :
    vector p n ((i,j),k) = mon p 0 k • E p n i j := by
  simp only [vector, vanish p n h.le, sub_zero]

lemma reverse (p n i j : ℕ) (k : ℤ) :
    vector p n ((j,i),k) = -vector p n ((i,j),k) := by
  simp only [vector, ← smul_neg, neg_sub]

lemma column (M : Matrices n p) (i j : ℕ) (h : i < j) (hj : j < n) (r : PairIndex n) :
    (M *ᵥ E p n i j) r = M r ⟨(⟨i,by omega⟩,⟨j,hj⟩),h⟩ := by
  let s : PairIndex n := ⟨(⟨i,by omega⟩,⟨j,hj⟩), h⟩
  change (∑ x, M r x * basisEntry p i j x) = M r s
  rw [Finset.sum_eq_single s]
  · simp [basisEntry,s]
  · intro x _ hx
    have hn : ¬(x.val.1.val = i ∧ x.val.2.val = j) :=
      fun he => hx (Subtype.ext (Prod.ext (Fin.ext he.1) (Fin.ext he.2)))
    simp [basisEntry, hn]
  · simp

private def spec (p : ℕ) (i : Generator n) := (forgetQ p).mapMatrix (generatorMatrix p i)

lemma basis_map (p : ℕ) (a b : ℕ) (r : PairIndex n) :
    forgetQ p (basisEntry p a b r) = basisEntry p a b r := by
  unfold basisEntry
  split <;> simp

lemma spec_col (p : ℕ) (i : Generator n) (j k : ℕ) (h : j < k) (hk : k < n) :
    spec p i *ᵥ E p n j k =
      if i.val+1 = j then E p n i.val k
      else if i.val = j ∧ i.val+1 = k then -(mon p 0 1 • E p n j k)
      else if i.val = j then E p n (j+1) k
      else if i.val+1 = k then E p n j i.val
      else if i.val = k then E p n j (k+1)
      else E p n j k := by
  funext r
  rw [column _ _ _ h hk, spec, RingHom.mapMatrix_apply, Matrix.map_apply]
  have hq : forgetQ p (AddMonoidAlgebra.single (1,0) 1) = 1 := forget_mon 1 0
  have ht : forgetQ p (AddMonoidAlgebra.single (0,1) 1) = mon p 0 1 := forget_mon 0 1
  simp only [generatorMatrix]
  have hq2 : forgetQ p (AddMonoidAlgebra.single (2,0) 1) = 1 := forget_mon 2 0
  have ht2 : forgetQ p (AddMonoidAlgebra.single (2,1) 1) = mon p 0 1 := forget_mon 2 1
  split_ifs <;> simp [E, hq, ht, hq2, ht2, basis_map]

lemma spec_pos (p : ℕ) (i : Generator n) (j k : ℕ) (e : ℤ) (h : j < k) (hk : k < n) :
    spec p i *ᵥ vector p n ((j,k),e) = vector p n (step (i,true) ((j,k),e)) := by
  rw [ordered p n _ _ _ h, Matrix.mulVec_smul, spec_col p i _ _ h hk]
  simp only [step, min_eq_left h.le, max_eq_right h.le, Equiv.swap_apply_def, ↓reduceIte]
  by_cases hj : i.val+1 = j
  · subst j
    simp [show k ≠ i.val by omega, show k ≠ i.val+1 by omega, ordered p n i.val k e (by omega)]
  by_cases hj' : i.val = j
  · subst j
    by_cases hk' : i.val+1 = k
    · subst k
      simp [reverse p n (i.val) (i.val+1), ordered p n i.val (i.val+1) _ (by omega),
        smul_smul, mon_mul]
    · simp [Ne.symm hk', hk', show k ≠ i.val by omega,
        ordered p n (i.val+1) k e (by omega)]
  by_cases hk' : i.val+1 = k
  · subst k
    simp [hj, hj', Ne.symm hj, Ne.symm hj', ordered p n j i.val e (by omega)]
  by_cases hk'' : i.val = k
  · subst k
    simp [hj, hj', Ne.symm hj, Ne.symm hj', ordered p n j (i.val+1) e (by omega)]
  simp [hj, hj', hk', hk'', Ne.symm hj, Ne.symm hj', Ne.symm hk', Ne.symm hk'', ordered p n j k e h]

lemma spec_act (p : ℕ) (i : Generator n) (s : state) (hs : valid n s) :
    spec p i *ᵥ vector p n s = vector p n (step (i,true) s) := by
  rcases s with ⟨⟨j,k⟩,e⟩
  rcases lt_or_gt_of_ne (show j ≠ k from hs.2.2.1) with h | h
  · exact spec_pos p i j k e h hs.2.1
  rw [reverse p n k j, Matrix.mulVec_neg, spec_pos p i k j e h hs.1]
  simp only [step, min_comm k j, max_comm k j]
  exact (reverse _ _ _ _ _).symm



private def valLetter (l : token n) : BraidGroup n :=
  if l.2 then gen l.1 else (gen l.1)⁻¹
private def word (w : List (token n)) : BraidGroup n := (w.map valLetter).prod
lemma append (u v : List (token n)) : word (u ++ v) = word u * word v := by simp [word]

lemma words (g : BraidGroup n) : ∃ w : List (token n), word w = g := by
  apply letters (P := fun g => ∃ w : List (token n), word w = g) _ _ _ g
  · exact ⟨[],rfl⟩
  · rintro i g ⟨w,rfl⟩
    exact ⟨(i,true) :: w,rfl⟩
  · rintro i g ⟨w,rfl⟩
    exact ⟨(i,false) :: w,rfl⟩

variable (ρ : BraidGroup n →* (Matrices n p)ˣ) (h : Realizes ρ)

private def action (g : BraidGroup n) := (forgetQ p).mapMatrix (ρ g).val
lemma action_mul (x y : BraidGroup n) : action ρ (x*y) = action ρ x * action ρ y := by
  simp [action]
include h in
lemma letter_act (l : token n) (s : state) (hs : valid n s) :
    action ρ (valLetter l) *ᵥ vector p n s = vector p n (step l s) := by
  rcases l with ⟨i,d⟩
  have e : action ρ (gen i) = spec p i := by rw [action, h]; rfl
  cases d
  · change action ρ (gen i)⁻¹ *ᵥ vector p n s = _
    have hi : IsUnit (action ρ (gen i)) := (ρ (gen i)).isUnit.map (forgetQ p).mapMatrix
    apply Matrix.mulVec_injective_of_isUnit hi
    rw [Matrix.mulVec_mulVec, ← action_mul, mul_inv_cancel, e,
      spec_act p i _ (step_valid _ _ hs), undo]
    simp [action]
  · rw [show valLetter (i,true) = gen i from rfl, e]
    exact spec_act p i s hs

include h in
lemma trace_word (w : List (token n)) (s : state) (hs : valid n s) :
    valid n (w.foldr step s) ∧
    action ρ (word w) *ᵥ vector p n s = vector p n (w.foldr step s) := by
  induction w with
  | nil =>
    exact ⟨hs, by simp [word, action]⟩
  | cons l w ih =>
    refine ⟨step_valid l _ ih.1, ?_⟩
    rw [show word (l :: w) = valLetter l * word w from rfl, action_mul,
      ← Matrix.mulVec_mulVec, ih.2]
    exact letter_act ρ h l _ ih.1

lemma recover [Fact p.Prime] (i j : ℕ) (hij : i < j) (hj : j < n) (s : state) (hs : valid n s)
    (e : vector p n ((i,j),0) = vector p n s) : s = ((i,j),0) := by
  rcases s with ⟨⟨a,b⟩,k⟩
  let r : PairIndex n := ⟨(⟨i,by omega⟩, ⟨j,hj⟩),hij⟩
  have he := congrFun e r
  rw [ordered p n i j 0 hij] at he
  have eq : mon p 0 0 = mon p 0 k * (basisEntry p a b r - basisEntry p b a r) := by
    simpa only [vector, E, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
      show basisEntry p i j r = 1 by simp [r, basisEntry], mul_one] using he
  have hk : k = 0 := by
    by_contra hn
    have f := congrArg (fun x : Laurent p => x.coeff (0,0)) eq
    simp only [basisEntry, r] at f
    split_ifs at f <;> simp [mon, hn] at f
  subst k
  simp only [valid] at hs
  have hab : a < b := hs.2.2.2.mpr rfl
  rw [show mon p 0 0 = 1 from rfl, one_mul, basisEntry, basisEntry] at eq
  change 1 = (if i=a ∧ j=b then _ else _) - (if i=b ∧ j=a then _ else _) at eq
  have hx : i = a ∧ j = b := by
    by_contra hn
    rw [if_neg hn, if_neg (by omega), sub_zero] at eq
    exact one_ne_zero eq
  rw [hx.1,hx.2]

include h in
lemma pure [Fact p.Prime] (w : List (token n)) (hw : ρ (word w) = 1)
    (i j : ℕ) (hij : i < j) (hj : j < n) :
    w.foldr step ((i,j),0) = ((i,j),0) := by
  have hs : valid n ((i,j),0) := by simp [valid]; omega
  obtain ⟨hv,he⟩ := trace_word ρ h w _ hs
  apply recover (p := p) i j hij hj _ hv
  simpa [action,hw] using he

private def failure (w : List (token n)) : Prop := ρ (word w) = 1 ∧ word w ≠ 1

-- Every proper, nonempty contiguous factor is detected on a shortest counterexample.
lemma minimal (w : List (token n)) (hw : failure ρ w)
    (hm : ∀ v, failure ρ v → w.length ≤ v.length)
    (u v z : List (token n)) (he : w = u ++ v ++ z)
    (hv : v ≠ []) (hl : v.length < w.length) : ρ (word v) ≠ 1 := by
  intro h1
  have h2 : word v = 1 := by
    by_contra hn
    exact (Nat.not_le_of_lt hl) (hm v ⟨h1, hn⟩)
  have e : word w = word (u ++ z) := by rw [he, append, append, h2, mul_one, append]
  have hle := hm (u ++ z) (by unfold failure; rw [← e]; exact hw)
  rw [he, List.length_append, List.length_append, List.length_append] at hle
  have := List.length_pos_of_ne_nil hv
  omega

end Cross


/-- The remaining local matrix checks for four or more strands. -/
def H1 : Prop :=
  ∀ n p : ℕ, 4 ≤ n → p.Prime →
    (∀ i : Generator n, IsUnit (generatorMatrix p i).det) ∧
    (∀ i j : Generator n, i.val + 2 ≤ j.val →
      generatorMatrix p i * generatorMatrix p j = generatorMatrix p j * generatorMatrix p i) ∧
    (∀ i j : Generator n, i.val + 1 = j.val →
      generatorMatrix p i * generatorMatrix p j * generatorMatrix p i =
        generatorMatrix p j * generatorMatrix p i * generatorMatrix p j)

/-- Signed words are read from the right. Track the two labelled strands starting
at i and j and count their signed crossings. Only pure words with all these
counts zero and no proper nonempty matrix relation need to be tested. -/
def H2 : Prop :=
  ∀ n p : ℕ, 4 ≤ n → p.Prime →
    ∀ f : Generator n → (Matrices n p)ˣ, (∀ i, (f i).val = generatorMatrix p i) →
    let eval := fun u : List (Generator n × Bool) =>
      (u.map (fun x => if x.2 then f x.1 else (f x.1)⁻¹)).prod
    ∀ w : List (Generator n × Bool), w ≠ [] →
      (∀ i j : ℕ, i < j → j < n →
        w.foldr (fun x (s : (ℕ × ℕ) × ℤ) =>
          let a := x.1.val
          let τ := Equiv.swap a (a+1)
          ((τ s.1.1, τ s.1.2),
            if min s.1.1 s.1.2 = a ∧ max s.1.1 s.1.2 = a+1 then
              if x.2 then s.2+1 else s.2-1 else s.2)) ((i,j),0) = ((i,j),0)) →
      (∀ u v z : List (Generator n × Bool), w = u ++ v ++ z → v ≠ [] → v.length < w.length → eval v ≠ 1) →
      eval w = 1 →
      (w.map (fun x =>
        let g := PresentedGroup.of (rels := artinRelators n) x.1
        if x.2 then g else g⁻¹)).prod = 1

lemma build {n p : ℕ} (h1 : H1) (hn : 4 ≤ n) (hp : p.Prime) :
    ∃ ρ : BraidGroup n →* (Matrices n p)ˣ, Realizes ρ := by
  obtain ⟨hd,hc,hb⟩ := h1 n p hn hp
  let f := fun i : Generator n => ((Matrix.isUnit_iff_isUnit_det _).mpr (hd i)).unit
  have hr : ∀ w ∈ artinRelators n, FreeGroup.lift f w = 1 := by
    rintro w ⟨i,j,⟨h,rfl⟩ | ⟨h,rfl⟩⟩
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
      exact Units.ext (hc i j h)
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
      exact Units.ext (hb i j h)
  exact ⟨PresentedGroup.toGroup hr, fun i => by rw [gen, PresentedGroup.toGroup.of]; rfl⟩

open OMA.R_mo_429329_R2.Cross

lemma large {n p : ℕ} (h2 : H2) (hn : 4 ≤ n) (hp : p.Prime)
    (ρ : BraidGroup n →* (Matrices n p)ˣ) (h : Realizes ρ) : Function.Injective ρ := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let f := fun i => ρ (gen i)
  let ev := fun u : List (token n) => (u.map (fun x => if x.2 then f x.1 else (f x.1)⁻¹)).prod
  have he (w : List (token n)) : ev w = ρ (word w) := by
    induction w with
    | nil => simp [word,ev]
    | cons l w ih =>
      change (if l.2 then f l.1 else (f l.1)⁻¹) * ev w = ρ (valLetter l * word w)
      rw [map_mul, ih, valLetter, apply_ite ρ, map_inv]
  apply inject_of_kernel ρ
  intro g hg
  by_contra hne
  obtain ⟨u,rfl⟩ := words g
  have ex : ∃ k, ∃ w : List (token n), w.length = k ∧ failure ρ w :=
    ⟨_,u,rfl,hg,hne⟩
  obtain ⟨w,hw,hf⟩ := Nat.find_spec ex
  have hm (v) (hv : failure ρ v) : w.length ≤ v.length := by
    rw [hw]
    exact Nat.find_min' ex ⟨v,rfl,hv⟩
  apply hf.2
  apply h2 n p hn hp f h w
  · rintro rfl
    exact hf.2 rfl
  · exact Cross.pure ρ h w hf.1
  · intro a b c heq hb hl
    change ev b ≠ 1
    rw [he]
    exact minimal ρ w hf hm _ _ _ heq hb hl
  · exact (he w).trans hf.1

/-- The original conclusion through three strands, without either hypothesis. -/
theorem small (n p : ℕ) (hn : 0 < n) (hu : n ≤ 3) (hp : p.Prime) :
    ∃ ρ : BraidGroup n →* (Matrices n p)ˣ,
      (∀ i : Generator n,
        ↑(ρ (PresentedGroup.of (rels := artinRelators n) i)) = generatorMatrix p i) ∧
      Function.Injective ρ := by
  let : Fact p.Prime := ⟨hp⟩
  interval_cases n
  · exact one_strand p
  · obtain ⟨ρ,hρ⟩ := Two.two_rep p
    exact ⟨ρ,hρ,Two.two_inj p ρ hρ⟩
  · obtain ⟨ρ,hρ⟩ := Three.exists_rep p
    exact ⟨ρ,hρ,Three.inj ρ hρ⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_429329.main := by
  intro h1 h2 n p hn hp
  by_cases h : 4 ≤ n
  · obtain ⟨ρ,hρ⟩ := build h1 h hp
    exact ⟨ρ,hρ,large h2 h hp ρ hρ⟩
  exact small n p hn (by omega) hp

end
end OMA.R_mo_429329_R2
