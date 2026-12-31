import OMAReductions.R_wp_stable_field_conjecture_R2_H1_R1

-- Credit: @sashaMSU

namespace StableCoords
open Module
variable {K L ι : Type} [Field K] [Field L] [Algebra K L] [Fintype ι]

-- Coordinates of the unit and the structure constants for multiplication.
private abbrev Table (ι : Type) := ι ⊕ (ι × ι × ι)

private noncomputable def table (b : Basis ι K L) : Table ι → K :=
  Sum.elim (b.equivFun 1) (fun t => b.equivFun (b t.1 * b t.2.1) t.2.2)

private theorem coordsMul (b : Basis ι K L) (x y : L) (k : ι) :
    b.equivFun (x * y) k =
      ∑ i, ∑ j, b.equivFun x i * (b.equivFun y j * table b (.inr (i,j,k))) := by
  have prod : x * y = ∑ i, ∑ j, b.equivFun x i • (b.equivFun y j • (b i * b j)) := by
    calc
      _ = (∑ i, b.equivFun x i • b i) * (∑ j, b.equivFun y j • b j) := by
        rw [b.sum_equivFun, b.sum_equivFun]
      _ = _ := by
        rw [Finset.sum_mul]
        simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
        simp_rw [smul_comm (b.equivFun y _) (b.equivFun x _)]
  rw [prod]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, table,
    Sum.elim_inr]

open FirstOrder FirstOrder.Language

variable [FirstOrder.Ring.CompatibleRing K] [FirstOrder.Ring.CompatibleRing L]
variable {α δ : Type}

private theorem sumTerm {J : Type} (s : Finset J) (t : J → Language.ring.Term δ) :
    ∃ r : Language.ring.Term δ, ∀ z : δ → K,
      r.realize z = ∑ i ∈ s, (t i).realize z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun z => by simp⟩
  | @insert a s ha ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨t a + r, fun z => by simp [Finset.sum_insert ha, hr]⟩

private theorem translateTerm (b : Basis ι K L) (p : Table ι → δ) (u : α → ι → δ)
    (t : Language.ring.Term α) :
    ∃ r : ι → Language.ring.Term δ, ∀ (z : δ → K) (v : α → L),
      (∀ a, z (p a) = table b a) →
      (∀ a i, z (u a i) = b.equivFun (v a) i) →
      ∀ k, (r k).realize z = b.equivFun (t.realize v) k := by
  induction t with
  | var a => exact ⟨fun k => var (u a k), fun _ _ _ hv => hv a⟩
  | @func n f ts ih =>
    change ringFunc n at f
    cases f with
    | zero =>
      refine ⟨fun _ => 0, fun z v _ _ k => ?_⟩
      rw [Term.realize_func (L := Language.ring) v FirstOrder.Ring.zeroFunc ts, FirstOrder.Ring.CompatibleRing.funMap_zero]
      simp
    | one =>
      refine ⟨fun k => var (p (.inl k)), fun z v hp _ k => ?_⟩
      rw [Term.realize_func (L := Language.ring) v FirstOrder.Ring.oneFunc ts, FirstOrder.Ring.CompatibleRing.funMap_one]
      exact hp (.inl k)
    | neg =>
      obtain ⟨r, hr⟩ := ih 0
      refine ⟨fun k => -r k, fun z v hp hv k => ?_⟩
      rw [Term.realize_func (L := Language.ring) v FirstOrder.Ring.negFunc ts, FirstOrder.Ring.CompatibleRing.funMap_neg]
      simp [hr z v hp hv]
    | add =>
      obtain ⟨r, hr⟩ := ih 0
      obtain ⟨s, hs⟩ := ih 1
      refine ⟨fun k => r k + s k, fun z v hp hv k => ?_⟩
      rw [Term.realize_func (L := Language.ring) v FirstOrder.Ring.addFunc ts, FirstOrder.Ring.CompatibleRing.funMap_add]
      simp [hr z v hp hv, hs z v hp hv]
    | mul =>
      obtain ⟨r, hr⟩ := ih 0
      obtain ⟨s, hs⟩ := ih 1
      choose a ha using fun k i : ι => sumTerm (K := K) Finset.univ
        (fun j => r i * (s j * var (p (.inr (i,j,k)))))
      choose d hd using fun k => sumTerm (K := K) Finset.univ (a k)
      refine ⟨d, fun z v hp hv k => ?_⟩
      rw [Term.realize_func (L := Language.ring) v FirstOrder.Ring.mulFunc ts, FirstOrder.Ring.CompatibleRing.funMap_mul, coordsMul]
      simp only [hd, ha, FirstOrder.Ring.realize_mul, Term.realize_var, hr z v hp hv,
        hs z v hp hv, hp]

-- A bound variable is represented by a full tuple of coordinates.
-- Generalizing the target variable type lets each quantifier append a fresh tuple.
private theorem translateFormula (b : Basis ι K L) {n : ℕ}
    (φ : Language.ring.BoundedFormula α n) (p : Table ι → δ)
    (u : α → ι → δ) (w : Fin n → ι → δ) :
    ∃ ψ : Language.ring.Formula δ, ∀ (z : δ → K) (v : α → L) (x : Fin n → L),
      (∀ a, z (p a) = table b a) →
      (∀ a i, z (u a i) = b.equivFun (v a) i) →
      (∀ a i, z (w a i) = b.equivFun (x a) i) →
      (Formula.Realize ψ z ↔ φ.Realize v x) := by
  induction φ generalizing δ with
  | falsum => exact ⟨⊥, fun _ _ _ _ _ _ => Iff.rfl⟩
  | rel R _ => exact Empty.elim R
  | equal t s =>
    obtain ⟨r, hr⟩ := translateTerm b p (Sum.elim u w) t
    obtain ⟨q, hq⟩ := translateTerm b p (Sum.elim u w) s
    refine ⟨Formula.iInf (fun k => (r k).equal (q k)), fun z v x hp hu hw => ?_⟩
    have hz : ∀ a i, z (Sum.elim u w a i) = b.equivFun (Sum.elim v x a) i := by
      rintro (a|a)
      · exact hu a
      · exact hw a
    rw [Formula.realize_iInf]
    simp only [Formula.realize_equal, hr z _ hp hz, hq z _ hp hz]
    exact ⟨fun h => b.equivFun.injective (funext h),
      fun h k => congrArg (fun y => b.equivFun y k) h⟩
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨r, hr⟩ := ih₁ p u w
    obtain ⟨s, hs⟩ := ih₂ p u w
    exact ⟨r.imp s, fun z v x hp hu hw =>
      imp_congr (hr z v x hp hu hw) (hs z v x hp hu hw)⟩
  | @all n f ih =>
    let w' : Fin (n+1) → ι → δ ⊕ ι :=
      Fin.snoc (fun a i => Sum.inl (w a i)) (fun i => Sum.inr i)
    obtain ⟨r, hr⟩ := ih (fun a => Sum.inl (p a)) (fun a i => Sum.inl (u a i)) w'
    refine ⟨Formula.iAlls ι r, fun z v x hp hu hw => ?_⟩
    rw [Formula.realize_iAlls, BoundedFormula.realize_all]
    have step (y : L) : Formula.Realize r (Sum.elim z (b.equivFun y)) ↔
        f.Realize v (Fin.snoc x y) := by
      apply hr _ _ _ hp hu
      intro a
      cases a using Fin.lastCases with
      | last => simp [w']
      | cast a => simpa [w'] using hw a
    exact ⟨fun h y => (step y).mp (h _), fun h t => by
      obtain ⟨y, rfl⟩ := b.equivFun.surjective t
      exact (step y).mpr (h y)⟩

end StableCoords

open StableCoords FirstOrder FirstOrder.Language

theorem OMA.solution : OMA.R_wp_stable_field_conjecture_R2_H1_R1.H1 := by
  intro K L _ _ _ _ _ hK
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  let _ := FirstOrder.Ring.compatibleRingOfRing L
  intro n m φ
  let ι := Fin (Module.finrank K L)
  let b : Module.Basis ι K L := Module.finBasis K L
  -- Carry the structure constants in every left tuple.
  let A := Table ι ⊕ (Fin n × ι)
  let B := Fin m × ι
  let e := Fintype.equivFin A
  let d := Fintype.equivFin B
  let p : Table ι → Fin (Fintype.card A) ⊕ Fin (Fintype.card B) :=
    fun a => .inl (e (.inl a))
  let u : Fin n ⊕ Fin m → ι → Fin (Fintype.card A) ⊕ Fin (Fintype.card B) :=
    Sum.elim (fun a i => .inl (e (.inr (a,i)))) (fun a i => .inr (d (a,i)))
  obtain ⟨ψ, hψ⟩ := translateFormula b φ p u (fun a => Fin.elim0 a)
  obtain ⟨N, hN⟩ := hK _ _ ψ
  refine ⟨N, ?_⟩
  rintro ⟨x, y, hxy⟩
  let X (i : Fin N) := (Sum.elim (table b)
    (fun t : Fin n × ι => b.equivFun (x i t.1) t.2)) ∘ e.symm
  let Y (j : Fin N) := (fun t : Fin m × ι => b.equivFun (y j t.1) t.2) ∘ d.symm
  apply hN
  refine ⟨X, Y, fun i j => ?_⟩
  refine (hψ (Sum.elim (X i) (Y j)) (Sum.elim (x i) (y j)) default ?_ ?_ ?_).trans (hxy i j)
  · intro a
    simp [p, X]
  · rintro (a|a) k <;> simp [u, X, Y]
  · exact fun a => Fin.elim0 a
