import OMAStatements.S_mo_226580
import Mathlib.Algebra.Ring.Subsemiring.Basic
import Mathlib.Order.Basic
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Logic.Small.Set
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Order.ULift
import Mathlib.Algebra.Ring.ULift
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Ring
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Data.Fintype.Order

-- Reduction mo-226580.R1 of Does every model of $I\Delta_0$ has an end extension to a model of $I\Delta_0+\Omega_1$?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_226580_R1

open OMA.S_mo_226580

universe u v

/-
The first and third questions isolate two obstructions. The second asks for
one cutoff in an auxiliary model. Its map need only preserve order and
arithmetic. The finite sets in that question are externally finite, and
the membership test can use the entire bounded type and fixed parameters.

The witness hull argument is motivated by L. A. Kołodziejczyk,
End-extensions of models of weak arithmetic from complexity-theoretic
containments, arXiv:1411.6864, Theorem 2. We use a local search condition.
For iteration we follow the one-step idea in the board note by @alinamuliak.
Thanks also to @para1lel for pointing out the universe issue.
-/

-- Does the bounded diagram alone have a realization with total powers?
def H1 : Prop :=
  ∀ p : BoundedFormula 3, IsPowerFormula.{0} p →
    ∀ (A : Type) [CommSemiring A] [LinearOrder A], IsIDeltaZero A → ¬HasOmegaOne A p →
      ∃ (B : Type) (_ : CommSemiring B) (_ : LinearOrder B) (f : A →+* B),
        IsIDeltaZero B ∧ HasOmegaOne B p ∧
        ∀ n (q : BoundedFormula n) (a : Fin n → A), q.holds (f ∘ a) ↔ q.holds a

-- One cutoff containing a missing power. For each bounded query with the
-- new parameter c, a finite set of old candidates must hit a nonempty search.
-- The predicate P is fixed before the old input tuple and bound are chosen.
def H2 : Prop :=
  ∀ (p : BoundedFormula 3), IsPowerFormula.{0} p →
  ∀ (A B : Type) [CommSemiring A] [LinearOrder A] [CommSemiring B] [LinearOrder B]
    (f : A →+* B), IsIDeltaZero A → IsIDeltaZero B → HasOmegaOne B p →
    (∀ n (q : BoundedFormula n) (a : Fin n → A), q.holds (f ∘ a) ↔ q.holds a) →
    (∀ (n : ℕ) (q : BoundedFormula (n+2)) (a : Fin n → A) (d : A),
      (∀ x ≤ d, ∃ y : A, q.holds (Fin.snoc (Fin.snoc a x) y)) →
      ∃ b : A, ∀ x ≤ d, ∃ y ≤ b, q.holds (Fin.snoc (Fin.snoc a x) y)) →
    ∀ d : A, (∃ x y : A, x ≤ d ∧ y ≤ d ∧ 0 < x ∧ 0 < y ∧
      ¬∃ e b z : A, Graph p 2 e b ∧ b ≤ y ∧ y < 2*b ∧ Graph p x e z) →
    ∃ (C : Type) (_ : CommSemiring C) (_ : LinearOrder C) (u : A →+* C) (c : C),
    IsIDeltaZero C ∧ (∀ x y, u x < u y ↔ x < y) ∧
    (∀ x y : A, 0 < x → x ≤ d → 0 < y → y ≤ d →
      ∃ e ≤ c, ∃ b ≤ c, ∃ z ≤ c, Graph p 2 e b ∧ b ≤ u y ∧ u y < 2*b ∧ Graph p (u x) e z) ∧
    ∀ n (r : BoundedFormula (n+2)), ∃ (k : ℕ) (t : Fin k → A) (P : (BoundedFormula ((k+(n+1))+1) → Prop) → Prop),
      ∀ (a : Fin n → A) (b : A),
        let R := fun x => P (fun q => q.holds (Fin.snoc (Fin.append t (Fin.snoc a b)) x))
        let Q := fun z => r.holds (Fin.snoc (Fin.snoc (u ∘ a) c) z)
        {x | R x}.Finite ∧ ((∃ z < u b, Q z) → ∃ x, R x ∧ x < b ∧ Q (u x))

-- Bounded collection in a model with such a diagram and a missing power.
def H3 : Prop :=
  ∀ (p : BoundedFormula 3), IsPowerFormula.{0} p →
  ∀ (A B : Type) [CommSemiring A] [LinearOrder A] [CommSemiring B] [LinearOrder B]
    (f : A →+* B), IsIDeltaZero A → IsIDeltaZero B → HasOmegaOne B p →
    (∀ n (q : BoundedFormula n) (a : Fin n → A), q.holds (f ∘ a) ↔ q.holds a) →
    ¬HasOmegaOne A p → (∀ (n : ℕ) (q : BoundedFormula (n+2)) (a : Fin n → A) (d : A),
      (∀ x ≤ d, ∃ y : A, q.holds (Fin.snoc (Fin.snoc a x) y)) →
      ∃ b : A, ∀ x ≤ d, ∃ y ≤ b, q.holds (Fin.snoc (Fin.snoc a x) y))

section
variable {M : Type u} [CommSemiring M] [LinearOrder M]
  {N : Type v} [CommSemiring N] [LinearOrder N]

omit [LinearOrder M] [LinearOrder N] in
private theorem eval_map (f : M →+* N) {n : ℕ} (a : Fin n → M) (t : Term n) :
    t.eval (f ∘ a) = f (t.eval a) := by
  induction t with
  | var => rfl
  | zero => exact (map_zero f).symm
  | one => exact (map_one f).symm
  | add t u ht hu => simp only [Term.eval, ht, hu, map_add]
  | mul t u ht hu => simp only [Term.eval, ht, hu, map_mul]

omit [CommSemiring M] [LinearOrder M] [CommSemiring N] [LinearOrder N] in
private theorem snoc_map (f : M → N) {n : ℕ} (a : Fin n → M) (x : M) :
    Fin.snoc (f ∘ a) (f x) = f ∘ Fin.snoc a x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

private theorem holds_map (f : M →+* N) (ho : ∀ x y, f x < f y ↔ x < y)
    (hw : ∀ {n : ℕ} (q : BoundedFormula (n + 1)) (a : Fin n → M) (b : M),
      (∃ y ≤ f b, ¬q.holds (Fin.snoc (f ∘ a) y)) →
      ∃ x ≤ b, ¬q.holds (Fin.snoc (f ∘ a) (f x)))
    {n : ℕ} (q : BoundedFormula n) (a : Fin n → M) :
    q.holds (f ∘ a) ↔ q.holds a := by
  have inj : Function.Injective f := (show StrictMono f from fun {x y} => (ho x y).mpr).injective
  have le (x y : M) : f x ≤ f y ↔ x ≤ y := by
    rw [← not_lt, ho, not_lt]
  induction q with
  | eq s t => simp only [BoundedFormula.holds, eval_map, inj.eq_iff]
  | le s t => simp only [BoundedFormula.holds, eval_map, le]
  | neg q ih => simp only [BoundedFormula.holds, ih]
  | and p q hp hq => simp only [BoundedFormula.holds, hp, hq]
  | allLe t p ih =>
    simp only [BoundedFormula.holds, eval_map]
    constructor
    · intro h x hx
      apply (ih (Fin.snoc a x)).mp
      rw [← snoc_map]
      exact h (f x) ((le _ _).mpr hx)
    · intro h y hy
      by_contra hn
      obtain ⟨x,hx,hbad⟩ := hw p a (t.eval a) ⟨y,hy,hn⟩
      rw [snoc_map] at hbad
      exact hbad ((ih _).mpr (h x hx))

private theorem graph_map (f : M →+* N)
    (h : ∀ {n : ℕ} (q : BoundedFormula n) (a : Fin n → M),
      q.holds (f ∘ a) ↔ q.holds a) (p : BoundedFormula 3) (x y z : M) :
    Graph p (f x) (f y) (f z) ↔ Graph p x y z := by
  unfold Graph
  rw [← h p (Fin.cons x (Fin.cons y (Fin.cons z Fin.elim0)))]
  apply iff_of_eq
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  refine Fin.cases ?_ (fun k => ?_) j
  · simp
  refine Fin.cases ?_ (fun l => Fin.elim0 l) k
  · rfl

omit [LinearOrder M] in
private theorem term_pull {n k : ℕ} (t : Term n) (g : Fin n → Term k) :
    ∃ s : Term k, ∀ a : Fin k → M, s.eval a = t.eval (fun i => (g i).eval a) := by
  induction t with
  | var i => exact ⟨g i, fun _ => rfl⟩
  | zero => exact ⟨.zero, fun _ => rfl⟩
  | one => exact ⟨.one, fun _ => rfl⟩
  | add x y hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    exact ⟨.add u v, fun a => congrArg₂ (· + ·) (hu a) (hv a)⟩
  | mul x y hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    exact ⟨.mul u v, fun a => congrArg₂ (· * ·) (hu a) (hv a)⟩

private theorem formula_pull {n k : ℕ} (q : BoundedFormula n) (g : Fin n → Term k) :
    ∃ r : BoundedFormula k, ∀ a : Fin k → M, r.holds a ↔ q.holds (fun i => (g i).eval a) := by
  induction q generalizing k with
  | eq x y =>
    obtain ⟨u,hu⟩ := term_pull (M := M) x g
    obtain ⟨v,hv⟩ := term_pull (M := M) y g
    exact ⟨.eq u v, fun a => by simp only [BoundedFormula.holds, hu, hv]⟩
  | le x y =>
    obtain ⟨u,hu⟩ := term_pull (M := M) x g
    obtain ⟨v,hv⟩ := term_pull (M := M) y g
    exact ⟨.le u v, fun a => by simp only [BoundedFormula.holds, hu, hv]⟩
  | neg q ih =>
    obtain ⟨r,hr⟩ := ih g
    exact ⟨.neg r, fun a => not_congr (hr a)⟩
  | and p q hp hq =>
    obtain ⟨r,hr⟩ := hp g
    obtain ⟨s,hs⟩ := hq g
    exact ⟨.and r s, fun a => and_congr (hr a) (hs a)⟩
  | @allLe n t p ih =>
    obtain ⟨b,hb⟩ := term_pull (M := M) t g
    have lift (i : Fin n) := term_pull (M := M) (g i) (fun j => Term.var (Fin.castSucc j))
    choose g' hg' using lift
    obtain ⟨r,hr⟩ := ih (k := k+1) (Fin.snoc g' (Term.var (Fin.last k)))
    refine ⟨.allLe b r, fun a => ?_⟩
    simp only [BoundedFormula.holds, hb]
    apply forall_congr'
    intro x
    apply forall_congr'
    intro _
    rw [hr]
    apply iff_of_eq
    congr 1
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Term.eval]
    · simp [hg', Term.eval]

private theorem find_step (hM : IsIDeltaZero M) {n : ℕ} (q : BoundedFormula (n + 1))
    (a : Fin n → M) (b : M) (hz : q.holds (Fin.snoc a 0))
    (hb : ¬q.holds (Fin.snoc a b)) :
    ∃ y < b, q.holds (Fin.snoc a y) ∧ ¬q.holds (Fin.snoc a (y+1)) := by
  classical
  by_contra hn
  have step (y : M) (hy : y < b) (hp : q.holds (Fin.snoc a y)) :
      q.holds (Fin.snoc a (y + 1)) := by
    by_contra h
    exact hn ⟨y, hy, hp, h⟩
  let g : Fin (n+1) → Term (n+2) := Fin.snoc (fun i : Fin n => Term.var i.castSucc.castSucc)
      (Term.var (Fin.last (n+1)))
  obtain ⟨r,hr⟩ := formula_pull (M := M) q g
  let u : BoundedFormula (n+2) := .neg (.and
    (.le (.var (Fin.last (n+1))) (.var (Fin.last n).castSucc)) (.neg r))
  have hu (y : M) : u.holds (Fin.snoc (Fin.snoc a b) y) ↔
      (y ≤ b → q.holds (Fin.snoc a y)) := by
    have hg : (fun i => (g i).eval (Fin.snoc (Fin.snoc a b) y)) = Fin.snoc a y := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [g, Term.eval]
    simp [u, BoundedFormula.holds, Term.eval, hr, hg]
  apply hb
  apply (hu b).mp _ le_rfl
  refine hM.2.2.2 (n+1) u (Fin.snoc a b) ((hu 0).mpr (fun _ => hz)) ?_ b
  intro y ih
  apply (hu _).mpr
  intro hy
  have lt : y < b := lt_of_lt_of_le ((hM.2.2.1 y (y+1)).mpr ⟨0, by rw [add_zero]⟩) hy
  exact step y lt ((hu y).mp ih lt.le)

private theorem transfer_I (hN : IsIDeltaZero N) (f : M →+* N)
    (ho : ∀ x y, f x < f y ↔ x < y)
    (hd : ∀ x y : M, f x < f y → ∃ z : M, f x + f z + 1 = f y)
    (hw : ∀ {n : ℕ} (q : BoundedFormula (n + 1)) (a : Fin n → M) (b : M),
      (∃ y ≤ f b, ¬q.holds (Fin.snoc (f ∘ a) y)) →
      ∃ x ≤ b, ¬q.holds (Fin.snoc (f ∘ a) (f x)))
    (hs : ∀ {n : ℕ} (q : BoundedFormula (n + 1)) (a : Fin n → M) (b : M),
      (∃ y < f b, q.holds (Fin.snoc (f ∘ a) y) ∧ ¬q.holds (Fin.snoc (f ∘ a) (y+1))) →
      ∃ x : M, q.holds (Fin.snoc (f ∘ a) (f x)) ∧ ¬q.holds (Fin.snoc (f ∘ a) (f x+1))) :
    IsIDeltaZero M := by
  have inj : Function.Injective f := (show StrictMono f from fun {x y} => (ho x y).mpr).injective
  refine ⟨(ho _ _).mp (by rw [map_zero, map_one]; exact hN.1), ?_, ?_, ?_⟩
  · intro x
    rw [← not_lt, ← ho, map_zero, not_lt]
    exact hN.2.1 _
  · intro x y
    rw [← ho]
    constructor
    · intro h
      obtain ⟨z,hz⟩ := hd x y h
      exact ⟨z, inj (by rw [map_add, map_one, map_add, hz])⟩
    · rintro ⟨z, rfl⟩
      exact (hN.2.2.1 _ _).mpr ⟨f z, by rw [map_add, map_add, map_one]⟩
  · intro n q a h0 hstep b
    have he (x : M) : q.holds (Fin.snoc (f ∘ a) (f x)) ↔ q.holds (Fin.snoc a x) := by
      rw [snoc_map]
      exact holds_map f ho hw _ _
    by_contra hb
    have hz := (he 0).mpr h0
    rw [map_zero] at hz
    obtain ⟨x,hx,hxs⟩ := hs q a b (find_step hN q (f ∘ a) (f b) hz (mt (he b).mp hb))
    apply hxs
    rw [← map_one f, ← map_add]
    exact (he _).mpr (hstep x ((he _).mp hx))

omit [CommSemiring M] [LinearOrder M] in
private theorem small_closed {ι : Type} (k : ι → ℕ) (F : ∀ i, (Fin (k i) → M) → M)
    (S : Set M) [Small.{0} S] :
    ∃ T : Set M, Small.{0} T ∧ S ⊆ T ∧
      ∀ i a, (∀ j, a j ∈ T) → F i a ∈ T := by
  classical
  let T : ℕ → Set M := Nat.rec S (fun _ s =>
    s ∪ ⋃ i, Set.range (fun a : Fin (k i) → s => F i (fun j => (a j).val)))
  have hT (n : ℕ) : Small.{0} ↥(T n) := by
    induction n with
    | zero => exact inferInstanceAs (Small.{0} S)
    | succ n ih =>
      change Small.{0} ↥(T n ∪ ⋃ i, Set.range (fun a : Fin (k i) → T n => F i (fun j => (a j).val)))
      refine @small_union _ _ _ ih ?_
      refine @small_iUnion _ _ _ _ ?_
      intro i
      refine @small_range _ _ _ ?_
      exact small_map ((Equiv.refl (Fin (k i))).arrowCongr (@equivShrink.{0} _ ih))
  have mono : Monotone T := monotone_nat_of_le_succ (fun _ _ h => Or.inl h)
  refine ⟨⋃ n, T n, ?_, fun x hx => Set.mem_iUnion.mpr ⟨0,hx⟩, ?_⟩
  · exact @small_iUnion _ _ _ T hT
  intro i a ha
  choose m hm using fun j => Set.mem_iUnion.mp (ha j)
  let n := Finset.univ.sup m
  have hn (j) : a j ∈ T n := mono (Finset.le_sup (f := m) (Finset.mem_univ j)) (hm j)
  apply Set.mem_iUnion.mpr
  refine ⟨n+1, Or.inr (Set.mem_iUnion.mpr ⟨i,?_⟩)⟩
  exact ⟨fun j => ⟨a j, hn j⟩, rfl⟩

private theorem holds_e (e : M ≃+* N) (ho : ∀ x y, e x < e y ↔ x < y) :
    ∀ {n : ℕ} (q : BoundedFormula n) (a : Fin n → M), q.holds (e ∘ a) ↔ q.holds a := by
  apply holds_map e.toRingHom ho
  rintro n q a b ⟨y,hy,hq⟩
  obtain ⟨x, rfl⟩ := e.surjective y
  exact ⟨x, (not_lt.mp fun h => hy.not_gt ((ho _ _).mpr h)), hq⟩

private theorem I_e (hN : IsIDeltaZero N) (e : M ≃+* N) (ho : ∀ x y, e x < e y ↔ x < y) :
    IsIDeltaZero M := by
  apply transfer_I hN e.toRingHom ho
  · intro x y h
    obtain ⟨z,hz⟩ := (hN.2.2.1 _ _).mp h
    obtain ⟨w, rfl⟩ := e.surjective z
    exact ⟨w,hz⟩
  · rintro n q a b ⟨y,hy,hq⟩
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨x, (not_lt.mp fun h => hy.not_gt ((ho _ _).mpr h)), hq⟩
  · rintro n q a b ⟨y,_,hq⟩
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨x,hq⟩

private theorem power_small (p : BoundedFormula 3) (hp : IsPowerFormula.{u} p) :
    IsPowerFormula.{0} p := by
  intro A _ _ hA
  let e : A ≃+* ULift.{u} A := ULift.ringEquiv.symm
  have ho (x y : A) : e x < e y ↔ x < y := Iff.rfl
  have h := hp (ULift.{u} A) (I_e hA e.symm (fun _ _ => Iff.rfl))
  have he (x y z : A) := graph_map e.toRingHom (holds_e e ho) p x y z
  change ∀ x y z : A, Graph p (e x) (e y) (e z) ↔ Graph p x y z at he
  constructor
  · intro x z
    rw [← he, map_zero, h.1, ← map_one e, e.injective.eq_iff]
  · intro x y z
    rw [← he, map_add, map_one, h.2]
    constructor
    · rintro ⟨w,hw,hwz⟩
      obtain ⟨v,rfl⟩ := e.surjective w
      exact ⟨v, (he _ _ _).mp hw, e.injective (by rw [map_mul, hwz])⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨e w, (he _ _ _).mpr hw, map_mul _ _ _⟩

private theorem small_sub (hM : IsIDeltaZero M) (S : Set M) [Small.{0} S]
    {ι : Type} (l : ι → ℕ) (F : ∀ i, (Fin (l i) → M) → M) :
    ∃ T : Subsemiring M, Small.{0} ↥T ∧ S ⊆ T ∧
      (∀ i a, (∀ j, a j ∈ T) → F i a ∈ T) ∧ IsIDeltaZero T ∧
        ∀ {n : ℕ} (q : BoundedFormula n) (a : Fin n → T), q.holds (T.subtype ∘ a) ↔ q.holds a := by
  classical
  let d (x y : M) := Classical.epsilon fun z => x + z + 1 = y
  let r {n} (q : BoundedFormula (n + 1)) (a : Fin n → M) (b : M) :=
    Classical.epsilon fun x => x ≤ b ∧ ¬q.holds (Fin.snoc a x)
  let s {n} (q : BoundedFormula (n + 1)) (a : Fin n → M) (b : M) :=
    Classical.epsilon fun x => x < b ∧ q.holds (Fin.snoc a x) ∧ ¬q.holds (Fin.snoc a (x+1))
  let J := ι ⊕ Fin 3 ⊕ (Σ n : ℕ, Bool × BoundedFormula (n + 1))
  let k : J → ℕ := Sum.elim l (Sum.elim (fun _ => 2) (fun t => t.1 + 1))
  let op : Fin 3 → M → M → M := ![(· + ·), (· * ·), d]
  let W : ∀ i : J, (Fin (k i) → M) → M := fun i => by
    rcases i with i | (j | ⟨n,c,q⟩)
    · exact F i
    · change (Fin 2 → M) → M
      exact fun v => op j (v 0) (v 1)
    · change (Fin (n+1) → M) → M
      exact fun v => (if c then s q else r q) (Fin.init v) (v (Fin.last n))
  obtain ⟨U,hs,hsu,hw⟩ := small_closed k W (S ∪ {0,1})
  have opmem (j : Fin 3) (x y : M) (hx : x ∈ U) (hy : y ∈ U) : op j x y ∈ U := by
    apply hw (.inr (.inl j)) ![x,y]
    change ∀ t : Fin 2, ![x,y] t ∈ U
    intro t
    refine Fin.cases hx (fun i => ?_) t
    exact Fin.cases hy (fun l => Fin.elim0 l) i
  let T : Subsemiring M :=
    { carrier := U
      zero_mem' := hsu (by simp)
      one_mem' := hsu (by simp)
      add_mem' := opmem 0 _ _
      mul_mem' := opmem 1 _ _ }
  have mem (c : Bool) {n : ℕ} (q : BoundedFormula (n+1)) (a : Fin n → T) (b : T) :
      (if c then s q else r q) (T.subtype ∘ a) b ∈ U := by
    have h := hw (.inr (.inr ⟨n,c,q⟩)) ((Fin.snoc (T.subtype ∘ a) b.val : Fin (n+1) → M))
    change (∀ j : Fin (n+1), (Fin.snoc (T.subtype ∘ a) b.val : Fin (n+1) → M) j ∈ U) →
      (if c then s q else r q) (Fin.init ((Fin.snoc (T.subtype ∘ a) b.val : Fin (n+1) → M)))
        ((Fin.snoc (T.subtype ∘ a) b.val : Fin (n+1) → M) (Fin.last n)) ∈ U at h
    rw [Fin.init_snoc, Fin.snoc_last] at h
    apply h
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]
      exact b.property
    · rw [Fin.snoc_castSucc]
      exact (a j).property
  have ho (x y : T) : T.subtype x < T.subtype y ↔ x < y := Iff.rfl
  have cw {n : ℕ} (q : BoundedFormula (n+1)) (a : Fin n → T) (b : T)
      (h : ∃ y ≤ T.subtype b, ¬q.holds (Fin.snoc (T.subtype ∘ a) y)) :
      ∃ x ≤ b, ¬q.holds (Fin.snoc (T.subtype ∘ a) (T.subtype x)) :=
    ⟨⟨r q (T.subtype ∘ a) b,mem false q a b⟩,Classical.epsilon_spec h⟩
  refine ⟨T, hs, fun _ hx => hsu (Or.inl hx), fun i => hw (.inl i), ?_, holds_map T.subtype ho cw⟩
  apply transfer_I hM T.subtype ho _ cw
  · intro n q a b h
    exact ⟨⟨s q (T.subtype ∘ a) b,mem true q a b⟩,(Classical.epsilon_spec h).2⟩
  · intro x y h
    exact ⟨⟨d x y,opmem 2 _ _ x.property y.property⟩,Classical.epsilon_spec ((hM.2.2.1 _ _).mp h)⟩

open Filter
section Ultra

variable {I : Type u} (U : Ultrafilter I) {B : Type} [CommSemiring B] [LinearOrder B]

omit [LinearOrder B] in
private theorem eval_ul {n} (t : Term n) (a : Fin n → I → B) :
    t.eval (fun j => (a j : Germ (U : Filter I) B)) =
      ((fun i => t.eval (fun j => a j i)) : I → B) := by
  induction t with
  | var => rfl
  | zero => rfl
  | one => rfl
  | add s t hs ht => rw [Term.eval,hs,ht]; rfl
  | mul s t hs ht => rw [Term.eval,hs,ht]; rfl

omit [CommSemiring B] [LinearOrder B] in
private theorem snoc_ul {n} (a : Fin n → I → B) (x : I → B) :
    (fun j => ((Fin.snoc a x : Fin (n+1) → I → B) j : Germ (U : Filter I) B)) =
      Fin.snoc (fun j => (a j : Germ (U : Filter I) B)) (x : Germ (U : Filter I) B) :=
  (snoc_map (fun y : I → B => (y : Germ (U : Filter I) B)) a x).symm

private theorem holds_ul {n} (q : BoundedFormula n) (a : Fin n → I → B) :
    q.holds (fun j => (a j : Germ (U : Filter I) B)) ↔
      ∀ᶠ i in (U : Filter I), q.holds (fun j => a j i) := by
  classical
  induction q with
  | eq t s =>
    simp only [BoundedFormula.holds, eval_ul, Germ.coe_eq]
    rfl
  | le t s =>
    simp only [BoundedFormula.holds, eval_ul, Germ.coe_le]
    rfl
  | neg q ih =>
    simp only [BoundedFormula.holds, ih, Ultrafilter.eventually_not]
  | and p q hp hq =>
    simp only [BoundedFormula.holds, hp, hq, eventually_and]
  | @allLe n t p ih =>
    have hp (x : I → B) :
        p.holds (Fin.snoc (fun j => (a j : Germ (U : Filter I) B)) (x : Germ (U : Filter I) B)) ↔
        ∀ᶠ i in (U : Filter I), p.holds (Fin.snoc (fun j => a j i) (x i)) := by
      rw [← snoc_ul, ih]
      apply Filter.eventually_congr
      filter_upwards with i
      have hi := snoc_map (fun y : I → B => y i) a x
      exact iff_of_eq (congrArg p.holds hi.symm)
    simp only [BoundedFormula.holds, eval_ul]
    constructor
    · intro h
      by_contra hn
      rw [← Ultrafilter.eventually_not] at hn
      let x := fun i => Classical.epsilon (fun y : B => y ≤ t.eval (fun j => a j i) ∧
          ¬p.holds (Fin.snoc (fun j => a j i) y))
      have hx : ∀ᶠ i in (U : Filter I), x i ≤ t.eval (fun j => a j i) ∧
          ¬p.holds (Fin.snoc (fun j => a j i) (x i)) := by
        filter_upwards [hn] with i hi
        push Not at hi
        exact Classical.epsilon_spec hi
      rw [eventually_and, Ultrafilter.eventually_not] at hx
      exact hx.2 ((hp x).mp (h _ (Germ.coe_le.mpr hx.1)))
    · intro h y
      refine Germ.inductionOn y (fun x hx => (hp x).mpr ?_)
      filter_upwards [h, Germ.coe_le.mp hx] with i hi hi'
      exact hi _ hi'

omit [CommSemiring B] [LinearOrder B] in
private theorem repr_ul (y : Germ (U : Filter I) B) : ∃ x : I → B, (x : Germ (U : Filter I) B) = y :=
  Germ.inductionOn y fun x => ⟨x,rfl⟩

private theorem I_ul (hB : IsIDeltaZero B) : IsIDeltaZero (Germ (U : Filter I) B) := by
  classical
  let D := Germ (U : Filter I) B
  refine ⟨?_,?_,?_,?_⟩
  · exact (Germ.coe_lt (φ := U) (f := fun _ => (0 : B)) (g := fun _ => (1 : B))).mpr
      (Eventually.of_forall fun _ => hB.1)
  · intro x
    obtain ⟨v,rfl⟩ := repr_ul U x
    exact (Germ.coe_le (f := fun _ => (0 : B)) (g := v)).mpr (Eventually.of_forall fun i => hB.2.1 _)
  · intro x y
    obtain ⟨a,rfl⟩ := repr_ul U x
    obtain ⟨b,rfl⟩ := repr_ul U y
    rw [Germ.coe_lt]
    constructor
    · intro h
      let z (i : I) := Classical.epsilon fun w => a i + w + 1 = b i
      refine ⟨(z : D), (Germ.coe_eq (f := fun i => a i + z i + 1) (g := b)).mpr ?_⟩
      filter_upwards [h] with i hi
      exact Classical.epsilon_spec ((hB.2.2.1 _ _).mp hi)
    · rintro ⟨z,hz⟩
      obtain ⟨c,rfl⟩ := repr_ul U z
      have h := (Germ.coe_eq (l := (U : Filter I)) (f := fun i => a i + c i + 1) (g := b)).mp hz
      filter_upwards [h] with i hi
      exact (hB.2.2.1 _ _).mpr ⟨c i,hi⟩
  · intro n q a h0 hs x
    choose b hb using fun j => repr_ul U (a j)
    have ha : a = fun j => (b j : D) := (funext hb).symm
    rw [ha] at h0 hs ⊢
    obtain ⟨c,rfl⟩ := repr_ul U x
    have hq (t : I → B) :
        q.holds (Fin.snoc (fun j => (b j : D)) (t : D)) ↔
        ∀ᶠ i in (U : Filter I), q.holds (Fin.snoc (fun j => b j i) (t i)) := by
      rw [← snoc_ul, holds_ul]
      apply Filter.eventually_congr
      filter_upwards with i
      exact iff_of_eq (congrArg q.holds (snoc_map (fun y : I → B => y i) b t).symm)
    rw [hq]
    by_contra hn
    rw [← Ultrafilter.eventually_not] at hn
    let y (i : I) := Classical.epsilon fun z => z < c i ∧
      q.holds (Fin.snoc (fun j => b j i) z) ∧ ¬q.holds (Fin.snoc (fun j => b j i) (z+1))
    have hy : ∀ᶠ i in (U : Filter I), q.holds (Fin.snoc (fun j => b j i) (y i)) ∧
        ¬q.holds (Fin.snoc (fun j => b j i) (y i+1)) := by
      filter_upwards [hn,(hq (fun _ => 0)).mp h0] with i hi hi0
      exact (Classical.epsilon_spec (find_step hB q (fun j => b j i) (c i) hi0 hi)).2
    rw [eventually_and, Ultrafilter.eventually_not] at hy
    exact hy.2 ((hq (fun i => y i + 1)).mp (hs _ ((hq y).mpr hy.1)))

private theorem map_three {C D : Type*} (f : C → D) (x y z : C) :
    (fun j => f ((Fin.cons x (Fin.cons y (Fin.cons z Fin.elim0)) : Fin 3 → C) j)) =
      Fin.cons (f x) (Fin.cons (f y) (Fin.cons (f z) Fin.elim0)) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  refine Fin.cases rfl (fun k => ?_) j
  exact Fin.cases rfl (fun l => Fin.elim0 l) k

private theorem graph_ul (p : BoundedFormula 3) (x y z : I → B) :
    Graph p (x : Germ (U : Filter I) B) (y : Germ (U : Filter I) B) (z : Germ (U : Filter I) B) ↔
    ∀ᶠ i in (U : Filter I), Graph p (x i) (y i) (z i) := by
  unfold Graph
  rw [← map_three (fun v : I → B => (v : Germ (U : Filter I) B)) x y z, holds_ul]
  apply Filter.eventually_congr
  filter_upwards with i
  exact iff_of_eq (congrArg p.holds (map_three (fun v : I → B => v i) x y z))

end Ultra

-- Close a small submodel under representatives of every prescribed tuple
-- pattern, keeping any already named coordinates fixed. Use finite subsets
-- of the original model to index the approximating maps.
private theorem approximate (s₀ : Finset M) (hM : IsIDeltaZero M) {K : ℕ → Type} (col : ∀ n, (Fin n → M) → K n) :
    ∃ (A : Type) (_ : CommSemiring A) (_ : LinearOrder A) (e : A →+* M)
      (U : Ultrafilter (Finset M)) (g : M → Finset M → A),
      IsIDeltaZero A ∧ (∀ x ∈ s₀, ∃ a, e a = x) ∧ (∀ x y, e x < e y ↔ x < y) ∧
      (∀ n (q : BoundedFormula n) (a : Fin n → A), q.holds (e ∘ a) ↔ q.holds a) ∧
      (∀ x, ∀ᶠ i in (U : Filter (Finset M)), g (e x) i = x) ∧
      ∀ n (a : Fin n → M), ∀ᶠ i in (U : Filter (Finset M)),
        col n (fun j => e (g (a j) i)) = col n a := by
  classical
  let C := fun (m : ℕ) (x : Fin m → M) (n : ℕ) (i : Fin n → Fin m) => col n (x ∘ i)
  let D := fun m => ∀ n, (Fin n → Fin m) → K n
  let pick (n : ℕ) (c : D n) (s : Set (Fin n)) (a : Fin n → M) :=
    Classical.epsilon (fun b => C n b = c ∧ ∀ j ∈ s, b j = a j)
  let J := Σ n : ℕ, D n × Set (Fin n) × Fin n
  let k := fun j : J => j.1
  let F : ∀ j : J, (Fin (k j) → M) → M :=
    fun j v => pick j.1 j.2.1 j.2.2.1 v j.2.2.2
  have : Small.{0} ↥(s₀ : Set M) := small_map s₀.equivFin
  obtain ⟨T,hs,hd,hc,hT,ht⟩ := small_sub hM (s₀ : Set M) k F
  let A := Shrink.{0} T
  let d : A ≃ T := (equivShrink.{0} T).symm
  let : CommSemiring A := d.commSemiring
  let : LinearOrder A := d.linearOrder
  let f : A ≃+* T := d.ringEquiv
  let e := T.subtype.comp f.toRingHom
  have ho (x y : A) : f x < f y ↔ x < y := Iff.rfl
  have inj : Function.Injective e := fun _ _ h => f.injective (Subtype.ext h)
  have maps (s : Finset M) : ∃ v : M → A, (∀ x, e x ∈ s → v (e x) = x) ∧
      ∀ n (a : Fin n → M), (∀ j, a j ∈ s) → col n (fun j => e (v (a j))) = col n a := by
    let E := s.equivFin
    let t : Fin s.card → M := fun j => (E.symm j).val
    let L := {j | t j ∈ T}
    let a : Fin s.card → M := fun j => if j ∈ L then t j else 0
    have ha (j) : a j ∈ T := by
      by_cases h : j ∈ L
      · rw [show a j = t j from if_pos h]
        exact h
      · rw [show a j = 0 from if_neg h]
        exact T.zero_mem
    let b := pick s.card (C s.card t) L a
    have hb : C s.card b = C s.card t ∧ ∀ j ∈ L, b j = a j :=
      Classical.epsilon_spec (show ∃ w, C s.card w = C s.card t ∧ ∀ j ∈ L, w j = a j from
        ⟨t,rfl,fun j hj => (if_pos hj).symm⟩)
    have hmem (j) : b j ∈ T := hc ⟨s.card, C s.card t, L, j⟩ a ha
    let v := fun x : M => if h : x ∈ s then
      f.symm ⟨b (E ⟨x,h⟩),hmem _⟩ else (0 : A)
    have hv (x : M) (h : x ∈ s) : e (v x) = b (E ⟨x,h⟩) := by
      change (f (v x)).val = _
      rw [show v x = f.symm ⟨b (E ⟨x,h⟩),hmem _⟩ from dif_pos h, f.apply_symm_apply]
    refine ⟨v, ?_, ?_⟩
    · intro x hx
      apply inj
      let j := E ⟨e x,hx⟩
      have tj : t j = e x := congrArg Subtype.val (E.symm_apply_apply _)
      have hj : j ∈ L := show t j ∈ T from tj.symm ▸ (f x).property
      rw [hv _ hx, hb.2 j hj, show a j = t j from if_pos hj, tj]
    · intro n a' ha'
      let j (r : Fin n) := E ⟨a' r,ha' r⟩
      have hj : t ∘ j = a' := by funext r; exact congrArg Subtype.val (E.symm_apply_apply _)
      have hv' : (fun r => e (v (a' r))) = b ∘ j := funext fun r => hv _ (ha' r)
      rw [hv']
      exact (congrFun (congrFun hb.1 n) j).trans (congrArg (col n) hj)
  choose v hv hv' using maps
  let U := Ultrafilter.of (atTop : Filter (Finset M))
  have hu (x : M) : ∀ᶠ i in (U : Filter (Finset M)), x ∈ i :=
    (eventually_finset_mem_atTop x).filter_mono (Ultrafilter.of_le _)
  refine ⟨A,_,_,e,U,fun x s => v s x, I_e hT f ho, ?_, ho, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨f.symm ⟨x,hd hx⟩, congrArg Subtype.val (f.apply_symm_apply _)⟩
  · intro n q a
    exact (ht q (f ∘ a)).trans (holds_e f ho q a)
  · intro x
    exact (hu (e x)).mono fun i hi => hv i x hi
  · intro n a
    filter_upwards [eventually_all.mpr (fun j => hu (a j))] with i hi
    exact hv' i n a hi

-- Record both finiteness of each fiber and whether a given finite tuple
-- covers it. Missing elements over the small submodel can be detected by
-- fixing the finite fiber and adding one further coordinate.
private theorem fit (s₀ : Finset M) (hM : IsIDeltaZero M) :
    ∃ (A : Type) (_ : CommSemiring A) (_ : LinearOrder A) (e : A →+* M)
      (U : Ultrafilter (Finset M)) (g : M → Finset M → A),
      IsIDeltaZero A ∧ (∀ x ∈ s₀, ∃ a, e a = x) ∧ (∀ x y, e x < e y ↔ x < y) ∧
      (∀ x, ∀ᶠ i in (U : Filter (Finset M)), g (e x) i = x) ∧
      (∀ n (a : Fin n → M), ∀ᶠ i in (U : Filter (Finset M)),
        ∀ q : BoundedFormula n, q.holds (fun j => g (a j) i) ↔ q.holds a) ∧
      ∀ n (a : Fin n → M) (P : (BoundedFormula (n+1) → Prop) → Prop),
        let R := fun i x => P (fun q => q.holds (Fin.snoc (fun j => g (a j) i) x))
        (∀ᶠ i in (U : Filter (Finset M)), {x | R i x}.Finite) →
        ∃ s : Finset M, ∀ᶠ i in (U : Filter (Finset M)), ∀ x, R i x → ∃ w ∈ s, g w i = x := by
  classical
  let K (n : ℕ) := (BoundedFormula n → Prop) ×
    (((BoundedFormula (n+1) → Prop) → Prop) → Prop) ×
    (∀ k : ℕ, (Fin k → Fin n) → ((BoundedFormula (k+1) → Prop) → Prop) → Prop)
  let C : ∀ n, (Fin n → M) → K n := fun n a =>
    ⟨fun q => q.holds a,
      fun P => {x : M | P (fun q => q.holds (Fin.snoc a x))}.Finite,
      fun k j P => ∀ x : M, P (fun q => q.holds (Fin.snoc (a ∘ j) x)) → x ∈ Set.range a⟩
  obtain ⟨A,_,_,e,U,g,hA,hd,ho,he,hfix,hc⟩ := approximate s₀ hM C
  let L := (U : Filter (Finset M))
  let v (i : Finset M) (x : M) := e (g x i)
  have hq (n) (a : Fin n → M) : ∀ᶠ i in L,
      ∀ q : BoundedFormula n, q.holds (fun j => g (a j) i) ↔ q.holds a := by
    filter_upwards [hc n a] with i hi
    intro q
    exact (he n q _).symm.trans (iff_of_eq (congrFun (congrArg Prod.fst hi) q))
  have hne (x y : M) (h : x ≠ y) : ∀ᶠ i in L, g x i ≠ g y i := by
    filter_upwards [hq 2 ![x,y]] with i hi
    exact mt (hi (.eq (.var 0) (.var 1))).mp h
  refine ⟨A,_,_,e,U,g,hA,hd,ho,hfix,hq,?_⟩
  intro n a P R hfin
  let F (b : Fin n → M) := {x : M | P (fun q => q.holds (Fin.snoc b x))}
  have trans (b : Fin n → A) (x : A) :
      e x ∈ F (e ∘ b) ↔ P (fun q => q.holds (Fin.snoc b x)) := by
    change P (fun q => q.holds (Fin.snoc (e ∘ b) (e x))) ↔ _
    rw [snoc_map]
    exact iff_of_eq (congrArg P (funext fun q => propext (he _ q _)))
  have lift (b : Fin n → A) (hb : {x : A | P (fun q => q.holds (Fin.snoc b x))}.Finite) :
      (F (e ∘ b)).Finite := by
    apply (hb.image e).subset
    intro x hx
    by_contra hn
    have h1 : ∀ᶠ i in L, ∀ y ∈ {x : A | P (fun q => q.holds (Fin.snoc b x))}, g x i ≠ y := by
      apply (eventually_all_finite hb).mpr
      intro y hy
      filter_upwards [hne x (e y) (fun h => hn ⟨y,hy,h.symm⟩),hfix y] with i hi hiy
      exact hiy ▸ hi
    obtain ⟨i,hi,hb',hr⟩ := (h1.and ((eventually_all.mpr (fun j => hfix (b j))).and
      (hq (n+1) (Fin.snoc (e ∘ b) x)))).exists
    have heq : (fun j => g ((Fin.snoc (e ∘ b) x : Fin (n+1) → M) j) i) =
        Fin.snoc b (g x i) := by
      funext j
      refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [hb']
    rw [heq] at hr
    exact hi (g x i) ((congrArg P (funext fun q => propext (hr q))).mpr hx) rfl
  have hf : (F a).Finite := by
    obtain ⟨i,hi,ht⟩ := (hfin.and (hc n a)).exists
    exact (congrFun (congrArg (fun r : K n => r.2.1) ht) P).mp (lift (fun j => g (a j) i) hi)
  obtain ⟨s,hs⟩ := (hf.union (Set.finite_range a)).exists_finset
  let t : Fin s.card → M := fun j => (s.equivFin.symm j).val
  have ht (x) (hx : x ∈ s) : t (s.equivFin ⟨x,hx⟩) = x :=
    congrArg Subtype.val (s.equivFin.symm_apply_apply _)
  let l (j : Fin n) := s.equivFin ⟨a j,(hs _).mpr (Or.inr ⟨j,rfl⟩)⟩
  have hl : t ∘ l = a := funext fun j => ht _ _
  have hcov : (C _ t).2.2 n l P := by
    change ∀ x, x ∈ F (t ∘ l) → x ∈ Set.range t
    rw [hl]
    intro x hx
    exact ⟨_, ht x ((hs x).mpr (Or.inl hx))⟩
  refine ⟨s,?_⟩
  filter_upwards [hc _ t] with i hi
  rw [← hi] at hcov
  change ∀ x, x ∈ F ((v i ∘ t) ∘ l) → x ∈ Set.range (v i ∘ t) at hcov
  rw [Function.comp_assoc, hl] at hcov
  intro x hx
  obtain ⟨j,hj⟩ := hcov (e x) ((trans (fun j => g (a j) i) x).mpr hx)
  have inj : Function.Injective e := (show StrictMono e from fun {x y} => (ho x y).mpr).injective
  exact ⟨t j,(s.equivFin.symm j).property,inj hj⟩

private theorem graph_forward (f : M →+* N) (ho : ∀ x y, f x < f y ↔ x < y)
    (he : ∀ n (q : BoundedFormula n) (a : Fin n → M), q.holds (f ∘ a) ↔ q.holds a)
    {p : BoundedFormula 3} {x y e b z : M} (h : Graph p 2 e b ∧ b ≤ y ∧ y < 2*b ∧ Graph p x e z) :
    Graph p 2 (f e) (f b) ∧ f b ≤ f y ∧ f y < 2*f b ∧ Graph p (f x) (f e) (f z) := by
  have H := fun (x y z : M) => graph_map f (fun {_} => he _) p x y z
  rw [← map_ofNat f 2, ← map_mul, H, ho, H, ← not_lt, ho, not_lt]
  exact h

omit [CommSemiring M] [LinearOrder M] in
private theorem finite_select {I : Type*} {U : Ultrafilter I} (s : Finset M) (P : I → M → Prop)
    (h : ∀ᶠ i in (U : Filter I), ∃ x ∈ s, P i x) : ∃ x, ∀ᶠ i in (U : Filter I), P i x := by
  classical
  by_contra hn
  have h' : ∀ᶠ i in (U : Filter I), ∀ x ∈ s, ¬P i x := by
    apply (eventually_all_finite s.finite_toSet).mpr
    intro x _
    exact Ultrafilter.eventually_not.mpr (fun hx => hn ⟨x,hx⟩)
  obtain ⟨i,⟨x,hx,hpx⟩,hi⟩ := (h.and h').exists
  exact hi x hx hpx

private theorem approximate_ops {I : Type u} {A : Type} [CommSemiring A] [LinearOrder A]
    (U : Ultrafilter I) (g : M → I → A)
    (hq : ∀ n (a : Fin n → M), ∀ᶠ i in (U : Filter I),
        ∀ q : BoundedFormula n, q.holds (fun j => g (a j) i) ↔ q.holds a) :
    (∀ᶠ i in (U : Filter I), g 0 i = 0) ∧ (∀ᶠ i in (U : Filter I), g 1 i = 1) ∧
    (∀ x y, ∀ᶠ i in (U : Filter I), g (x+y) i = g x i + g y i) ∧
    (∀ x y, ∀ᶠ i in (U : Filter I), g (x*y) i = g x i * g y i) ∧
    (∀ x y, ∀ᶠ i in (U : Filter I), g x i < g y i ↔ x < y) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · filter_upwards [hq 1 ![0]] with i hi
    exact (hi (.eq (.var 0) .zero)).mpr rfl
  · filter_upwards [hq 1 ![1]] with i hi
    exact (hi (.eq (.var 0) .one)).mpr rfl
  · intro x y
    filter_upwards [hq 3 ![x,y,x+y]] with i hi
    exact (hi (.eq (.var 2) (.add (.var 0) (.var 1)))).mpr rfl
  · intro x y
    filter_upwards [hq 3 ![x,y,x*y]] with i hi
    exact (hi (.eq (.var 2) (.mul (.var 0) (.var 1)))).mpr rfl
  · intro x y
    filter_upwards [hq 2 ![x,y]] with i hi
    conv_lhs => rw [← not_le]
    conv_rhs => rw [← not_le]
    exact not_congr (hi (.le (.var 1) (.var 0)))

-- The finite candidates let the ultrafilter choose one old witness.
set_option maxHeartbeats 1600000 in
private theorem local_ambient (h₁ : H1) (h₂ : H2) (h₃ : H3)
    (p : BoundedFormula 3) (hp : IsPowerFormula.{u} p) (hM : IsIDeltaZero M)
    (hno : ¬HasOmegaOne M p) (d : M) :
    ∃ (D : Type u) (_ : CommSemiring D) (_ : LinearOrder D) (f : M →+* D) (w : D),
    IsIDeltaZero D ∧ (∀ x y, f x < f y ↔ x < y) ∧
    (∀ x y : M, 0 < x → x ≤ d → 0 < y → y ≤ d →
      ∃ e ≤ w, ∃ b ≤ w, ∃ z ≤ w, Graph p 2 e b ∧ b ≤ f y ∧ f y < 2*b ∧ Graph p (f x) e z) ∧
    ∀ n (r : BoundedFormula (n+2)) (a : Fin n → M) (b : M),
      (∃ z < f b, r.holds (Fin.snoc (Fin.snoc (f ∘ a) w) z)) →
      ∃ x : M, x < b ∧ r.holds (Fin.snoc (Fin.snoc (f ∘ a) w) (f x)) := by
  classical
  unfold HasOmegaOne at hno
  obtain ⟨x₀,hx₀⟩ := not_forall.mp hno
  obtain ⟨y₀,hy₀⟩ := not_forall.mp hx₀
  obtain ⟨A,_,_,e,U,g,hA,hd,ho,hfix,hq,hfit⟩ := fit {x₀,y₀,d} hM
  obtain ⟨a₀,ha⟩ := hd x₀ (by simp)
  obtain ⟨a₁,hb⟩ := hd y₀ (by simp)
  obtain ⟨a₂,hd'⟩ := hd d (by simp)
  have he (n) (q : BoundedFormula n) (a : Fin n → A) : q.holds (e ∘ a) ↔ q.holds a := by
    obtain ⟨i,hg,ht⟩ := ((eventually_all.mpr (fun j => hfix (a j))).and (hq _ (e ∘ a))).exists
    have h : (fun j => g ((e ∘ a) j) i) = a := funext hg
    rw [h] at ht
    exact (ht q).symm
  rw [← ha, ← hb, ← map_zero e, ho, ho] at hy₀
  obtain ⟨ha₀,hy₀⟩ := Classical.not_imp.mp hy₀
  obtain ⟨ha₁,hy₀⟩ := Classical.not_imp.mp hy₀
  have hmiss : ¬∃ i j k : A, Graph p 2 i j ∧ j ≤ a₁ ∧ a₁ < 2*j ∧ Graph p a₀ i k := by
    rintro ⟨i,j,k,H⟩
    exact hy₀ ⟨e i,e j,e k,graph_forward e ho he H⟩
  have hn : ¬HasOmegaOne A p := fun h => hmiss (h _ _ ha₀ ha₁)
  let d' := max (max a₀ a₁) a₂
  have hp' := power_small p hp
  obtain ⟨B,_,_,v,hB,hO,hv⟩ := h₁ p hp' A hA hn
  obtain ⟨C,_,_,u,c,hC,hu,hw,hr⟩ := h₂ p hp' A B v hA hB hO hv
    (h₃ p hp' A B v hA hB hO hv hn) d'
    ⟨a₀,a₁,(le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _),ha₀,ha₁,hmiss⟩
  let L := (U : Filter (Finset M))
  let D := Germ L C
  let F (x : M) (i : Finset M) := u (g x i)
  obtain ⟨h0,h1,hadd,hmul,hlt⟩ := approximate_ops U g hq
  let f : M →+* D :=
    { toFun := fun x => (F x : D)
      map_zero' := (Germ.coe_eq (g := fun _ => 0)).mpr
        (h0.mono fun i hi => by simp [F,hi])
      map_one' := (Germ.coe_eq (g := fun _ => 1)).mpr
        (h1.mono fun i hi => by simp [F,hi])
      map_add' := fun x y => (Germ.coe_eq (g := fun i => F x i + F y i)).mpr
        ((hadd x y).mono fun i hi => by simp [F,hi])
      map_mul' := fun x y => (Germ.coe_eq (g := fun i => F x i * F y i)).mpr
        ((hmul x y).mono fun i hi => by simp [F,hi]) }
  have hf (x y) : f x < f y ↔ x < y := by
    rw [show f x = (F x : D) from rfl,show f y = (F y : D) from rfl,Germ.coe_lt]
    constructor
    · intro h
      obtain ⟨i,hi,ht⟩ := (h.and (hlt x y)).exists
      exact ht.mp ((hu _ _).mp hi)
    · intro h
      exact (hlt x y).mono fun i hi => (hu _ _).mpr (hi.mpr h)
  let w := fun _ : Finset M => c
  refine ⟨D,_,_,f,(w : D),I_ul U hC,hf,?_,?_⟩
  · intro x y hx hxd hy hyd
    have good (t : M) (ht : 0 < t) (htd : t ≤ d) :
        ∀ᶠ i in L, 0 < g t i ∧ g t i ≤ a₂ := by
      filter_upwards [h0,hlt 0 t,hlt d t,hfix a₂] with i hi hj hk hm
      rw [hd'] at hm
      exact ⟨hi ▸ (hj.mpr ht),hm ▸ not_lt.mp (mt hk.mp htd.not_gt)⟩
    let P := fun i => (0 < g x i ∧ g x i ≤ a₂) ∧ (0 < g y i ∧ g y i ≤ a₂)
    have H (i) (h : P i) := hw _ _ h.1.1 (h.1.2.trans (le_max_right _ _))
        h.2.1 (h.2.2.trans (le_max_right _ _))
    have H' (i) (h : P i) : ∃ a b z : C, a ≤ c ∧ b ≤ c ∧ z ≤ c ∧ Graph p 2 a b ∧
        b ≤ F y i ∧ F y i < 2*b ∧ Graph p (F x i) a z := by
      obtain ⟨a,ha',b,hb',z,hz,h⟩ := H i h
      exact ⟨a,b,z,ha',hb',hz,h⟩
    choose! a b z hal hbl hzl hg hby hyb hz using H'
    have ht : ∀ᶠ i in L, P i := (good x hx hxd).and (good y hy hyd)
    have ht2 : (2 : D) = ((fun _ : Finset M => (2 : C)) : D) := by
      rw [← one_add_one_eq_two]
      exact congrArg (fun v : Finset M → C => (v : D)) (show (fun _ : Finset M => (1:C)+1) =
        (fun _ => 2) by funext; exact one_add_one_eq_two)
    refine ⟨(a : D),Germ.coe_le.mpr (ht.mono hal),(b : D),Germ.coe_le.mpr (ht.mono hbl),
      (z : D),Germ.coe_le.mpr (ht.mono hzl),?_,Germ.coe_le.mpr (ht.mono hby),?_,
      (graph_ul U p (F x) a z).mpr (ht.mono hz)⟩
    · rw [ht2]
      exact (graph_ul U _ _ _ _).mpr (ht.mono hg)
    · rw [ht2]
      exact (Germ.coe_lt (φ := U) (f := F y) (g := fun i => 2 * b i)).mpr (ht.mono hyb)
  · rintro n r a b ⟨z,hz,hg⟩
    obtain ⟨z,rfl⟩ := repr_ul U z
    let t := fun j => F (a j)
    have trans (v : Finset M → C) :
        r.holds (Fin.snoc (Fin.snoc (f ∘ a) (w : D)) (v : D)) ↔
        ∀ᶠ i in L, r.holds (Fin.snoc (Fin.snoc (fun j => F (a j) i) c) (v i)) := by
      change r.holds (Fin.snoc (Fin.snoc (fun j => (t j : D)) (w : D)) (v : D)) ↔ _
      rw [← snoc_ul, ← snoc_ul, holds_ul]
      apply Filter.eventually_congr
      filter_upwards with i
      have hh := snoc_map (fun y : Finset M → C => y i) (Fin.snoc t w) v
      rw [← snoc_map] at hh
      exact iff_of_eq (congrArg r.holds hh.symm)
    obtain ⟨k,t₀,P,hP⟩ := hr n r
    let l := Fin.append (e ∘ t₀) (Fin.snoc a b)
    have hl : ∀ᶠ i in L, (fun j => g (l j) i) =
        Fin.append t₀ (Fin.snoc (fun j => g (a j) i) (g b i)) := by
      filter_upwards [eventually_all.mpr (fun j => hfix (t₀ j))] with i hi
      funext j
      refine Fin.addCases (fun r => ?_) (fun s => ?_) j
      · simp [l,hi]
      · simp only [l, Fin.append_right]
        refine Fin.lastCases ?_ (fun m => ?_) s <;> simp
    have hh := hfit _ l P
    obtain ⟨s,hs⟩ := hh (by
      filter_upwards [hl] with i hi
      rw [hi]
      exact (hP (fun j => g (a j) i) (g b i)).1)
    let R := fun i (x : M) => g x i < g b i ∧
      r.holds (Fin.snoc (Fin.snoc (fun j => F (a j) i) c) (F x i))
    have h : ∀ᶠ i in L, ∃ x ∈ s, R i x := by
      filter_upwards [hs,hl,(trans z).mp hg,(Germ.coe_lt (φ := U) (f := z) (g := F b)).mp hz]
        with i hi hl' hg' hz'
      obtain ⟨x,hx,hxb,hpx⟩ := (hP (fun j => g (a j) i) (g b i)).2 ⟨z i,hz',hg'⟩
      rw [hl'] at hi
      obtain ⟨v,hvs,rfl⟩ := hi x hx
      exact ⟨v,hvs,hxb,hpx⟩
    obtain ⟨x,hx⟩ := finite_select s R h
    obtain ⟨i,hi,hi'⟩ := (hx.and (hlt x b)).exists
    exact ⟨x,hi'.mp hi.1,(trans (F x)).mpr (hx.mono fun _ h => h.2)⟩

private theorem discreteness (h : IsIDeltaZero M) {a b : M} (hab : a < b) : a+1 ≤ b := by
  obtain ⟨z,rfl⟩ := (h.2.2.1 a b).mp hab
  rcases (h.2.1 z).eq_or_lt with hz | hz
  · rw [← hz, add_zero]
  obtain ⟨w,hw⟩ := (h.2.2.1 _ _).mp hz
  rw [zero_add] at hw
  exact ((h.2.2.1 _ _).mpr ⟨w, by rw [← hw, add_assoc a 1 w, add_comm 1 w]⟩).le

private theorem reindex {m n : ℕ} (q : BoundedFormula m) (j : Fin m → Fin n) :
    ∃ r : BoundedFormula n, ∀ a : Fin n → M, r.holds a ↔ q.holds (a ∘ j) := by
  exact formula_pull (M := M) q (fun i => .var (j i))

private theorem least_search (hM : IsIDeltaZero M) {n} (q : BoundedFormula (n+1))
    (a : Fin n → M) (b : M) (h : ∃ x ≤ b, q.holds (Fin.snoc a x)) :
    ∃ x ≤ b, q.holds (Fin.snoc a x) ∧ ∀ y < x, ¬q.holds (Fin.snoc a y) := by
  classical
  let j : Fin (n+1) → Fin (n+2) := Fin.snoc (fun i : Fin n => i.castSucc.castSucc) (Fin.last (n+1))
  obtain ⟨r,hr⟩ := reindex (M := M) q j
  let u : BoundedFormula (n+1) := .allLe (.var (Fin.last n)) (.neg r)
  have hu (t : M) : u.holds (Fin.snoc a t) ↔ ∀ y ≤ t, ¬q.holds (Fin.snoc a y) := by
    have e (y : M) : (Fin.snoc (Fin.snoc a t) y : Fin (n+2) → M) ∘ j = Fin.snoc a y := by
      funext i
      refine Fin.lastCases ?_ (fun k => ?_) i <;> simp [j]
    simp only [u,BoundedFormula.holds,Term.eval, Fin.snoc_last,hr,e]
  by_cases h0 : q.holds (Fin.snoc a 0)
  · exact ⟨0,hM.2.1 _,h0,fun y hy => False.elim ((hM.2.1 y).not_gt hy)⟩
  have hz : u.holds (Fin.snoc a 0) := (hu 0).mpr fun y hy => (le_antisymm hy (hM.2.1 y)).symm ▸ h0
  have hb : ¬u.holds (Fin.snoc a b) := by
    obtain ⟨x,hx,hq⟩ := h
    exact fun ht => (hu b).mp ht x hx hq
  obtain ⟨t,ht,ht0,ht1⟩ := find_step hM u a b hz hb
  rw [hu] at ht0 ht1
  push Not at ht1
  obtain ⟨x,hx,hq⟩ := ht1
  refine ⟨x,hx.trans (discreteness hM ht),hq,?_⟩
  intro y hy
  exact ht0 _ (not_lt.mp fun hty => (discreteness hM hty).not_gt (hy.trans_le hx))

private theorem define_least {n} (q : BoundedFormula (n+1)) :
    ∃ r : BoundedFormula (n+1), ∀ (a : Fin n → M) (x : M),
      r.holds (Fin.snoc a x) ↔ q.holds (Fin.snoc a x) ∧ ∀ y < x, ¬q.holds (Fin.snoc a y) := by
  let j : Fin (n+1) → Fin (n+2) := Fin.snoc (fun i : Fin n => i.castSucc.castSucc) (Fin.last (n+1))
  obtain ⟨s,hs⟩ := reindex (M := M) q j
  let cond : BoundedFormula (n+2) := .neg (.le (.var (Fin.last n).castSucc) (.var (Fin.last (n+1))))
  refine ⟨.and q (.allLe (.var (Fin.last n)) (.neg (.and cond s))), ?_⟩
  intro a x
  have e (y : M) : (Fin.snoc (Fin.snoc a x) y : Fin (n+2) → M) ∘ j = Fin.snoc a y := by
    funext i
    refine Fin.lastCases ?_ (fun k => ?_) i <;> simp [j]
  simp only [cond,BoundedFormula.holds, Term.eval,Fin.snoc_last,Fin.snoc_castSucc,hs,e,not_le]
  exact and_congr_right fun _ => ⟨fun h y hy hyq => h y hy.le ⟨hy,hyq⟩,
    fun h y _ hq => h y hq.1 hq.2⟩

omit [CommSemiring M] [LinearOrder M] in
private theorem finite_in_chain (c : Set (Set M)) (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty)
    {n} (a : Fin n → M) (ha : ∀ j, a j ∈ ⋃₀ c) :
    ∃ S ∈ c, ∀ j, a j ∈ S := by
  induction n with
  | zero =>
    obtain ⟨S,hS⟩ := hne
    exact ⟨S,hS,fun j => Fin.elim0 j⟩
  | succ n ih =>
    obtain ⟨S,hS,h⟩ := ih (fun j => a j.castSucc) (fun j => ha j.castSucc)
    obtain ⟨T,hT,ht⟩ := Set.mem_sUnion.mp (ha (Fin.last n))
    obtain ⟨V,hV,hvs,hvt⟩ := hc.directedOn S hS T hT
    exact ⟨V,hV,fun j => Fin.lastCases (hvt ht) (fun k => hvs (h k)) j⟩

-- Eliminate an extra parameter defined by a unique bounded witness.
private theorem absorb {m n} (a : Fin m → N) (t : Term m) (p : BoundedFormula (m+1))
    (y : N) (hy : y ≤ t.eval a) (hp : p.holds (Fin.snoc a y))
    (hu : ∀ z, p.holds (Fin.snoc a z) → z = y)
    (v : Fin n → N) (q : BoundedFormula (n+1)) :
    ∃ (b : Fin (m+n) → N) (r : BoundedFormula (m+n+1)),
      (∀ i, (∃ j, b i = a j) ∨ b i = 0 ∨ ∃ j, b i = v j ∧ v j ≠ y) ∧
      (∀ x, r.holds (Fin.snoc b x) ↔ q.holds (Fin.snoc v x)) := by
  classical
  let u (i) := if v i = y then (0 : N) else v i
  let b := Fin.append a u
  let L := m+n
  let ix (i : Fin m) : Fin (m+n) := i.castAdd n
  let j : Fin (m+1) → Fin (L+2) := Fin.snoc (fun i => (ix i).castSucc.castSucc) (Fin.last (L+1))
  let k : Fin (n+1) → Fin (L+2) :=
    Fin.snoc (fun i : Fin n => if v i = y then Fin.last (L+1) else (Fin.natAdd m i).castSucc.castSucc)
      (Fin.last L).castSucc
  obtain ⟨s,hs⟩ := reindex (M := N) p j
  obtain ⟨w,hw⟩ := reindex (M := N) q k
  obtain ⟨t',ht'⟩ := term_pull (M := N) t (fun i => Term.var (ix i).castSucc)
  refine ⟨b,.neg (.allLe t' (.neg (.and s w))),?_,?_⟩
  · intro i
    refine Fin.addCases (fun z => ?_) (fun z => ?_) i
    · exact Or.inl ⟨z,(Fin.append_left a u z)⟩
    · rw [show b (Fin.natAdd m z) = u z from Fin.append_right a u z]
      by_cases h : v z = y
      · exact Or.inr (Or.inl (if_pos h))
      · exact Or.inr (Or.inr ⟨z,if_neg h,h⟩)
  intro x
  have ht : t'.eval (Fin.snoc b x) = t.eval a := by
    rw [ht']
    congr 1
    funext i
    simp [Term.eval,ix,b]
  have hj (z : N) : (Fin.snoc (Fin.snoc b x) z : Fin (L+2) → N) ∘ j = Fin.snoc a z := by
    funext i
    refine Fin.lastCases ?_ (fun r => ?_) i <;> simp [j,ix,b,L]
  have hk : (Fin.snoc (Fin.snoc b x) y : Fin (L+2) → N) ∘ k = Fin.snoc v x := by
    funext i
    refine Fin.lastCases ?_ (fun r => ?_) i
    · simp [k,L]
    · by_cases he : v r = y
      · simp [k,L,he]
      · simp only [Function.comp_apply,k,Fin.snoc_castSucc,if_neg he]
        simp [b,u,he]
  simp only [BoundedFormula.holds,ht,hs,hw,hj]
  constructor
  · intro h
    by_contra hn
    apply h
    intro z _ hzw
    have hz := hu z hzw.1
    subst z
    exact hn (hk ▸ hzw.2)
  · intro h hbad
    exact hbad y hy ⟨hp,hk.symm ▸ h⟩

-- A maximal set on which all small successful searches have old witnesses
-- is closed under bounded least search and has no new small elements.
set_option maxHeartbeats 800000 in
private theorem witness_hull (hN : IsIDeltaZero N) (f : M →+* N) (w : N)
    (h : ∀ n (r : BoundedFormula (n+2)) (a : Fin n → M) (b : M),
      (∃ z < f b, r.holds (Fin.snoc (Fin.snoc (f ∘ a) w) z)) →
      ∃ x : M, x < b ∧ r.holds (Fin.snoc (Fin.snoc (f ∘ a) w) (f x))) :
    ∃ S : Set N, w ∈ S ∧ (∀ x, f x ∈ S) ∧
      (∀ x ∈ S, ∀ b, x < f b → ∃ y, f y = x) ∧
      ∀ n (q : BoundedFormula (n+1)) (a : Fin n → N), (∀ j, a j ∈ S) →
        ∀ t : Term n, (∃ y ≤ t.eval a, q.holds (Fin.snoc a y)) →
        ∃ y ∈ S, y ≤ t.eval a ∧ q.holds (Fin.snoc a y) := by
  classical
  let G : Set (Set N) := {S | ∀ n (q : BoundedFormula (n+1)) (v : Fin n → N), (∀ j, v j ∈ S) →
    ∀ b, (∃ z < f b, q.holds (Fin.snoc v z)) → ∃ x, q.holds (Fin.snoc v (f x))}
  have init : insert w (Set.range f) ∈ G := by
    intro n q v hv b hz
    have opt (j) : ∃ x, v j ≠ w → f x = v j := by
      by_cases he : v j = w
      · exact ⟨0,fun hh => (hh he).elim⟩
      obtain ⟨x,hx⟩ := (Set.mem_insert_iff.mp (hv j)).resolve_left he
      exact ⟨x, fun _ => hx⟩
    choose a ha using opt
    let l : Fin (n+1) → Fin (n+2) := Fin.snoc
      (fun j : Fin n => if v j = w then (Fin.last n).castSucc else j.castSucc.castSucc)
      (Fin.last (n+1))
    obtain ⟨r,hr⟩ := reindex (M := N) q l
    have ht (z : N) : r.holds (Fin.snoc (Fin.snoc (f ∘ a) w) z) ↔ q.holds (Fin.snoc v z) := by
      rw [hr]
      apply iff_of_eq
      congr 1
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [l]
      · by_cases he : v j = w
        · simp [l,he]
        · simp [l,he,ha j he]
    obtain ⟨z,hz,hq⟩ := hz
    obtain ⟨x,_,hx⟩ := h n r a b ⟨z,hz,(ht z).mpr hq⟩
    exact ⟨x,(ht _).mp hx⟩
  have chain (c : Set (Set N)) (hc : c ⊆ G) (hch : IsChain (· ⊆ ·) c) (hne : c.Nonempty) :
      ∃ T ∈ G, ∀ S ∈ c, S ⊆ T := by
    refine ⟨⋃₀ c,?_,fun _ hS => Set.subset_sUnion_of_mem hS⟩
    intro n q v hv
    obtain ⟨S,hS,hs⟩ := finite_in_chain c hch hne v hv
    exact hc hS n q v hs
  obtain ⟨S,hs,hG,hmax⟩ := zorn_subset_nonempty G chain _ init
  have hf (x) : f x ∈ S := hs (Or.inr ⟨x,rfl⟩)
  have hz : (0 : N) ∈ S := (map_zero f) ▸ hf 0
  refine ⟨S,hs (Or.inl rfl),hf,?_,?_⟩
  · intro x hx b hb
    let q : BoundedFormula 2 := .eq (.var 1) (.var 0)
    have hv : ∀ j, (![x] : Fin 1 → N) j ∈ S := fun j => Fin.cases hx (fun i => Fin.elim0 i) j
    obtain ⟨t,ht⟩ := hG 1 q ![x] hv b ⟨x,hb,by simp [q,BoundedFormula.holds,Term.eval]⟩
    exact ⟨t,by simpa [q,BoundedFormula.holds,Term.eval] using ht⟩
  intro m q a ha t ht
  obtain ⟨y,hy,hq,hl⟩ := least_search hN q a _ ht
  obtain ⟨p,hp⟩ := define_least (M := N) q
  have hu (z) (h' : p.holds (Fin.snoc a z)) : z = y := by
    obtain ⟨hz',hl'⟩ := (hp a z).mp h'
    exact le_antisymm (not_lt.mp fun h => hl' y h hq) (not_lt.mp fun h => hl z h hz')
  suffices h' : insert y S ∈ G from ⟨y,hmax h' (Set.subset_insert _ _) (Or.inl rfl),hy,hq⟩
  intro n r v hv b hb
  obtain ⟨v',r',hv',hr'⟩ := absorb a t p y hy ((hp _ _).mpr ⟨hq,hl⟩) hu v r
  have hs' (i) : v' i ∈ S := by
    rcases hv' i with ⟨j,hj⟩|hj|⟨j,hj,hne⟩
    · rw [hj]; exact ha j
    · rw [hj]; exact hz
    · rw [hj]; exact (Set.mem_insert_iff.mp (hv j)).resolve_left hne
  obtain ⟨z,hz',hr⟩ := hb
  obtain ⟨x,hx⟩ := hG _ r' v' hs' b ⟨z,hz',(hr' _).mpr hr⟩
  exact ⟨x,(hr' _).mp hx⟩

private theorem hull_model (hN : IsIDeltaZero N) (S : Set N) (h0 : (0 : N) ∈ S) (h1 : (1 : N) ∈ S)
    (hw : ∀ n (q : BoundedFormula (n+1)) (a : Fin n → N), (∀ j, a j ∈ S) →
        ∀ t : Term n, (∃ y ≤ t.eval a, q.holds (Fin.snoc a y)) →
        ∃ y ∈ S, y ≤ t.eval a ∧ q.holds (Fin.snoc a y)) :
    ∃ T : Subsemiring N, (T : Set N) = S ∧ IsIDeltaZero T ∧
      (∀ n (q : BoundedFormula n) (a : Fin n → T), q.holds (T.subtype ∘ a) ↔ q.holds a) ∧
      ∀ n (q : BoundedFormula (n+1)) (a : Fin n → N), (∀ j, a j ∈ T) →
        ∀ b ∈ T, (∃ y ≤ b, q.holds (Fin.snoc a y)) →
        ∃ y ∈ T, y ≤ b ∧ q.holds (Fin.snoc a y) := by
  have cw (n) (q : BoundedFormula (n+1)) (a : Fin n → N) (ha : ∀ j, a j ∈ S) (b : N) (hb : b ∈ S)
      (h : ∃ y ≤ b, q.holds (Fin.snoc a y)) : ∃ y ∈ S, y ≤ b ∧ q.holds (Fin.snoc a y) := by
    let j : Fin (n+1) → Fin (n+2) := Fin.snoc (fun i : Fin n => i.castSucc.castSucc) (Fin.last (n+1))
    obtain ⟨r,hr⟩ := reindex (M := N) q j
    have hh (y : N) : r.holds (Fin.snoc (Fin.snoc a b) y) ↔ q.holds (Fin.snoc a y) := by
      rw [hr]
      apply iff_of_eq
      congr 1
      funext i
      refine Fin.lastCases ?_ (fun r => ?_) i <;> simp [j]
    have ht (i) : (Fin.snoc a b : Fin (n+1) → N) i ∈ S := by
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simpa using hb
      · simpa using ha k
    have H := hw _ r (Fin.snoc a b) ht (.var (Fin.last n))
    simp only [Term.eval, Fin.snoc_last, hh] at H
    exact H h
  have htwo (x y : N) (hx : x ∈ S) (hy : y ∈ S) : ∀ j, (![x,y] : Fin 2 → N) j ∈ S :=
    fun j => Fin.cases hx (fun k => Fin.cases hy (fun i => Fin.elim0 i) k) j
  have calc₂ (t : Term 2) (x y : N) (hx : x ∈ S) (hy : y ∈ S) : t.eval ![x,y] ∈ S := by
    obtain ⟨u,hu⟩ := term_pull (M := N) t (fun i => Term.var i.castSucc)
    let a := ![x,y]
    have h (z : N) : u.eval (Fin.snoc a z) = t.eval a := by simp [hu, Term.eval]
    have H := hw 2 (.eq (.var (Fin.last 2)) u) a (htwo x y hx hy) t
    simp only [BoundedFormula.holds,Term.eval,Fin.snoc_last,h] at H
    obtain ⟨z,hz,_,he⟩ := H ⟨_,le_rfl,rfl⟩
    exact he ▸ hz
  let T : Subsemiring N :=
    { carrier := S
      zero_mem' := h0
      one_mem' := h1
      add_mem' := calc₂ (.add (.var 0) (.var 1)) _ _
      mul_mem' := calc₂ (.mul (.var 0) (.var 1)) _ _ }
  have ho (x y : T) : T.subtype x < T.subtype y ↔ x < y := Iff.rfl
  have cr {n} (q : BoundedFormula (n+1)) (a : Fin n → T) (b : T)
      (h : ∃ y ≤ T.subtype b, ¬q.holds (Fin.snoc (T.subtype ∘ a) y)) :
      ∃ x ≤ b, ¬q.holds (Fin.snoc (T.subtype ∘ a) (T.subtype x)) := by
    obtain ⟨x,hx,h'⟩ := cw n (.neg q) _ (fun i => (a i).property) _ b.property h
    exact ⟨⟨x,hx⟩,h'⟩
  refine ⟨T,rfl,?_,fun _ => holds_map T.subtype ho cr,cw⟩
  refine transfer_I hN T.subtype ho ?_ cr ?_
  · intro x y h
    obtain ⟨z,hz⟩ := (hN.2.2.1 _ _).mp h
    have hzy : z < y.val := (hN.2.2.1 _ _).mpr ⟨x.val,by rw [add_comm z];exact hz⟩
    let q : BoundedFormula 3 := .eq (.add (.add (.var 0) (.var (Fin.last 2))) .one) (.var 1)
    have he (u : N) : q.holds (Fin.snoc ![x.val,y.val] u) ↔ x.val + u + 1 = y.val := by
      simp [q,BoundedFormula.holds,Term.eval]
    obtain ⟨w,hw',_,hq⟩ := cw 2 q _ (htwo _ _ x.property y.property) _ y.property
      ⟨z,hzy.le,(he z).mpr hz⟩
    exact ⟨⟨w,hw'⟩,(he w).mp hq⟩
  · rintro n q a b ⟨y,hy,hq,hq'⟩
    let j : Fin (n+1) → Term (n+1) := Fin.snoc (fun i : Fin n => Term.var i.castSucc)
      (.add (.var (Fin.last n)) .one)
    obtain ⟨r,hr⟩ := formula_pull (M := N) q j
    let v := T.subtype ∘ a
    have he (z : N) : r.holds (Fin.snoc v z) ↔ q.holds (Fin.snoc v (z+1)) := by
      rw [hr]
      apply iff_of_eq
      congr 1
      funext i
      refine Fin.lastCases ?_ (fun k => ?_) i <;> simp [j,Term.eval]
    obtain ⟨w,hw',_,h⟩ := cw n (.and q (.neg r)) v (fun i => (a i).property) _ b.property
      ⟨y,hy.le,show _ ∧ _ from ⟨hq,mt (he y).mp hq'⟩⟩
    change q.holds (Fin.snoc v w) ∧ ¬r.holds (Fin.snoc v w) at h
    exact ⟨⟨w,hw'⟩,h.1,mt (he w).mpr h.2⟩

private theorem capture_three (T : Subsemiring N)
    (hc : ∀ n (q : BoundedFormula (n+1)) (a : Fin n → N), (∀ j, a j ∈ T) →
        ∀ b ∈ T, (∃ y ≤ b, q.holds (Fin.snoc a y)) →
        ∃ y ∈ T, y ≤ b ∧ q.holds (Fin.snoc a y))
    (p : BoundedFormula 3) (x y w : N) (hx : x ∈ T) (hy : y ∈ T) (hw : w ∈ T)
    (h : ∃ e ≤ w, ∃ b ≤ w, ∃ z ≤ w, Graph p 2 e b ∧ b ≤ y ∧ y < 2*b ∧ Graph p x e z) :
    ∃ e b z : T, Graph p 2 e.val b.val ∧ b.val ≤ y ∧ y < 2*b.val ∧ Graph p x e.val z.val := by
  classical
  let a := (![w,x,y,2] : Fin 4 → N)
  let v (e b z : N) : Fin 7 → N := Fin.snoc (Fin.snoc (Fin.snoc a e) b) z
  obtain ⟨r,hr⟩ := reindex (M := N) p (![3,4,5] : Fin 3 → Fin 7)
  obtain ⟨s,hs⟩ := reindex (M := N) p (![1,4,6] : Fin 3 → Fin 7)
  let q : BoundedFormula 7 := .and r (.and (.le (.var 5) (.var 2))
    (.and (.neg (.le (.mul (.var 3) (.var 5)) (.var 2))) s))
  have he (e b z : N) : q.holds (v e b z) ↔
      Graph p 2 e b ∧ b ≤ y ∧ y < 2*b ∧ Graph p x e z := by
    have heq : (v e b z) ∘ ![3,4,5] = (Fin.cons 2 (Fin.cons e (Fin.cons b Fin.elim0)) : Fin 3 → N) := by
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      refine Fin.cases rfl (fun k => ?_) j
      exact Fin.cases rfl (fun l => Fin.elim0 l) k
    have heq' : (v e b z) ∘ ![1,4,6] = (Fin.cons x (Fin.cons e (Fin.cons z Fin.elim0)) : Fin 3 → N) := by
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      refine Fin.cases rfl (fun k => ?_) j
      exact Fin.cases rfl (fun l => Fin.elim0 l) k
    simp only [q,BoundedFormula.holds,hr,hs,heq,heq',Term.eval,not_le]
    rfl
  let q' : BoundedFormula 6 := .neg (.allLe (.var 0) (.neg q))
  let q'' : BoundedFormula 5 := .neg (.allLe (.var 0) (.neg q'))
  have hq' (e b : N) : q'.holds (Fin.snoc (Fin.snoc a e) b) ↔ ∃ z ≤ w, q.holds (v e b z) := by
    change (¬∀ z ≤ w, ¬q.holds (v e b z)) ↔ _
    push Not
    rfl
  have hq'' (e : N) : q''.holds (Fin.snoc a e) ↔ ∃ b ≤ w, ∃ z ≤ w, q.holds (v e b z) := by
    change (¬∀ b ≤ w, ¬q'.holds (Fin.snoc (Fin.snoc a e) b)) ↔ _
    push Not
    simp only [hq']
  have ha : ∀ j, a j ∈ T := by
    have ht : (2 : N) ∈ T := by rw [← one_add_one_eq_two]; exact T.add_mem T.one_mem T.one_mem
    intro j
    refine Fin.cases hw (fun k => ?_) j
    refine Fin.cases hx (fun l => ?_) k
    refine Fin.cases hy (fun m => ?_) l
    exact Fin.cases ht (fun s => Fin.elim0 s) m
  have has {n} (u : Fin n → N) (hu : ∀ i, u i ∈ T) (z : N) (hz : z ∈ T) :
      ∀ j, (Fin.snoc u z : Fin (n+1) → N) j ∈ T := by
    intro j
    refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [hz,hu]
  obtain ⟨e,he',hh⟩ := h
  obtain ⟨i,hi,_,hqi⟩ := hc 4 q'' a ha w hw ⟨e,he',(hq'' e).mpr (by simpa only [he] using hh)⟩
  obtain ⟨b,hb,hzb⟩ := (hq'' i).mp hqi
  obtain ⟨j,hj,_,hqj⟩ := hc 5 q' _ (has _ ha _ hi) w hw ⟨b,hb,(hq' i b).mpr hzb⟩
  obtain ⟨z,hz,_,hqz⟩ := hc 6 q _ (has _ (has _ ha _ hi) _ hj) w hw ((hq' i j).mp hqj)
  exact ⟨⟨i,hi⟩,⟨j,hj⟩,⟨z,hz⟩,(he i j z).mp hqz⟩

private theorem cutoff (h₁ : H1) (h₂ : H2) (h₃ : H3)
    (p : BoundedFormula 3) (hp : IsPowerFormula.{u} p) (hM : IsIDeltaZero M) (d : M) :
    ∃ (D : Type u) (_ : CommSemiring D) (_ : LinearOrder D) (g : M →+* D),
      IsIDeltaZero D ∧ (∀ x y, g x < g y ↔ x < y) ∧
      (∀ x y, y < g x → ∃ z, g z = y) ∧
      ∀ x y : M, 0 < x → x ≤ d → 0 < y → y ≤ d →
        ∃ e b z : D, Graph p 2 e b ∧ b ≤ g y ∧ g y < 2*b ∧ Graph p (g x) e z := by
  classical
  by_cases h : HasOmegaOne M p
  · exact ⟨M,_,_,RingHom.id M,hM,fun _ _ => Iff.rfl,fun _ y _ => ⟨y,rfl⟩,
      fun x y hx _ hy _ => h x y hx hy⟩
  obtain ⟨N,_,_,f,w,hN,ho,hp',hw⟩ := local_ambient h₁ h₂ h₃ p hp hM h d
  obtain ⟨S,hs,hf,hi,hc⟩ := witness_hull hN f w hw
  obtain ⟨T,rfl,hT,he,hc'⟩ := hull_model hN S (by rw [← map_zero f]; exact hf _)
    (by rw [← map_one f]; exact hf _) hc
  let g := f.codRestrict T hf
  refine ⟨T,_,_,g,hT,ho,?_,?_⟩
  · intro x y hy
    obtain ⟨z,hz⟩ := hi y.val y.property x hy
    exact ⟨z,Subtype.ext hz⟩
  intro x y hx hxd hy hyd
  obtain ⟨i,j,k,hr,hj,hb,hk⟩ := capture_three T hc' p (f x) (f y) w (hf _) (hf _) hs
    (hp' x y hx hxd hy hyd)
  have hgr := graph_map T.subtype (fun {_} => he _) p
  refine ⟨i,j,k,(hgr _ _ _).mp ?_,hj,?_,(hgr _ _ _).mp hk⟩
  · rw [map_ofNat]; exact hr
  · change T.subtype (g y) < T.subtype (2*j)
    rw [map_mul,map_ofNat]; exact hb

private theorem end_abs (f : M →+* N) (ho : ∀ x y, f x < f y ↔ x < y)
    (hi : ∀ x y, y < f x → ∃ z, f z = y) :
    ∀ n (q : BoundedFormula n) (a : Fin n → M), q.holds (f ∘ a) ↔ q.holds a := by
  suffices hw : ∀ {n} (q : BoundedFormula (n+1)) (a : Fin n → M) (b : M),
      (∃ y ≤ f b, ¬q.holds (Fin.snoc (f ∘ a) y)) →
      ∃ x ≤ b, ¬q.holds (Fin.snoc (f ∘ a) (f x)) from fun _ => holds_map f ho hw
  rintro n q a b ⟨y,hy,hq⟩
  rcases hy.eq_or_lt with rfl | h
  · exact ⟨b,le_rfl,hq⟩
  obtain ⟨z,rfl⟩ := hi b y h
  exact ⟨z,((ho _ _).mp h).le,hq⟩

-- First cover one missing pair. The embedding cannot be surjective, so
-- the second cutoff can be any new point, above the entire old model.
private theorem one_step (h₁ : H1) (h₂ : H2) (h₃ : H3)
    (p : BoundedFormula 3) (hp : IsPowerFormula.{u} p) (hM : IsIDeltaZero M) :
    ∃ (D : Type u) (_ : CommSemiring D) (_ : LinearOrder D) (g : M →+* D),
      IsIDeltaZero D ∧ (∀ x y, g x < g y ↔ x < y) ∧
      (∀ x y, y < g x → ∃ z, g z = y) ∧
      ∀ x y : M, 0 < x → 0 < y →
        ∃ e b z : D, Graph p 2 e b ∧ b ≤ g y ∧ g y < 2*b ∧ Graph p (g x) e z := by
  classical
  by_cases h : HasOmegaOne M p
  · exact ⟨M,_,_,RingHom.id M,hM,fun _ _ => Iff.rfl,fun _ y _ => ⟨y,rfl⟩,h⟩
  unfold HasOmegaOne at h
  obtain ⟨x,hx⟩ := not_forall.mp h
  obtain ⟨y,hy⟩ := not_forall.mp hx
  obtain ⟨B,_,_,f,hB,hf,hi,hg⟩ := cutoff h₁ h₂ h₃ p hp hM (max x y)
  have ns : ¬Function.Surjective f := by
    intro surj
    apply hy
    intro h1 h2
    obtain ⟨i,j,k,he,hj,hb,hk⟩ := hg x y h1 (le_max_left _ _) h2 (le_max_right _ _)
    obtain ⟨a,rfl⟩ := surj i
    obtain ⟨b,rfl⟩ := surj j
    obtain ⟨c,rfl⟩ := surj k
    have hgr := graph_map f (fun {_} => end_abs f hf hi _) p
    refine ⟨a,b,c,(hgr _ _ _).mp ?_,?_,(hf _ _).mp ?_,(hgr _ _ _).mp hk⟩
    · rw [map_ofNat]; exact he
    · rw [← not_lt,← hf,not_lt]; exact hj
    · rw [map_mul,map_ofNat]; exact hb
  obtain ⟨d,hd⟩ := not_forall.mp ns
  have hb (a : M) : f a ≤ d := not_lt.mp (fun h' => hd (hi a d h'))
  obtain ⟨C,_,_,g,hC,hg',hi',hp'⟩ := cutoff h₁ h₂ h₃ p hp hB d
  refine ⟨C,_,_,g.comp f,hC,fun a b => (hg' _ _).trans (hf a b),?_,?_⟩
  · intro a z hz
    obtain ⟨t,rfl⟩ := hi' _ _ hz
    obtain ⟨r,rfl⟩ := hi a t ((hg' _ _).mp hz)
    exact ⟨r,rfl⟩
  · intro a b ha hb'
    exact hp' _ _ (by rw [← map_zero f,hf]; exact ha) (hb a)
      (by rw [← map_zero f,hf]; exact hb') (hb b)

-- Take the direct limit of the end embeddings. Addition defines the order.
set_option maxHeartbeats 1600000 in
private theorem form_limit (F : ℕ → Type u) [∀ i, CommSemiring (F i)] [∀ i, LinearOrder (F i)]
    (hF : ∀ i, IsIDeltaZero (F i)) (g : ∀ i, F i →+* F (i+1))
    (ho : ∀ i x y, g i x < g i y ↔ x < y)
    (he : ∀ i x y, y < g i x → ∃ z, g i z = y) :
    ∃ (D : Type u) (_ : CommSemiring D) (_ : LinearOrder D) (u : ∀ i, F i →+* D),
      (∀ i x y, u i x < u i y ↔ x < y) ∧
      (∀ i x y, y < u i x → ∃ z, u i z = y) ∧
      (∀ i x, u (i+1) (g i x) = u i x) ∧
      (∀ x : D, ∃ i z, u i z = x) := by
  classical
  let m (i j : ℕ) (h : i ≤ j) : F i →+* F j :=
    Nat.leRec (motive := fun k _ => F i →+* F k) (RingHom.id _) (fun {k} _ f => (g k).comp f) h
  have hm (i) (x : F i) : m i i le_rfl x = x := by simp [m]
  have hms (i j) (h : i ≤ j) (x : F i) : m i (j+1) (Nat.le_succ_of_le h) x = g j (m i j h x) := by
    unfold m
    rw [Nat.leRec_succ _ _ h]
    rfl
  have hcomp {i j k} (h : i ≤ j) (h' : j ≤ k) (x : F i) :
      m j k h' (m i j h x) = m i k (h.trans h') x := by
    induction k, h' using Nat.le_induction with
    | base => rw [hm]
    | succ k hk ih => rw [hms j k hk,hms i k (h.trans hk),ih]
  have ds : DirectedSystem F (fun {i j} h => (m i j h : F i → F j)) :=
    ⟨fun {_} => hm _,fun {_ _ _} h h' => hcomp h h'⟩
  have ord (i j) (h : i ≤ j) (x y : F i) : m i j h x < m i j h y ↔ x < y := by
    induction j,h using Nat.le_induction with
    | base => rw [hm,hm]
    | succ k hk ih => rw [hms i k hk,hms i k hk,ho,ih]
  have initial (i j) (h : i ≤ j) (x : F i) : ∀ y, y < m i j h x → ∃ z, m i j h z = y := by
    induction j,h using Nat.le_induction with
    | base =>
      intro y _
      exact ⟨y,hm i y⟩
    | succ k hk ih =>
      intro y hy
      rw [hms i k hk] at hy
      obtain ⟨z,rfl⟩ := he k _ _ hy
      obtain ⟨a,rfl⟩ := ih z ((ho _ _ _).mp hy)
      exact ⟨a,hms _ _ hk _⟩
  let D := DirectLimit F m
  let u (i : ℕ) : F i →+* D :=
    { toFun := fun x => ⟦⟨i,x⟩⟧
      map_zero' := (DirectLimit.zero_def i).symm
      map_one' := (DirectLimit.one_def i).symm
      map_add' := fun x y => (DirectLimit.add_def i x y).symm
      map_mul' := fun x y => (DirectLimit.mul_def i x y).symm }
  have hinj (i) : Function.Injective (u i) :=
    DirectLimit.mk_injective m (fun j k h => (show StrictMono (m j k h) from
      fun {x y} => (ord _ _ h x y).mpr).injective) i
  have hco (i j : ℕ) (h : i ≤ j) (x) : u i x = u j (m i j h x) :=
    DirectLimit.eq_of_le (f := m) ⟨i,x⟩ j h
  have all (x : D) : ∃ i z, u i z = x := DirectLimit.induction m (fun i z => ⟨i,z,rfl⟩) x
  have late (i : ℕ) (x : D) : ∃ k ≥ i, ∃ z, u k z = x := by
    obtain ⟨j,z,rfl⟩ := all x
    exact ⟨max i j,le_max_left _ _,_,(hco j _ (le_max_right i j) z).symm⟩
  let R (x y : D) := ∃ z, x+z+1 = y
  have rel (i) (x y : F i) : R (u i x) (u i y) ↔ x < y := by
    constructor
    · rintro ⟨z,hz⟩
      obtain ⟨k,hk,w,rfl⟩ := late i z
      rw [hco i k hk x,hco i k hk y,← map_one (u k),← map_add,← map_add] at hz
      exact (ord i k hk _ _).mp ((hF k).2.2.1 _ _ |>.mpr ⟨w,hinj k hz⟩)
    · intro h
      obtain ⟨z,hz⟩ := ((hF i).2.2.1 _ _).mp h
      exact ⟨u i z,by rw [← map_one (u i),← map_add,← map_add,hz]⟩
  have sto : IsStrictTotalOrder D R :=
    { irrefl := DirectLimit.induction m fun i x h => lt_irrefl x ((rel i x x).mp h)
      trans := DirectLimit.induction₃ m fun i x y z h k =>
        (rel i x z).mpr (lt_trans ((rel i x y).mp h) ((rel i y z).mp k))
      trichotomous := DirectLimit.induction₂ m fun i x y h k =>
        congrArg (u i) (le_antisymm (not_lt.mp (mt (rel i y x).mpr k)) (not_lt.mp (mt (rel i x y).mpr h))) }
  let o := linearOrderOfSTO R
  refine ⟨D,_,o,u,rel,?_,?_,all⟩
  · intro i x y hy
    obtain ⟨j,hj,t,rfl⟩ := late i y
    change R (u j t) (u i x) at hy
    rw [hco i j hj,rel] at hy
    obtain ⟨z,rfl⟩ := initial i j hj x t hy
    exact ⟨z,hco _ _ _ _⟩
  · intro i x
    have h := hco i (i+1) (Nat.le_succ i) x
    rw [hms i i le_rfl,hm] at h
    exact h.symm

private theorem union_model (p : BoundedFormula 3)
    (F : ℕ → Type u) [∀ i, CommSemiring (F i)] [∀ i, LinearOrder (F i)]
    (hF : ∀ i, IsIDeltaZero (F i)) (g : ∀ i, F i →+* F (i+1))
    (hg : ∀ i (x y : F i), 0 < x → 0 < y →
      ∃ e b z : F (i+1), Graph p 2 e b ∧ b ≤ g i y ∧ g i y < 2*b ∧ Graph p (g i x) e z)
    (u : ∀ i, F i →+* M)
    (hu : ∀ i x y, u i x < u i y ↔ x < y)
    (he : ∀ i x y, y < u i x → ∃ z, u i z = y)
    (hc : ∀ i x, u (i+1) (g i x) = u i x)
    (hcover : ∀ x, ∃ i z, u i z = x) :
    IsIDeltaZero M ∧ HasOmegaOne M p := by
  classical
  let R (i) := Set.range (u i)
  have mono : Monotone R := by
    apply monotone_nat_of_le_succ
    rintro i _ ⟨z,rfl⟩
    exact ⟨g i z,hc _ _⟩
  have lift (x y : M) : ∃ i a b, u i a = x ∧ u i b = y := by
    obtain ⟨j,a,rfl⟩ := hcover x
    obtain ⟨k,b,rfl⟩ := hcover y
    obtain ⟨c,hc'⟩ := mono (le_max_left j k) (show u j a ∈ R j from ⟨_,rfl⟩)
    obtain ⟨d,hd'⟩ := mono (le_max_right j k) (show u k b ∈ R k from ⟨_,rfl⟩)
    exact ⟨_,c,d,hc',hd'⟩
  have hab (i) := end_abs (u i) (hu i) (he i)
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · simpa only [map_zero,map_one] using (hu 0 0 1).mpr (hF 0).1
  · intro x
    obtain ⟨i,a,rfl⟩ := hcover x
    rw [← map_zero (u i),← not_lt,hu,not_lt]
    exact (hF i).2.1 _
  · intro x y
    constructor
    · intro h
      obtain ⟨i,a,b,rfl,rfl⟩ := lift x y
      obtain ⟨z,hz⟩ := ((hF i).2.2.1 a b).mp ((hu i _ _).mp h)
      exact ⟨u i z,by rw [← map_one (u i),← map_add,← map_add,hz]⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨i,a,b,rfl,rfl⟩ := lift x z
      rw [← map_one (u i),← map_add,← map_add,hu]
      exact ((hF i).2.2.1 _ _).mpr ⟨b,rfl⟩
  · intro n q a h0 hs x
    have hchain : IsChain (· ⊆ ·) (Set.range R) := by
      rintro _ ⟨j,rfl⟩ _ ⟨k,rfl⟩ _
      exact (le_total j k).imp (fun h => mono h) (fun h => mono h)
    have hall (y : M) : y ∈ ⋃₀ Set.range R := by
      obtain ⟨i,z,rfl⟩ := hcover y
      exact Set.mem_sUnion.mpr ⟨R i,⟨i,rfl⟩,⟨z,rfl⟩⟩
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := finite_in_chain (Set.range R) hchain ⟨_,0,rfl⟩
      (Fin.snoc a x) (fun _ => hall _)
    have ha (j : Fin n) : ∃ b, u i b = a j := by
      have hj := hi j.castSucc
      rw [Fin.snoc_castSucc] at hj
      exact hj
    choose b hb using ha
    have hx := hi (Fin.last n)
    rw [Fin.snoc_last] at hx
    obtain ⟨z,rfl⟩ := hx
    have heq (t) : q.holds (Fin.snoc a (u i t)) ↔ q.holds (Fin.snoc b t) := by
      have h : u i ∘ b = a := funext hb
      rw [← h,snoc_map,hab]
    apply (heq _).mpr
    refine (hF i).2.2.2 _ q b ((heq _).mp (by rw [map_zero]; exact h0)) ?_ z
    intro t ht
    apply (heq _).mp
    rw [map_add,map_one]
    exact hs _ ((heq _).mpr ht)
  · intro x y hx hy
    obtain ⟨i,a,b,rfl,rfl⟩ := lift x y
    rw [← map_zero (u i),hu] at hx hy
    obtain ⟨e,r,z,h⟩ := hg i a b hx hy
    rw [← hc i a, ← hc i b]
    exact ⟨_,_,_,graph_forward (u (i+1)) (hu _) (hab _) h⟩

set_option maxHeartbeats 1200000 in
private theorem combine : H1 → H2 → H3 →
    ∀ p : BoundedFormula 3, IsPowerFormula.{u} p →
      ∀ (M : Type u) [CommSemiring M] [LinearOrder M], IsIDeltaZero M →
        ∃ (N : Type u) (s : CommSemiring N) (o : LinearOrder N),
          @IsIDeltaZero N s o ∧ @HasOmegaOne N s o p ∧ @HasEndEmbedding M N _ _ s o := by
  classical
  intro h₁ h₂ h₃ p hp M s o hM
  let X := Σ A : Type u, Σ r : CommSemiring A, {l : LinearOrder A // @IsIDeltaZero A r l}
  let base : X := ⟨M,s,o,hM⟩
  let model (x : X) := x.1
  let sem (x : X) : CommSemiring (model x) := x.2.1
  let ord (x : X) : LinearOrder (model x) := x.2.2.val
  have ax (x : X) : IsIDeltaZero (model x) := x.2.2.property
  have step (x : X) : ∃ (y : X) (f : model x →+* model y),
      (∀ a b, f a < f b ↔ a < b) ∧ (∀ a b, b < f a → ∃ z, f z = b) ∧
      ∀ a b, 0 < a → 0 < b → ∃ e c z : model y,
        Graph p 2 e c ∧ c ≤ f b ∧ f b < 2*c ∧ Graph p (f a) e z := by
    obtain ⟨N,r,l,f,hN,hf,hi,hp'⟩ := one_step h₁ h₂ h₃ p hp (ax x)
    exact ⟨⟨N,r,l,hN⟩,f,hf,hi,hp'⟩
  choose next f hfo hfi hfg using step
  let T : ℕ → X := Nat.rec base (fun _ x => next x)
  let F (i : ℕ) := model (T i)
  let g (i : ℕ) : F i →+* F (i+1) := f (T i)
  have hF (i : ℕ) : IsIDeltaZero (F i) := ax (T i)
  obtain ⟨D,r,l,u,hu,hi,hc,ha⟩ := form_limit F hF g (fun i => hfo (T i)) (fun i => hfi (T i))
  obtain ⟨hI,hO⟩ := union_model p F hF g (fun i => hfg (T i)) u hu hi hc ha
  exact ⟨D,r,l,hI,hO,u 0,hu 0,hi 0⟩

end

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_226580.main := by
  exact combine

end OMA.R_mo_226580_R1
