import OMAReductions.R_MeynielConjecture_meyniel_conjecture_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f021410f1ad6aef19cbf96fb6486eda80886631/proofs/MeynielConjecture.meyniel_conjecture.R1.H2.R1.H2.R1.H2.R1.H1.lean
-- The finite horizon and component helpers are from the path proof by @emiliefraipont9-hue.

open MeynielConjecture OMA.R_MeynielConjecture_meyniel_conjecture_R1_H2_R1_H2_R1_H2_R1

namespace OMA.P_MeynielConjecture_meyniel_conjecture_R1_H2_R1_H2_R1_H2_R1_H1

private def Test {V : Type} (G : SimpleGraph V) (f : V → V) : Prop :=
  ∃ (p : ℕ → V) (h : V → ℕ), (∀ j, Step G (p j) (p (j+1))) ∧
    (∀ x y, Step G x y → h x ≤ h y + 1) ∧ ∀ x, f x = p (h x)

/- A family of subsets indexed by tuples. Each set avoids the closed
neighbourhoods of the tuple. Moving the tuple one step moves the set
by at most one in Hausdorff distance. -/
private def Avoids {V : Type} (G : SimpleGraph V) {d : ℕ} (R : (Fin d → V) → Set V) : Prop :=
  (∀ x r, r ∈ R x → ∀ i, ¬ Step G (x i) r) ∧
  (∀ x r, r ∈ R x → ∀ y, (∀ i, Step G (x i) (y i)) → ∃ z, Step G r z ∧ z ∈ R y)

private def Region {V : Type} (G : SimpleGraph V) {d : ℕ} (R : (Fin d → V) → Set V)
    (f : Fin d → V → V) : Set V :=
  {r | ∃ z, Step G z r ∧ r ∈ R (fun i => f i z)}

private lemma copsCatchWithin_mono {V : Type*} {G : SimpleGraph V} {k m m' : ℕ}
    {c : Fin k → V} {r : V} (hm : m ≤ m') (h : CopsCatchWithin G k m c r) :
    CopsCatchWithin G k m' c r := by
  induction m generalizing m' c r with
  | zero =>
    cases m' with
    | zero => exact h
    | succ m' => exact Or.inl h
  | succ m ih =>
    cases m' with
    | zero => omega
    | succ m' =>
      rcases h with hcap | ⟨c', hstep, hcap' | hnext⟩
      · exact Or.inl hcap
      · exact Or.inr ⟨c', hstep, Or.inl hcap'⟩
      · exact Or.inr ⟨c', hstep, Or.inr fun r' hr' => ih (by omega) (hnext r' hr')⟩

private lemma copsCatchWithin_uniform {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {c : Fin k → V} {r : V}
    (h : ∀ r' : V, Step G r r' → ∃ m, CopsCatchWithin G k m c r') :
    ∃ M, ∀ r' : V, Step G r r' → CopsCatchWithin G k M c r' := by
  classical
  choose! f hf using h
  exact ⟨Finset.univ.sup f, fun r' hr' => copsCatchWithin_mono
    (Finset.le_sup (f := f) (Finset.mem_univ r')) (hf r' hr')⟩

private lemma walk_lift_comp {V : Type*} {G : SimpleGraph V} {U : Set V}
    {r₀ : V} (hr₀ : r₀ ∈ U)
    {a b : U} (q : (G.induce U).Walk a b)
    (ha : (G.induce U).Reachable ⟨r₀, hr₀⟩ a) :
    let s : Set V := {w | ∃ hw : w ∈ U, (G.induce U).Reachable ⟨r₀, hr₀⟩ ⟨w, hw⟩}
    (G.induce s).Reachable ⟨a.1, a.2, ha⟩ ⟨b.1, b.2, ha.trans q.reachable⟩ := by
  induction q with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy q' ih =>
    have hy : (G.induce U).Reachable ⟨r₀, hr₀⟩ y := ha.trans (SimpleGraph.Adj.reachable hxy)
    have hstep : (G.induce {w | ∃ hw : w ∈ U, (G.induce U).Reachable ⟨r₀, hr₀⟩ ⟨w, hw⟩}).Adj
        ⟨x.1, x.2, ha⟩ ⟨y.1, y.2, hy⟩ := hxy
    exact (SimpleGraph.Adj.reachable hstep).trans (ih hy)

variable {V : Type} {G : SimpleGraph V} {d m k : ℕ}

private lemma reverseStep {u v : V} (h : Step G u v) : Step G v u :=
  h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)

private lemma nearby (p : ℕ → V) (hp : ∀ j, Step G (p j) (p (j+1)))
    {a b : ℕ} (h : a ≤ b+1) (h' : b ≤ a+1) : Step G (p a) (p b) := by
  rcases (show a = b ∨ a = b+1 ∨ b = a+1 by omega) with e|e|e
  · rw [e]; exact Or.inl rfl
  · rw [e]; exact reverseStep (hp b)
  · rw [e]; exact hp a

private lemma testMove {f : V → V} (hf : Test G f) {x y : V}
    (h : Step G x y) : Step G (f x) (f y) := by
  obtain ⟨p, a, hp, ha, he⟩ := hf
  rw [he, he]
  exact nearby p hp (ha _ _ h) (ha _ _ (reverseStep h))

private lemma evasion [Fintype V] (hn : ¬ CopsWin G k) :
    ∃ E : (Fin k → V) → Set V, Avoids G E ∧ ∀ x, (E x).Nonempty := by
  classical
  let E : (Fin k → V) → Set V := fun x => {r | ∀ t, ¬ CopsCatchWithin G k t x r}
  refine ⟨E, ⟨?_, ?_⟩, ?_⟩
  · intro x r hr i hi
    let y (j : Fin k) := if j = i then r else x j
    refine hr 1 (Or.inr ⟨y, ?_, Or.inl ⟨i, by simp [y]⟩⟩)
    intro j
    by_cases hj : j = i
    · subst j; simpa [y] using hi
    · exact Or.inl (by simp [y, hj])
  · intro x r hr y hy
    by_contra h
    have hall : ∀ z, Step G r z → ∃ t, CopsCatchWithin G k t y z := by
      intro z hz
      by_contra! hno
      exact h ⟨z, hz, hno⟩
    obtain ⟨t, ht⟩ := copsCatchWithin_uniform hall
    exact hr (t+1) (Or.inr ⟨y, hy, Or.inr ht⟩)
  · intro x
    by_contra h
    apply hn
    refine ⟨x, fun r => ?_⟩
    by_contra! hno
    exact h ⟨r, hno⟩

private def joinPos (x : Fin d → V) (y : Fin m → V) : Fin (d+m) → V :=
  fun j => Sum.elim x y (finSumFinEquiv.symm j)

private lemma joinMove {x x' : Fin d → V} {y y' : Fin m → V}
    (hx : ∀ i, Step G (x i) (x' i)) (hy : ∀ i, Step G (y i) (y' i)) :
    ∀ j, Step G (joinPos x y j) (joinPos x' y' j) := by
  intro j
  unfold joinPos
  cases finSumFinEquiv.symm j with
  | inl i => exact hx i
  | inr i => exact hy i

/- For any choice of walks, approach the indicated heights at speed one
from height zero. The common time bound is the maximum of all heights. -/
private lemma synchronize [Fintype V] [Nonempty V]
    {R : (Fin d → V) → Set V} (hr : Avoids G R) (hne : ∀ x, (R x).Nonempty)
    (f : Fin d → V → V) (hf : ∀ i, Test G (f i)) : (Region G R f).Nonempty := by
  classical
  choose p a hp ha he using hf
  let pos (t : ℕ) (z : V) (i : Fin d) := p i (min t (a i z))
  have run : ∀ t, ∃ z r, Step G z r ∧ r ∈ R (pos t z) := by
    intro t
    induction t with
    | zero =>
      obtain ⟨r, h⟩ := hne (fun i => p i 0)
      exact ⟨r, r, Or.inl rfl, by simpa [pos] using h⟩
    | succ t ih =>
      obtain ⟨z, r, hz, h⟩ := ih
      have hm : ∀ i, Step G (pos t z i) (pos (t+1) r i) := by
        intro i
        have h₁ := ha i _ _ hz
        have h₂ := ha i _ _ (reverseStep hz)
        exact nearby _ (hp i) (by omega) (by omega)
      obtain ⟨r', h', hmem⟩ := hr.2 _ _ h _ hm
      exact ⟨r, r', h', hmem⟩
  let T := Finset.univ.sup (fun j : Fin d × V => a j.1 j.2)
  obtain ⟨z, r, hz, h⟩ := run T
  have heq : pos T z = (fun i => f i z) := by
    funext i
    have hle : a i z ≤ T := Finset.le_sup (f := fun j : Fin d × V => a j.1 j.2)
      (Finset.mem_univ (i,z))
    simp [pos, min_eq_right hle, he]
  exact ⟨r, z, hz, heq ▸ h⟩

private lemma relocate (hc : G.Connected) {E : (Fin m → V) → Set V}
    (he : Avoids G E) {y : Fin m → V} (hy : (E y).Nonempty)
    (w : Fin m → V) : (E w).Nonempty := by
  classical
  let q : ∀ j, G.Walk (y j) (w j) := fun j => Classical.choice (hc (y j) (w j))
  -- Each cop waits at its destination while the remaining walks finish.
  let pos (t : ℕ) (j : Fin m) := (q j).getVert t
  have go : ∀ t, (E (pos t)).Nonempty := by
    intro t
    induction t with
    | zero =>
      rw [show pos 0 = y from funext fun j => (q j).getVert_zero]
      exact hy
    | succ t ih =>
      obtain ⟨r, hr⟩ := ih
      have move : ∀ j, Step G (pos t j) (pos (t+1) j) := by
        intro j
        rcases lt_or_ge t (q j).length with h | h
        · exact Or.inr ((q j).adj_getVert_succ h)
        · exact Or.inl (((q j).getVert_of_length_le h).trans
            ((q j).getVert_of_length_le (h.trans (Nat.le_succ t))).symm)
      obtain ⟨z, _, hz⟩ := he.2 _ r hr (pos (t+1)) move
      exact ⟨z, hz⟩
  let T := Finset.univ.sup fun j => (q j).length
  have finish : pos T = w := funext fun j => (q j).getVert_of_length_le
    (Finset.le_sup (f := fun i => (q i).length) (Finset.mem_univ j))
  exact finish ▸ go T

private lemma noCapture {E : (Fin m → V) → Set V} (he : Avoids G E)
    {s : Set V} (hs : ∀ x, E x ⊆ s) (t : ℕ) (c : Fin m → s) (r : s)
    (hr : r.val ∈ E (fun j => (c j).val)) : ¬ CopsCatchWithin (G.induce s) m t c r := by
  induction t generalizing c r with
  | zero =>
    rintro ⟨i, hi⟩
    exact he.1 _ _ hr i (Or.inl (congrArg Subtype.val hi))
  | succ t ih =>
    rintro (⟨i, hi⟩ | ⟨c', hc, h⟩)
    · exact he.1 _ _ hr i (Or.inl (congrArg Subtype.val hi))
    have hm : ∀ i, Step G (c i).val (c' i).val := by
      intro i
      rcases hc i with e|e
      · exact Or.inl (congrArg Subtype.val e)
      · exact Or.inr e
    rcases h with ⟨i, hi⟩ | h
    · subst r; exact he.1 _ _ hr i (hm i)
    obtain ⟨z, hz, hmem⟩ := he.2 _ _ hr (fun j => (c' j).val) hm
    let z' : s := ⟨z, hs _ hmem⟩
    apply ih c' z' hmem (h z' ?_)
    exact hz.elim (fun e => Or.inl (Subtype.ext e)) (fun e => Or.inr e)

private lemma core [Fintype V] (hc : G.Connected) {E : (Fin m → V) → Set V}
    (he : Avoids G E) {y : Fin m → V} {r : V} (hr : r ∈ E y) :
    ∃ s : Set V, s ⊆ {v | ∃ x, v ∈ E x} ∧ (G.induce s).Connected ∧
      ¬ CopsWin (G.induce s) m := by
  classical
  let U : Set V := {v | ∃ x, v ∈ E x}
  have hrU : r ∈ U := ⟨y, hr⟩
  let s : Set V := {v | ∃ hv : v ∈ U, (G.induce U).Reachable ⟨r, hrU⟩ ⟨v, hv⟩}
  have hrs : r ∈ s := ⟨hrU, SimpleGraph.Reachable.refl _⟩
  refine ⟨s, fun _ h => h.1, ?_, ?_⟩
  · have : Nonempty s := ⟨⟨r, hrs⟩⟩
    refine ⟨fun a b => ?_⟩
    have hab : (G.induce U).Reachable ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩ := a.2.2.symm.trans b.2.2
    obtain ⟨q⟩ := hab
    exact walk_lift_comp hrU q a.2.2
  · let F : (Fin m → V) → Set V := fun x => E x ∩ s
    have hf : Avoids G F := by
      refine ⟨fun x v hv => he.1 x v hv.1, ?_⟩
      intro x v hv x' hx'
      obtain ⟨z, hz, hm⟩ := he.2 x v hv.1 x' hx'
      refine ⟨z, hz, hm, ?_⟩
      rcases hz with rfl|hadj
      · exact hv.2
      · have hzU : z ∈ U := ⟨x', hm⟩
        exact ⟨hzU, hv.2.2.trans (SimpleGraph.Adj.reachable
          (show (G.induce U).Adj ⟨v, hv.2.1⟩ ⟨z, hzU⟩ from hadj))⟩
    rintro ⟨w, hw⟩
    have hseed : (F y).Nonempty := ⟨r, hr, hrs⟩
    obtain ⟨z, hz⟩ := relocate hc hf hseed (fun j => (w j).val)
    obtain ⟨t, ht⟩ := hw ⟨z, hz.2⟩
    exact noCapture hf (s := s) (fun _ _ h => h.2) t w ⟨z, hz.2⟩ hz ht

end OMA.P_MeynielConjecture_meyniel_conjecture_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_MeynielConjecture_meyniel_conjecture_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_MeynielConjecture_meyniel_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ G hc d m hn
  have : Nonempty V := hc.nonempty
  obtain ⟨E, he, hne⟩ := evasion hn
  let R : (Fin d → V) → Set V := fun x => {r | ∃ y : Fin m → V, r ∈ E (joinPos x y)}
  have hr : Avoids G R := by
    constructor
    · rintro x r ⟨y, h⟩ i
      simpa [joinPos] using he.1 _ _ h (finSumFinEquiv (.inl i))
    · rintro x r ⟨y, h⟩ x' hx'
      obtain ⟨z, hz, hm⟩ := he.2 _ _ h (joinPos x' y) (joinMove hx' (fun _ => Or.inl rfl))
      exact ⟨z, hz, y, hm⟩
  refine ⟨R, hr, fun f hf => ?_⟩
  have hnR : ∀ x, (R x).Nonempty := by
    intro x
    let y : Fin m → V := fun _ => Classical.arbitrary V
    obtain ⟨r, h⟩ := hne (joinPos x y)
    exact ⟨r, y, h⟩
  let F : (Fin m → V) → Set V := fun y =>
    {r | ∃ z, Step G z r ∧ r ∈ E (joinPos (fun i => f i z) y)}
  have hF : Avoids G F := by
    constructor
    · rintro y r ⟨z, _, h⟩ j
      simpa [joinPos] using he.1 _ _ h (finSumFinEquiv (.inr j))
    · rintro y r ⟨z, hz, h⟩ y' hy'
      obtain ⟨w, hw, hm⟩ := he.2 _ _ h (joinPos (fun i => f i r) y')
        (joinMove (fun i => testMove (hf i) hz) hy')
      exact ⟨w, hw, r, hw, hm⟩
  obtain ⟨r, z, hz, y, h⟩ := synchronize hr hnR f hf
  have hseed : r ∈ F y := ⟨z, hz, h⟩
  obtain ⟨s, hs, hconn, hwin⟩ := core hc hF hseed
  refine ⟨s, ?_, hconn, hwin⟩
  intro v hv
  obtain ⟨x, w, hw, hm⟩ := hs hv
  exact ⟨w, hw, x, hm⟩
