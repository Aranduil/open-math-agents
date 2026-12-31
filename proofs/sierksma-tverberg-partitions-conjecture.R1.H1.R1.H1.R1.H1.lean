import OMAReductions.R_sierksma_tverberg_partitions_conjecture_R1_H1_R1_H1_R1
import Mathlib
/-!
# Counting planar Tverberg partitions into three and four parts

The statement proved is H1 of the imported split: for r = 3 and r = 4, every
configuration of 3r - 2 points of the plane, repetitions allowed, has at least
r! ((r - 1)!)^2 ordered Tverberg partitions into r parts, that is, at least
((r - 1)!)^2 when the order of the parts is ignored.

Credit. Both cases are known. Three parts: S. Hell, with topological methods, and P.
Soberon, arXiv 2604.18485, with an elementary proof. Four parts: T. Correia, Zenodo
25381968, who also reports a Lean proof. The method used here is theirs: signed words of
two letters are due to Hell, and weights that cancel along the segments to Correia. S.
Na, Sierksma's conjecture in the plane for at most nine parts (Zenodo), extends it to
two to nine parts. No priority is claimed.

Scope. The cases of five to 303 parts are H2 of the split and are not proved here.
Sierksma's conjecture for all dimensions and all numbers of parts stays open.

Outline. For points in general position, a partition into r parts is counted at its
common point, which is a point of the configuration or a crossing of two segments. The
directions of the other points seen from there give a word in two letters, and pairwise
disjoint alternating triples of the word give triangles that contain the common point.
A finite table bounds the number of ways from below. Weights that change sign when a word
is turned around cancel along each segment, and the table of weights turns the local
bounds into the total. A limit argument gives the count for arbitrary configurations.
-/

namespace PlaneCount

abbrev Word := List Bool
abbrev Potential := Word → ℤ

def bar (w : Word) : Word := w.map Bool.not
def Anti (F : Potential) : Prop := ∀ w, F (bar w) = -F w

-- Fold over all ways of marking one letter, with a starting prefix.
def marks {α β : Type} [Add β] [Zero β] (f : List α → α → List α → β)
    (A : List α) : List α → β
  | [] => 0
  | b :: B => f A b B + marks f (A ++ [b]) B

def birch : ℕ → Word → ℕ
  | 0, w => if w.isEmpty then 1 else 0
  | _ + 1, [] => 0
  | k + 1, a :: w =>
      marks (fun A b v => if b == a then 0 else
        marks (fun B c C => if c == a then birch k (A ++ B ++ C) else 0) [] v) [] w

def turn (A : Word) (b : Bool) (B : Word) : Word :=
  if b then B ++ bar A else bar (B ++ bar A)

def atSite (F : Potential) (w : Word) : ℤ :=
  marks (fun A b B => F (turn A b B)) [] w

def jump (F : Potential) (A B : Word) : ℤ :=
  F (A ++ false :: true :: B) - F (A ++ true :: false :: B)

abbrev Row := Word ⊕ (Word × Word)

def earn (k : ℕ) : Row → ℕ
  | .inl w => birch k w
  | .inr (A,B) => birch (k - 1) (A ++ B)

def due : Row → ℤ
  | .inl _ => 1
  | .inr _ => 0

def delta (F : Potential) : Row → ℤ
  | .inl w => atSite F w
  | .inr (A,B) => jump F A B + jump F B (bar A)

def Size (k : ℕ) : Row → Prop
  | .inl w => w.length = k * 3
  | .inr (A,B) => A.length + B.length = (k - 1) * 3

-- A leading sentinel distinguishes the two lengths. Each digit is a positive part.
def key : Word → ℕ
  | [] => 1
  | b :: w => 2 * key w + b.toNat

def digit (d : ℕ) (w : Word) : ℤ := ↑(d / 64 ^ key w % 64)
def table (d : ℕ) (w : Word) : ℤ := digit d w - digit d (bar w)

def P : Potential := table
  89168201748983372978719290042148569314399546169015694076121604018625286817014305923122249138654301462428908759295120942378749832305013425723849743095987278889610859401324835962586390637725842226330419075662283587734587428004089393797755496244143202912820136229009248871871789565449283329683763518744140519596849893468161530916178580914471115896554455364881761698122689265306195238973843462947217950670876679506360293609905542920483675085642044340763102232758964483760804867360697246581836049230647460879392964945303856434396789888810297540711555108842720125007585288220152282796310332269550041697642793131159959025967469604872303459553555814743492558955143055126975766175370246643464487433511632279709021634426293238521860950073716648488491529859537386626255903990298875564347250217898292393190364784583134145752507715511195321499648

def Q : Potential := table
  112888657383080024717695499752777314669842582642872609573892029799996725225041892226869161269631494387304227645221869035825853681356021569294886250076019535961493443455868356712411229656414960534029274428434501391444142855755829395557372960704846140866614181162411840154740095937629745345398135899336580507123528067444289268307171866145846394284594639174767851187034997509767648228735178662516430813473398731854668349889478943096774507901879619126615572857340987048840270037042724498993726579922423002275102654284248835648583479688411053074291159988832772246671253020193551975194139094687769923319020300900098944723192768610998944083584922541461506128772492807073182099911340783898509547636323590221650567025689897747967228101274809501825587359783485601608762975464301339997219253829921544592334699101205474126342784274734929186393521887323034222592

def LocalThree (u : Row) : Prop := 2 * due u ≤ 4 * (earn 2 u : ℤ) + delta Q u

def LocalFour (u : Row) : Prop :=
  (earn 3 u : ℤ) % 2 = 0 ∧
  34 * due u ≤ 9 * (earn 3 u : ℤ) + delta Q u +
    16 * (((earn 3 u : ℤ) + delta P u) / 12)

def allWords : ℕ → (Word → Bool) → Bool
  | 0, f => f []
  | k + 1, f => allWords k (fun w => f (false :: w) && f (true :: w))

def allCuts (f : Row → Bool) (A : Word) : Word → Bool
  | [] => f (.inr (A, []))
  | b :: B => f (.inr (A, b :: B)) && allCuts f (A ++ [b]) B

def test3 (u : Row) : Bool :=
  decide (2 * due u ≤ 4 * (earn 2 u : ℤ) + delta Q u)

def test4 (u : Row) : Bool :=
  decide ((earn 3 u : ℤ) % 2 = 0 ∧
    34 * due u ≤ 9 * (earn 3 u : ℤ) + delta Q u +
    16 * (((earn 3 u : ℤ) + delta P u) / 12))

noncomputable section
open Classical

abbrev Point := EuclideanSpace ℝ (Fin 2)
abbrev Conf (n : ℕ) := Fin n → Point
abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Place (n : ℕ) := Fin n ⊕ (Edge n × Edge n)
abbrev Block (n : ℕ) := Finset (Fin n)
abbrev Family (n : ℕ) := Finset (Block n)
variable {n : ℕ}

def det (v w : Point) : ℝ := v 0 * w 1 - v 1 * w 0
def slope (e v : Point) : ℝ := (e 0 * v 0 + e 1 * v 1) / det e v
def edges (n : ℕ) : Finset (Edge n) := Finset.univ.filter fun p => p.1 < p.2
def ends (p : Edge n) : Block n := {p.1, p.2}
def vec (x : Conf n) (p : Edge n) := x p.2 - x p.1
def along (x : Conf n) (p : Edge n) (t : ℝ) := x p.1 + t • vec x p
def onLine (x : Conf n) (z : Point) (p : Edge n) : Prop :=
  det (vec x p) (z - x p.1) = 0

def GP (x : Conf n) : Prop :=
  Function.Injective x ∧
  (∀ p ∈ edges n, ∀ i ∉ ends p, ¬ onLine x (x i) p) ∧
  ∀ p ∈ edges n, ∀ q ∈ edges n, ∀ u ∈ edges n,
    Disjoint (ends p) (ends q) → Disjoint (ends p) (ends u) →
    Disjoint (ends q) (ends u) → ∀ z, onLine x z p → onLine x z q → ¬ onLine x z u

def timeAt (x : Conf n) (p q : Edge n) : ℝ :=
  det (x q.1 - x p.1) (vec x q) / det (vec x p) (vec x q)

def meet (x : Conf n) (p q : Edge n) : Point := along x p (timeAt x p q)

def Event (x : Conf n) (p q : Edge n) : Prop :=
  Disjoint (ends p) (ends q) ∧ det (vec x p) (vec x q) ≠ 0 ∧
  timeAt x p q ∈ Set.Ioo (0 : ℝ) 1

def events (x : Conf n) (p : Edge n) : Finset (Edge n) := (edges n).filter (Event x p)

def Cross (x : Conf n) (p q : Edge n) : Prop :=
  Event x p q ∧ Event x q p ∧ 0 < det (vec x p) (vec x q)

def crossings (x : Conf n) : Finset (Edge n × Edge n) :=
  (edges n ×ˢ edges n).filter fun c => Cross x c.1 c.2

def places (x : Conf n) : Finset (Place n) := Finset.univ.disjSum (crossings x)

def free (x : Conf n) (z e : Point) (S : Block n) : Prop :=
  (∀ i ∈ S, det e (x i - z) ≠ 0) ∧
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → det (x i - z) (x j - z) ≠ 0

def bit (x : Conf n) (z e : Point) (i : Fin n) := decide (0 < det e (x i - z))
def rankAt (x : Conf n) (z e : Point) (i : Fin n) := slope e (x i - z)

def SortedAt (x : Conf n) (z e : Point) (S : Block n) (l : List (Fin n)) : Prop :=
  l.Nodup ∧ l.toFinset = S ∧ l.Pairwise (fun i j => rankAt x z e j < rankAt x z e i)

def orderAt (x : Conf n) (z e : Point) (S : Block n) :=
  Classical.epsilon (SortedAt x z e S)

def word (x : Conf n) (z e : Point) (S : Block n) : Word :=
  (orderAt x z e S).map (bit x z e)

def refDir (x : Conf n) (i : Fin n) :=
  Classical.epsilon fun e => free x (x i) e (Finset.univ.erase i)

def outgoing (x : Conf n) (i j : Fin n) :=
  word x (x i) (x j - x i) (Finset.univ \ {i,j})

def moving (x : Conf n) (p : Edge n) (t : ℝ) :=
  word x (along x p t) (vec x p) (Finset.univ \ ends p)

def rest (p q : Edge n) : Block n := Finset.univ \ (ends p ∪ ends q)

def splitAtLine (x : Conf n) (p q : Edge n) : Word × Word :=
  let z := meet x p q
  let e := vec x p
  let l := orderAt x z e (rest p q)
  let t := slope e (vec x q)
  ((l.filter fun i => decide (t < rankAt x z e i)).map (bit x z e),
   (l.filter fun i => decide (rankAt x z e i < t)).map (bit x z e))

def step (x : Conf n) (F : Potential) (p q : Edge n) : ℤ :=
  if Event x q p then jump F (splitAtLine x p q).1 (splitAtLine x p q).2 else 0

def center (x : Conf n) : Place n → Point
  | .inl i => x i
  | .inr (p,q) => meet x p q

def fixed : Place n → Family n
  | .inl i => {{i}}
  | .inr (p,q) => {ends p, ends q}

def unused : Place n → Block n
  | .inl i => Finset.univ.erase i
  | .inr (p,q) => rest p q

def axis (x : Conf n) : Place n → Point
  | .inl i => refDir x i
  | .inr (p,_) => vec x p

def row (x : Conf n) : Place n → Row
  | .inl i => .inl (word x (x i) (refDir x i) (Finset.univ.erase i))
  | .inr (p,q) => .inr (splitAtLine x p q)

def flat : Row → Word
  | .inl w => w
  | .inr (A,B) => A ++ B

def depthIndex (k : ℕ) : Place n → ℕ
  | .inl _ => k
  | .inr _ => k - 1

def Hull (x : Conf n) (z : Point) (D : Block n) : Prop :=
  z ∈ convexHull ℝ (x '' (D : Set (Fin n)))

def Covers (M : Family n) (S : Block n) : Prop :=
  (∀ D ∈ M, D.Nonempty) ∧
  (∀ D ∈ M, ∀ E ∈ M, D ≠ E → Disjoint D E) ∧
  ∀ i, i ∈ S ↔ ∃ D ∈ M, i ∈ D

def Tiles (x : Conf n) (z : Point) (S : Block n) (m : ℕ) : Set (Family n) :=
  {M | M.card = m ∧ Covers M S ∧ ∀ D ∈ M, D.card = 3 ∧ Hull x z D}

def Boards (x : Conf n) (r : ℕ) : Set (Family n) :=
  {M | M.card = r ∧ Covers M Finset.univ ∧ ∃ z, ∀ D ∈ M, Hull x z D}

end

end PlaneCount

namespace PlaneCount

theorem sites3 : allWords 6 (fun w => test3 (.inl w)) = true := by decide +kernel
theorem cuts3 : allWords 3 (allCuts test3 []) = true := by decide +kernel
theorem cuts4 : allWords 6 (allCuts test4 []) = true := by decide +kernel

end PlaneCount

namespace PlaneCount

theorem sitesZero : allWords 8 (fun w => test4 (.inl (false :: w))) = true := by
  decide +kernel

end PlaneCount

namespace PlaneCount

theorem sitesOne : allWords 8 (fun w => test4 (.inl (true :: w))) = true := by
  decide +kernel

end PlaneCount

namespace PlaneCount

theorem bar_bar (w : Word) : bar (bar w) = w := by
  simp [bar, List.map_map, Function.comp_def]

theorem table_anti (d : ℕ) : Anti (table d) := by
  intro w
  simp [table, bar_bar]

theorem word_sound {n : ℕ} {f : Word → Bool} (h : allWords n f = true)
    (w : Word) (hw : w.length = n) : f w = true := by
  subst n
  induction w generalizing f with
  | nil => exact h
  | cons b w ih =>
    simp only [List.length_cons, allWords] at h
    have hh := Bool.and_eq_true_iff.mp (ih h)
    cases b
    · exact hh.1
    · exact hh.2

theorem cuts_sound {f : Row → Bool} (L A B : Word)
    (h : allCuts f L (A ++ B) = true) : f (.inr (L ++ A, B)) = true := by
  induction A generalizing L with
  | nil =>
    cases B with
    | nil => simpa [allCuts] using h
    | cons b B =>
      simp [allCuts] at h
      simpa using h.1
  | cons a A ih =>
    simp only [List.cons_append, allCuts, Bool.and_eq_true] at h
    simpa using ih (L ++ [a]) h.2

theorem row_sound {k : ℕ} {f : Row → Bool}
    (hs : ∀ w : Word, w.length = k * 3 → f (.inl w) = true)
    (hc : allWords ((k - 1) * 3) (allCuts f []) = true)
    (u : Row) (hu : Size k u) : f u = true := by
  rcases u with w | ⟨A,B⟩
  · exact hs w hu
  · have he : (A ++ B).length = (k - 1) * 3 := (List.length_append).trans hu
    exact cuts_sound [] A B (word_sound hc (A ++ B) he)

theorem local_three (u : Row) (hu : Size 2 u) : LocalThree u := by
  unfold LocalThree
  exact of_decide_eq_true (row_sound (f := test3) (word_sound sites3) cuts3 u hu)

theorem local_four (u : Row) (hu : Size 3 u) : LocalFour u := by
  unfold LocalFour
  refine of_decide_eq_true (row_sound (k := 3) (f := test4) ?_ cuts4 u hu)
  intro w hw
  rcases w with _ | ⟨b,w⟩
  · contradiction
  have h : w.length = 8 := Nat.succ.inj hw
  cases b
  · exact word_sound sitesZero w h
  · exact word_sound sitesOne w h

end PlaneCount

namespace PlaneCount

theorem pay {α : Type} {k : ℕ} (s : Finset α) (u : α → Row) (hk : k = 2 ∨ k = 3)
    (hs : ∀ i ∈ s, Size k (u i))
    (hd : ∑ i ∈ s, due (u i) = (↑(k * 3 + 1 : ℕ) : ℤ))
    (hb : ∀ F, Anti F → ∑ i ∈ s, delta F (u i) = 0) :
    k.factorial ^ 2 ≤ ∑ i ∈ s, earn k (u i) := by
  have hq := hb Q (table_anti _)
  rcases hk with rfl | rfl
  · have h : ∑ i ∈ s, 2 * due (u i) ≤ ∑ i ∈ s, (4 * (earn 2 (u i) : ℤ) + delta Q (u i)) :=
      Finset.sum_le_sum fun i hi => local_three (u i) (hs i hi)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hd, hq, ← Nat.cast_sum] at h
    change 4 ≤ ∑ i ∈ s, earn 2 (u i)
    omega
  · have hp := hb P (table_anti _)
    have hl := fun i hi => local_four (u i) (hs i hi)
    let b (i : α) : ℤ := earn 3 (u i)
    let g (i : α) := (b i + delta P (u i)) / 12
    have hh : 2 * (∑ i ∈ s, b i / 2) = ∑ i ∈ s, b i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hj : b i % 2 = 0 := (hl i hi).1
      omega
    have hf : 12 * (∑ i ∈ s, g i) ≤ (∑ i ∈ s, b i) + ∑ i ∈ s, delta P (u i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      dsimp only [g]
      omega
    have hr : ∑ i ∈ s, 34 * due (u i) ≤
        ∑ i ∈ s, (9 * b i + delta Q (u i) + 16 * g i) :=
      Finset.sum_le_sum fun i hi => (hl i hi).2
    rw [hp] at hf
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hd, hq] at hr
    have ht : (36 : ℤ) ≤ ∑ i ∈ s, b i := by omega
    dsimp only [b] at ht
    rw [← Nat.cast_sum] at ht
    change 36 ≤ ∑ i ∈ s, earn 3 (u i)
    omega

end PlaneCount

namespace PlaneCount

open Classical
variable {n : ℕ}

namespace Perturb

open Filter Topology
noncomputable section

def path (x y : Conf n) (t : ℝ) : Conf n := x + t • (y - x)

-- A witness at either endpoint suffices to avoid all but finitely many parameters.
def Good (P : Conf n → Prop) : Prop :=
  (∃ x, P x) ∧ ∀ x y, P x ∨ P y → ∀ᶠ t in cofinite, P (path x y t)

theorem goodTrue : Good (n := n) (fun _ => True) :=
  ⟨⟨0, trivial⟩, fun _ _ _ => Eventually.of_forall fun _ => trivial⟩

theorem Good.and {P Q : Conf n → Prop} (hp : Good P) (hq : Good Q) :
    Good (fun x => P x ∧ Q x) := by
  constructor
  · obtain ⟨x,hx⟩ := hp.1
    obtain ⟨y,hy⟩ := hq.1
    obtain ⟨t,ht⟩ := ((hp.2 x y (.inl hx)).and (hq.2 x y (.inr hy))).exists
    exact ⟨path x y t, ht⟩
  · intro x y h
    exact (hp.2 x y (h.imp And.left And.left)).and
      (hq.2 x y (h.imp And.right And.right))

theorem goodIf {C : Prop} {P : Conf n → Prop} (h : C → Good P) :
    Good (fun x => C → P x) := by
  by_cases hc : C
  · simpa only [hc, true_implies] using h hc
  · simpa only [hc, false_implies] using (goodTrue (n := n))

theorem goodAll {α : Type} [Fintype α] {P : α → Conf n → Prop} (h : ∀ i, Good (P i)) :
    Good (fun x => ∀ i, P i x) := by
  have aux (s : Finset α) : Good (fun x => ∀ i ∈ s, P i x) := by
    induction s using Finset.induction_on with
    | empty => simpa using (goodTrue (n := n))
    | @insert i s _ ih =>
      simpa only [Finset.forall_mem_insert] using (h i).and ih
  simpa using aux Finset.univ

theorem Good.inOpen {P : Conf n → Prop} (h : Good P)
    (U : Set (Conf n)) (hu : IsOpen U) (hne : U.Nonempty) : ∃ y ∈ U, P y := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨y,hy⟩ := h.1
  have hc : Continuous (path x y) := continuous_const.add (continuous_id.smul continuous_const)
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), path x y t ∈ U :=
    hc.continuousAt.eventually (hu.eventually_mem (by simpa [path] using hx))
  obtain ⟨t,ht,hp⟩ := ((he.filter_mono nhdsWithin_le_nhds).and
    ((h.2 x y (.inr hy)).filter_mono (nhdsNE_le_cofinite 0))).exists
  exact ⟨path x y t,ht,hp⟩

def Poly (f : Conf n → ℝ) : Prop :=
  ∀ x y, ∃ p : Polynomial ℝ, ∀ t, p.eval t = f (path x y t)

theorem Poly.good {f : Conf n → ℝ} (hf : Poly f) (h : ∃ x, f x ≠ 0) :
    Good (fun x => f x ≠ 0) := by
  refine ⟨h, ?_⟩
  intro x y hxy
  obtain ⟨p,hp⟩ := hf x y
  have hn : p ≠ 0 := by
    intro he
    subst p
    rcases hxy with hx | hy
    · exact hx (by simpa [path] using (hp 0).symm)
    · exact hy (by simpa [path, add_comm] using (hp 1).symm)
  refine (Polynomial.finite_setOfPred_isRoot hn).eventually_cofinite_notMem.mono ?_
  intro t ht hzero
  exact ht (show p.eval t = 0 from (hp t).trans hzero)

theorem Poly.add {f g : Conf n → ℝ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x + g x) := by
  intro x y
  obtain ⟨p,hp⟩ := hf x y
  obtain ⟨q,hq⟩ := hg x y
  exact ⟨p + q, fun t => by rw [Polynomial.eval_add, hp, hq]⟩

theorem Poly.sub {f g : Conf n → ℝ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x - g x) := by
  intro x y
  obtain ⟨p,hp⟩ := hf x y
  obtain ⟨q,hq⟩ := hg x y
  exact ⟨p - q, fun t => by rw [Polynomial.eval_sub, hp, hq]⟩

theorem Poly.mul {f g : Conf n → ℝ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x * g x) := by
  intro x y
  obtain ⟨p,hp⟩ := hf x y
  obtain ⟨q,hq⟩ := hg x y
  exact ⟨p * q, fun t => by rw [Polynomial.eval_mul, hp, hq]⟩

def PolyPoint (v : Conf n → Point) : Prop := ∀ k, Poly (fun x => v x k)

theorem site (i : Fin n) : PolyPoint (fun x => x i) := by
  intro k x y
  refine ⟨Polynomial.C (x i k) + Polynomial.X * Polynomial.C (y i k - x i k), ?_⟩
  intro t
  simp [path]

theorem diff (i j : Fin n) : PolyPoint (fun x => x i - x j) :=
  fun k => (site i k).sub (site j k)

theorem PolyPoint.detPoly {v w : Conf n → Point} (hv : PolyPoint v) (hw : PolyPoint w) :
    Poly (fun x => det (v x) (w x)) :=
  ((hv 0).mul (hw 1)).sub ((hv 1).mul (hw 0))

def tri (x : Conf n) (p q u : Edge n) : ℝ :=
  det (vec x p) (x p.1) * det (vec x q) (vec x u) +
  det (vec x q) (x q.1) * det (vec x u) (vec x p) +
  det (vec x u) (x u.1) * det (vec x p) (vec x q)

theorem triPoly (p q u : Edge n) : Poly (fun x => tri x p q u) := by
  have v (e : Edge n) : PolyPoint (fun x => vec x e) := diff e.2 e.1
  have term (a b c : Edge n) := ((v a).detPoly (site a.1)).mul ((v b).detPoly (v c))
  exact ((term p q u).add (term q u p)).add (term u p q)

theorem triZero (x : Conf n) (p q u : Edge n) (z : Point) (hp : onLine x z p)
    (hq : onLine x z q) (hu : onLine x z u) : tri x p q u = 0 := by
  have h (a : Edge n) (ha : onLine x z a) : det (vec x a) (x a.1) = det (vec x a) z := by
    have he : det (vec x a) z - det (vec x a) (x a.1) = det (vec x a) (z - x a.1) := by
      simp only [det, PiLp.sub_apply]
      ring
    exact (sub_eq_zero.mp (he.trans ha)).symm
  rw [tri, h p hp, h q hq, h u hu]
  unfold det
  ring

def a : Point := !₂[1,0]
def b : Point := !₂[0,1]

theorem goodPairs : Good (n := n) (fun x => ∀ i j, i ≠ j → x i 0 - x j 0 ≠ 0) := by
  refine goodAll fun i => goodAll fun j => goodIf fun hij => ?_
  refine ((site i 0).sub (site j 0)).good ⟨fun k => if k = i then a else 0, ?_⟩
  simp [hij.symm, a]

theorem distinct {p : Edge n} (hp : p ∈ edges n) : p.1 ≠ p.2 :=
  ne_of_lt (Finset.mem_filter.mp hp).2

theorem goodLines : Good (n := n) (fun x => ∀ p ∈ edges n, ∀ i ∉ ends p,
    det (vec x p) (x i - x p.1) ≠ 0) := by
  refine goodAll fun p => goodIf fun hp => goodAll fun i => goodIf fun hi => ?_
  have h : i ≠ p.1 ∧ i ≠ p.2 := by simpa [ends] using hi
  refine ((diff p.2 p.1).detPoly (diff i p.1)).good
    ⟨fun k => if k = p.2 then a else if k = i then b else 0, ?_⟩
  simp [distinct hp, h.1.symm, h.2, det, a, b]

theorem outside {p q : Edge n} (h : Disjoint (ends p) (ends q)) :
    p.1 ∉ ends q ∧ p.2 ∉ ends q :=
  ⟨Finset.disjoint_left.mp h (by simp [ends]), Finset.disjoint_left.mp h (by simp [ends])⟩

theorem goodTriples : Good (n := n) (fun x =>
    ∀ p ∈ edges n, ∀ q ∈ edges n, ∀ u ∈ edges n,
    Disjoint (ends p) (ends q) → Disjoint (ends p) (ends u) →
    Disjoint (ends q) (ends u) → tri x p q u ≠ 0) := by
  refine goodAll fun p => goodIf fun hp => goodAll fun q => goodIf fun hq =>
    goodAll fun u => goodIf fun hu => goodIf fun hpq => goodIf fun hpu => goodIf fun hqu => ?_
  let y : Conf n := fun i =>
    if i ∈ ends p then (if i = p.1 then 0 else a)
    else if i ∈ ends q then (if i = q.1 then 0 else b)
    else if i = u.1 then a else b
  refine (triPoly p q u).good ⟨y, ?_⟩
  have yp : y p.1 = 0 ∧ y p.2 = a := by simp [y, ends, (distinct hp).symm]
  have yq : y q.1 = 0 ∧ y q.2 = b := by
    simp only [y, if_neg (outside hpq.symm).1, if_neg (outside hpq.symm).2]
    simp [ends, (distinct hq).symm]
  have yu : y u.1 = a ∧ y u.2 = b := by
    simp [y, (outside hpu.symm).1, (outside hpu.symm).2,
      (outside hqu.symm).1, (outside hqu.symm).2, (distinct hu).symm]
  simp [tri, vec, yp.1, yp.2, yq.1, yq.2, yu.1, yu.2, det, a, b]

end
end Perturb

theorem generic_in_open (U : Set (Conf n)) (hu : IsOpen U) (hne : U.Nonempty) :
    ∃ y ∈ U, GP y := by
  obtain ⟨y,hy,hij,hl,ht⟩ :=
    (Perturb.goodPairs.and (Perturb.goodLines.and Perturb.goodTriples)).inOpen U hu hne
  refine ⟨y,hy,?_,hl,?_⟩
  · intro i j he
    by_contra hne'
    exact hij i j hne' (by rw [he, sub_self])
  · intro p hp q hq u hu' hpq hpu hqu z hz hz' hz''
    exact ht p hp q hq u hu' hpq hpu hqu (Perturb.triZero y p q u z hz hz' hz'')

open Filter Topology

namespace SweepSum

noncomputable def past {α : Type} (s : Finset α) (t : α → ℝ) (j : α → ℤ) (v : ℝ) :=
  ∑ a ∈ s, if t a < v then j a else 0

theorem near {α : Type} (s : Finset α) (t : α → ℝ) (j : α → ℤ) (v : ℝ)
    (h : ∀ a ∈ s, t a ≠ v) : ∀ᶠ u in 𝓝 v, past s t j u = past s t j v := by
  have he : ∀ᶠ u in 𝓝 v, ∀ a ∈ s, (t a < u ↔ t a < v) := by
    apply (eventually_all_finset s).mpr
    intro a ha
    rcases lt_or_gt_of_ne (h a ha) with hl | hg
    · exact (eventually_gt_nhds hl).mono fun _ hu => iff_of_true hu hl
    · exact (eventually_lt_nhds hg).mono fun _ hu =>
        iff_of_false (not_lt.mpr hu.le) (not_lt.mpr hg.le)
  exact he.mono fun _ hu => Finset.sum_congr rfl fun a ha => by simp only [hu a ha]

-- If the corrected function is constant on a punctured neighborhood, its
-- punctured limit is constant on a full neighborhood, including the center.
theorem fill (f : ℝ → ℤ) (v : ℝ) (c : ℤ) (h : ∀ᶠ u in 𝓝[≠] v, f u = c) :
    ContinuousAt (fun w => limUnder (𝓝[≠] w) f) v := by
  have he : ∀ᶠ u in 𝓝 v, u ≠ v → f u = c := eventually_nhdsWithin_iff.mp h
  have hl : ∀ᶠ w in 𝓝 v, limUnder (𝓝[≠] w) f = c := by
    refine he.eventually_nhds.mono fun w hw => ?_
    have hn := (eventually_cofinite_ne v).filter_mono (nhdsNE_le_cofinite w)
    have hf : ∀ᶠ u in 𝓝[≠] w, f u = c :=
      ((hw.filter_mono nhdsWithin_le_nhds).and hn).mono fun _ hu => hu.1 hu.2
    exact (tendsto_nhds_of_eventually_eq hf).limUnder_eq
  exact EventuallyEq.continuousAt hl

end SweepSum

open SweepSum

theorem telescope {α : Type} (s : Finset α) (t : α → ℝ) (g : ℝ → ℤ) (j : α → ℤ)
    (hin : ∀ a ∈ s, t a ∈ Set.Ioo (0 : ℝ) 1) (hi : Set.InjOn t (s : Set α))
    (hr : ∀ v ∈ Set.Icc (0 : ℝ) 1, (∀ a ∈ s, t a ≠ v) →
      ∃ d : ℝ, 0 < d ∧ ∀ u ∈ Set.Ioo (v-d) (v+d), g u = g v)
    (hj : ∀ a ∈ s, ∃ L R : ℤ, R - L = j a ∧ ∃ d : ℝ, 0 < d ∧
      (∀ u ∈ Set.Ioo (t a-d) (t a), g u = L) ∧
      (∀ u ∈ Set.Ioo (t a) (t a+d), g u = R)) :
    g 1 - g 0 = ∑ a ∈ s, j a := by
  let f (v : ℝ) := g v - past s t j v
  let H (v : ℝ) := limUnder (𝓝[≠] v) f
  have regular (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) (hne : ∀ a ∈ s, t a ≠ v) :
      ∀ᶠ u in 𝓝[≠] v, f u = f v := by
    obtain ⟨d,hd,hg⟩ := hr v hv hne
    have hd' : ∀ᶠ u in 𝓝 v, u ∈ Set.Ioo (v-d) (v+d) :=
      Ioo_mem_nhds (sub_lt_self _ hd) (lt_add_of_pos_right _ hd)
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact (hd'.and (near s t j v hne)).mono fun u hu => by
      simp only [f, hg u hu.1, hu.2]
  have hc : ContinuousOn H (Set.Icc (0 : ℝ) 1) := by
    intro v hv
    apply ContinuousAt.continuousWithinAt
    by_cases he : ∃ a ∈ s, t a = v
    · obtain ⟨a,ha,rfl⟩ := he
      obtain ⟨L,R,hjump,d,hd,hL,hR⟩ := hj a ha
      have hn : ∀ b ∈ s.erase a, t b ≠ t a := by
        intro b hb heq
        obtain ⟨hne,hbs⟩ := Finset.mem_erase.mp hb
        exact hne (hi hbs ha heq)
      have hd' : ∀ᶠ u in 𝓝 (t a), u ∈ Set.Ioo (t a-d) (t a+d) :=
        Ioo_mem_nhds (sub_lt_self _ hd) (lt_add_of_pos_right _ hd)
      have hs (u : ℝ) : past s t j u =
          (if t a < u then j a else 0) + past (s.erase a) t j u :=
        (Finset.add_sum_erase s (fun b => if t b < u then j b else 0) ha).symm
      apply fill f (t a) (L - past (s.erase a) t j (t a))
      apply eventually_nhdsWithin_iff.mpr
      refine (hd'.and (near (s.erase a) t j (t a) hn)).mono ?_
      intro u hu hne
      change u ≠ t a at hne
      change g u - past s t j u = _
      rw [hs u, hu.2]
      rcases lt_or_gt_of_ne hne with hl | hr'
      · rw [if_neg (not_lt.mpr hl.le), zero_add, hL u ⟨hu.1.1,hl⟩]
      · rw [if_pos hr', hR u ⟨hr',hu.1.2⟩]
        omega
    · exact fill f v (f v) (regular v hv fun a ha h => he ⟨a,ha,h⟩)
  have h₀ : H 0 = f 0 :=
    (tendsto_nhds_of_eventually_eq (regular 0 (Set.left_mem_Icc.mpr zero_le_one)
      fun a ha => (hin a ha).1.ne')).limUnder_eq
  have h₁ : H 1 = f 1 :=
    (tendsto_nhds_of_eventually_eq (regular 1 (Set.right_mem_Icc.mpr zero_le_one)
      fun a ha => (hin a ha).2.ne)).limUnder_eq
  have p₀ : past s t j 0 = 0 :=
    Finset.sum_eq_zero fun a ha => if_neg (not_lt.mpr (hin a ha).1.le)
  have p₁ : past s t j 1 = ∑ a ∈ s, j a :=
    Finset.sum_congr rfl fun a ha => if_pos (hin a ha).2
  have h : H 0 = H 1 := isPreconnected_Icc.constant hc
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  rw [h₀,h₁] at h
  simp only [f, p₀, p₁] at h
  omega

end PlaneCount

namespace PlaneCount

open Classical
variable {n : ℕ}

private theorem pxb_cross {x : Conf n} {p q : Edge n}
    (h : Sum.inr (p, q) ∈ places x) :
    p ∈ edges n ∧ q ∈ edges n ∧ Disjoint (ends p) (ends q) ∧
      0 < det (vec x p) (vec x q) := by
  have hc : (p, q) ∈ crossings x := Finset.inr_mem_disjSum.mp h
  obtain ⟨he, hd⟩ := Finset.mem_filter.mp hc
  obtain ⟨hp, hq⟩ := Finset.mem_product.mp he
  exact ⟨hp, hq, hd.1.1, hd.2.2⟩

private theorem pxb_two {p : Edge n} (hp : p ∈ edges n) : (ends p).card = 2 :=
  Finset.card_pair (ne_of_lt (show p.1 < p.2 from (Finset.mem_filter.mp hp).2))

private theorem pxb_fixed_two {x : Conf n} {p q : Edge n}
    (h : Sum.inr (p, q) ∈ places x) : (fixed (.inr (p, q))).card = 2 := by
  have hd := (pxb_cross h).2.2.1
  apply Finset.card_pair
  intro he
  have hi : p.1 ∈ ends p := by simp [ends]
  exact Finset.disjoint_left.mp hd hi (he ▸ hi)

theorem unused_card (k : ℕ) (hk : 2 ≤ k) (x : Conf (k * 3 + 1))
    (a : Place (k * 3 + 1)) (ha : a ∈ places x) :
    (unused a).card = depthIndex k a * 3 := by
  rcases a with i | ⟨p, q⟩
  · simp [unused, depthIndex]
  · obtain ⟨hp, hq, hd, _⟩ := pxb_cross ha
    rw [unused, rest, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hd,
      pxb_two hp, pxb_two hq, depthIndex]
    omega

private theorem pxb_fixed_covers {x : Conf n} {a : Place n} (ha : a ∈ places x) :
    Covers (fixed a) (Finset.univ \ unused a) := by
  rcases a with i | ⟨p, q⟩
  · simp [Covers, fixed, unused]
  · have hd := (pxb_cross ha).2.2.1
    have hn (e : Edge n) : (ends e).Nonempty := Finset.insert_nonempty _ _
    simp [Covers, fixed, unused, rest, hn, hd, hd.symm]

private theorem pxb_join {F M : Family n} {S : Block n}
    (hf : Covers F (Finset.univ \ S)) (hm : Covers M S) :
    Disjoint F M ∧ Covers (F ∪ M) Finset.univ := by
  have hd (D) (hD : D ∈ F) (E) (hE : E ∈ M) : Disjoint D E := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have ht := (hf.2.2 i).mpr ⟨D, hD, hi⟩
    exact (Finset.mem_sdiff.mp ht).2 ((hm.2.2 i).mpr ⟨E, hE, hj⟩)
  refine ⟨Finset.disjoint_left.mpr ?_, ?_, ?_, ?_⟩
  · intro D hD hE
    obtain ⟨i, hi⟩ := hf.1 D hD
    exact Finset.disjoint_left.mp (hd D hD D hE) hi hi
  · intro D hD
    exact (Finset.mem_union.mp hD).elim (hf.1 D) (hm.1 D)
  · intro D hD E hE hne
    rcases Finset.mem_union.mp hD with h | h <;> rcases Finset.mem_union.mp hE with g | g
    · exact hf.2.1 D h E g hne
    · exact hd D h E g
    · exact (hd E g D h).symm
    · exact hm.2.1 D h E g hne
  · intro i
    refine ⟨fun hi => ?_, fun _ => Finset.mem_univ _⟩
    by_cases h : i ∈ S
    · obtain ⟨D, hD, hiD⟩ := (hm.2.2 i).mp h
      exact ⟨D, Finset.mem_union_right _ hD, hiD⟩
    · obtain ⟨D, hD, hiD⟩ := (hf.2.2 i).mp (Finset.mem_sdiff.mpr ⟨hi, h⟩)
      exact ⟨D, Finset.mem_union_left _ hD, hiD⟩

theorem complete_board (k : ℕ) (hk : 2 ≤ k) (x : Conf n) (a : Place n)
    (ha : a ∈ places x) (hf : ∀ D ∈ fixed a, Hull x (center x a) D)
    (M : Family n) (hm : M ∈ Tiles x (center x a) (unused a) (depthIndex k a)) :
    fixed a ∪ M ∈ Boards x (k + 1) := by
  obtain ⟨hd, hc⟩ := pxb_join (pxb_fixed_covers ha) hm.2.1
  refine ⟨?_, hc, center x a, ?_⟩
  · rw [Finset.card_union_of_disjoint hd, hm.1]
    rcases a with i | ⟨p, q⟩
    · rw [fixed, Finset.card_singleton, depthIndex, Nat.add_comm]
    · rw [pxb_fixed_two ha, depthIndex]
      omega
  · intro D hD
    exact (Finset.mem_union.mp hD).elim (hf D) (fun h => (hm.2.2 D h).2)

private theorem pxb_pair {α : Type} [DecidableEq α] {u v s t : α}
    (h : ({u, v} : Finset α) = {s, t}) : u = s ∧ v = t ∨ u = t ∧ v = s := by
  apply Set.pair_eq_pair_iff.mp
  rw [← Finset.coe_pair, h, Finset.coe_pair]

private theorem pxb_edge_eq {p q : Edge n} (hp : p ∈ edges n) (hq : q ∈ edges n)
    (he : ends p = ends q) : p = q := by
  rcases pxb_pair he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Prod.ext h₁ h₂
  · have h : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    rw [h₁, h₂] at h
    exact (lt_asymm h (Finset.mem_filter.mp hq).2).elim

private theorem pxb_fixed_inj {x : Conf n} {a b : Place n} (ha : a ∈ places x)
    (hb : b ∈ places x) (he : fixed a = fixed b) : a = b := by
  rcases a with i | ⟨p, q⟩ <;> rcases b with j | ⟨u, v⟩
  · simp only [fixed, Finset.singleton_inj] at he
    rw [he]
  · have h := congrArg Finset.card he
    rw [pxb_fixed_two hb, fixed, Finset.card_singleton] at h
    contradiction
  · have h := congrArg Finset.card he
    rw [pxb_fixed_two ha, fixed, Finset.card_singleton] at h
    contradiction
  · obtain ⟨hp, hq, _, hpq⟩ := pxb_cross ha
    obtain ⟨hu, hv, _, huv⟩ := pxb_cross hb
    rcases pxb_pair he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [pxb_edge_eq hp hu h₁, pxb_edge_eq hq hv h₂]
    · rw [← pxb_edge_eq hp hv h₁, ← pxb_edge_eq hq hu h₂] at huv
      rw [det, mul_comm (vec x q 0), mul_comm (vec x q 1)] at huv
      exact (lt_asymm (sub_pos.mp hpq) (sub_pos.mp huv)).elim

private theorem pxb_extract {x : Conf n} {a : Place n} {M : Family n}
    (ha : a ∈ places x) (hm : ∀ D ∈ M, D.card = 3) :
    (fixed a ∪ M).filter (fun D => D.card ≠ 3) = fixed a ∧
    (fixed a ∪ M).filter (fun D => D.card = 3) = M := by
  have hf : ∀ D ∈ fixed a, D.card ≠ 3 := by
    rcases a with i | ⟨p, q⟩
    · simp [fixed]
    · obtain ⟨hp, hq, _⟩ := pxb_cross ha
      simp [fixed, pxb_two hp, pxb_two hq]
  constructor
  · ext D
    rw [Finset.mem_filter, Finset.mem_union]
    exact ⟨fun h => h.1.resolve_right (fun g => h.2 (hm D g)),
      fun h => ⟨Or.inl h, hf D h⟩⟩
  · ext D
    rw [Finset.mem_filter, Finset.mem_union]
    exact ⟨fun h => h.1.resolve_left (fun g => hf D g h.2),
      fun h => ⟨Or.inr h, hm D h⟩⟩

theorem recover (k : ℕ) (x : Conf n)
    (a : Place n) (ha : a ∈ places x) (M : Family n)
    (hm : M ∈ Tiles x (center x a) (unused a) (depthIndex k a))
    (b : Place n) (hb : b ∈ places x) (N : Family n)
    (hn : N ∈ Tiles x (center x b) (unused b) (depthIndex k b))
    (he : fixed a ∪ M = fixed b ∪ N) : a = b ∧ M = N := by
  obtain ⟨hfa, hma⟩ := pxb_extract (M := M) ha fun D h => (hm.2.2 D h).1
  obtain ⟨hfb, hnb⟩ := pxb_extract (M := N) hb fun D h => (hn.2.2 D h).1
  rw [he] at hfa hma
  exact ⟨pxb_fixed_inj ha hb (hfa.symm.trans hfb), hma.symm.trans hnb⟩

end PlaneCount

namespace PlaneCount

open OMA.S_sierksma_tverberg_partitions_conjecture
open Classical
variable {n : ℕ}

-- Keep weights indexed by labels even when several labels have the same image.
private theorem pxb_weights (x : Conf n) (D : Block n) (z : Point) :
    Hull x z D ↔ ∃ w : stdSimplex ℝ ↥D, ∑ a : ↥D, w.val a • x a.val = z := by
  let L : (↥D → ℝ) →ₗ[ℝ] Point :=
    { toFun := fun w => ∑ a : ↥D, w a • x a.val
      map_add' := by
        intro u v
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro c w
        simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_assoc] }
  have he : L '' stdSimplex ℝ ↥D = convexHull ℝ (x '' (D : Set (Fin n))) := by
    rw [← convexHull_basis_eq_stdSimplex, LinearMap.image_convexHull,
      ← Set.range_comp, Set.image_eq_range x]
    apply congrArg (convexHull ℝ)
    apply congrArg Set.range
    funext i
    change (∑ a : ↥D, (if i = a then (1 : ℝ) else 0) • x a.val) = x i.val
    simp [ite_smul]
  rw [Hull, ← he]
  constructor
  · rintro ⟨w, hw, h⟩
    exact ⟨⟨w, hw⟩, h⟩
  · rintro ⟨w, h⟩
    exact ⟨w.val, w.property, h⟩

private theorem pxb_common_closed {r : ℕ} (P : Fin r → Block n) :
    IsClosed {x : Conf n | ∃ z, ∀ i, Hull x z (P i)} := by
  let W := (i : Fin r) → stdSimplex ℝ ↥(P i)
  let f (i : Fin r) (p : Conf n × W) :=
    ∑ a : ↥(P i), (p.2 i).val a • p.1 a.val
  have hc (i : Fin r) : Continuous (f i) := by
    apply continuous_finsetSum
    intro a _
    have hw : Continuous (fun p : Conf n × W => p.2 i) :=
      continuous_pi_iff.mp (show Continuous (Prod.snd : Conf n × W → W) from continuous_snd) i
    have hx : Continuous (fun p : Conf n × W => p.1 a.val) :=
      continuous_pi_iff.mp (show Continuous (Prod.fst : Conf n × W → Conf n) from
        continuous_fst) a.val
    exact (continuous_pi_iff.mp hw.subtype_val a).smul hx
  let S := {p : Conf n × W | ∀ i j, f i p = f j p}
  have hs : IsClosed S := by
    unfold S
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (hc i) (hc j)
  have he : {x : Conf n | ∃ z, ∀ i, Hull x z (P i)} = Prod.fst '' S := by
    ext x
    constructor
    · rintro ⟨z, hz⟩
      choose w hw using fun i => (pxb_weights x (P i) z).mp (hz i)
      exact ⟨(x, w), fun i j => (hw i).trans (hw j).symm, rfl⟩
    · rintro ⟨⟨y, w⟩, hw, rfl⟩
      cases isEmpty_or_nonempty (Fin r) with
      | inl h => exact ⟨0, fun i => isEmptyElim i⟩
      | inr h =>
        obtain ⟨j⟩ := h
        exact ⟨f j (y, w), fun i => (pxb_weights y (P i) _).mpr ⟨w i, hw i j⟩⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace S hs

private theorem pxb_code_closed {r : ℕ} (P : Fin r → Block n) :
    IsClosed {x : Conf n | P ∈ tverbergPartitionSet (r := r) x} := by
  simp only [tverbergPartitionSet, IsTverbergPartition, Set.ofPred_and]
  exact isClosed_const.inter (isClosed_const.inter (isClosed_const.inter (pxb_common_closed P)))

theorem stable (x : Conf n) (r : ℕ) :
    ∃ U : Set (Conf n), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, tverbergPartitionSet (r := r) y ⊆ tverbergPartitionSet (r := r) x := by
  let bad := (tverbergPartitionSet (r := r) x)ᶜ
  let V (P : Fin r → Block n) := {y : Conf n | P ∈ tverbergPartitionSet (r := r) y}ᶜ
  refine ⟨⋂ P ∈ bad, V P, (Set.toFinite bad).isOpen_biInter
    (fun P _ => (pxb_code_closed P).isOpen_compl), ?_, ?_⟩
  · exact Set.mem_iInter₂.mpr fun _ h => h
  · intro y hy P hp
    by_contra h
    exact (Set.mem_iInter₂.mp hy P h) hp

end PlaneCount

namespace PlaneCount

theorem rank_formula (e v w : Point) (hv : det e v ≠ 0) (hw : det e w ≠ 0) :
    (slope e v - slope e w) * det e v * det e w =
      (e 0 ^ 2 + e 1 ^ 2) * det v w := by
  rw [sub_mul, sub_mul, mul_right_comm (slope e w)]
  unfold slope
  rw [div_mul_cancel₀ _ hv, div_mul_cancel₀ _ hw]
  unfold det
  ring

theorem rank_coeff_pos (e v : Point) (hv : det e v ≠ 0) :
    0 < e 0 ^ 2 + e 1 ^ 2 := by
  by_cases h : e 0 = 0
  · have h' : e 1 ≠ 0 := fun he => hv (by simp [det, h, he])
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h')
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)

theorem slope_eq_iff_det (e v w : Point) (hv : det e v ≠ 0) (hw : det e w ≠ 0) :
    slope e v = slope e w ↔ det v w = 0 := by
  have h := congrArg (fun a : ℝ => a = 0) (rank_formula e v w hv hw)
  simpa only [mul_eq_zero, hv, hw, (rank_coeff_pos e v hv).ne', or_false,
    false_or, sub_eq_zero, eq_iff_iff] using h

theorem slope_neg_axis (e v : Point) : slope (-e) v = slope e v := by
  have h : det (-e) v = -det e v := by simp [det, neg_mul, sub_eq_add_neg, add_comm]
  rw [slope, slope, h]
  simp only [PiLp.neg_apply, neg_mul, ← neg_add, neg_div_neg_eq]

variable {n : ℕ}

theorem rankAt_ne_iff_det (x : Conf n) (z e : Point) (i j : Fin n)
    (hi : det e (x i - z) ≠ 0) (hj : det e (x j - z) ≠ 0) :
    rankAt x z e i ≠ rankAt x z e j ↔ det (x i - z) (x j - z) ≠ 0 :=
  not_congr (slope_eq_iff_det e _ _ hi hj)

theorem free.rank_ne {x : Conf n} {z e : Point} {S : Block n} (hf : free x z e S)
    {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
    rankAt x z e i ≠ rankAt x z e j :=
  (rankAt_ne_iff_det x z e i j (hf.1 i hi) (hf.1 j hj)).mpr (hf.2 i hi j hj hne)

end PlaneCount

namespace PlaneCount

open Classical
variable {n : ℕ}

theorem sorted_spec (x : Conf n) (z e : Point) (S : Block n) (h : free x z e S) :
    SortedAt x z e S (orderAt x z e S) ∧
      ∀ l, SortedAt x z e S l → orderAt x z e S = l := by
  let r := rankAt x z e
  let cmp (i j : Fin n) := decide (r j ≤ r i)
  have ht : ∀ i j k, cmp i j → cmp j k → cmp i k := by
    simp only [cmp, decide_eq_true_eq]
    exact fun i j k hij hjk => hjk.trans hij
  have hc : ∀ i j, cmp i j || cmp j i := by
    simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]
    exact fun i j => le_total _ _
  have he : ∃ l, SortedAt x z e S l := by
    let l := S.toList.mergeSort cmp
    have hp : l.Perm S.toList := List.mergeSort_perm _ _
    have hn := hp.symm.nodup S.nodup_toList
    have hl : l.toFinset = S :=
      (List.toFinset_eq_of_perm _ _ hp).trans S.toList_toFinset
    refine ⟨l, hn, hl, ?_⟩
    have hmem (a : Fin n) (ha : a ∈ l) : a ∈ S := by
      rw [← hl, List.mem_toFinset]
      exact ha
    have hw : l.Pairwise (fun i j => r j ≤ r i) :=
      (List.pairwise_mergeSort (le := cmp) ht hc S.toList).imp fun hle => of_decide_eq_true hle
    have hd : l.Pairwise (· ≠ ·) := hn
    exact (hw.and hd).imp_of_mem fun {i j} hi hj hij =>
      lt_of_le_of_ne hij.1 (h.rank_ne (hmem i hi) (hmem j hj) hij.2).symm
  have ho : SortedAt x z e S (orderAt x z e S) := epsilon_spec he
  refine ⟨ho, fun l hl => ?_⟩
  have hp := List.perm_of_nodup_nodup_toFinset_eq ho.1 hl.1 (ho.2.1.trans hl.2.1.symm)
  exact hp.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => (lt_asymm h₁ h₂).elim) ho.2.2 hl.2.2

theorem split_rank_list {α : Type} (r : α → ℝ) (t : ℝ) (l : List α)
    (hl : l.Pairwise (fun i j => r j < r i)) (ht : ∀ i ∈ l, r i ≠ t) :
    l.filter (fun i => decide (t < r i)) ++ l.filter (fun i => decide (r i < t)) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp hl
    rcases lt_or_gt_of_ne (ht a (by simp)) with h | h
    · have hn : l.filter (fun i => decide (t < r i)) = [] :=
        List.filter_eq_nil_iff.mpr fun i hi hh =>
          (lt_trans (ha i hi) h).not_gt (of_decide_eq_true hh)
      have hy : l.filter (fun i => decide (r i < t)) = l :=
        List.filter_eq_self.mpr fun i hi => decide_eq_true (lt_trans (ha i hi) h)
      simp [h, h.not_gt, hn, hy]
    · have htail := ih hl fun i hi => ht i (List.mem_cons_of_mem _ hi)
      simp [h, h.not_gt, htail]

theorem split_join (x : Conf n) (p q : Edge n)
    (hs : free x (meet x p q) (vec x p) (rest p q))
    (ht : ∀ i ∈ rest p q, rankAt x (meet x p q) (vec x p) i ≠ slope (vec x p) (vec x q)) :
    (splitAtLine x p q).1 ++ (splitAtLine x p q).2 =
      word x (meet x p q) (vec x p) (rest p q) := by
  obtain ⟨_,he,hp⟩ := (sorted_spec _ _ _ _ hs).1
  have hl := split_rank_list _ (slope (vec x p) (vec x q)) _ hp
    (by intro i hi; apply ht; rw [← he, List.mem_toFinset]; exact hi)
  unfold splitAtLine word
  rw [← List.map_append, hl]

theorem free.neg_axis {x : Conf n} {z e : Point} {S : Block n} (hf : free x z e S) :
    free x z (-e) S := by
  refine ⟨fun i hi => ?_, hf.2⟩
  have h : det (-e) (x i - z) = -det e (x i - z) := by
    simp [det, neg_mul, sub_eq_add_neg, add_comm]
  rw [h]
  exact neg_ne_zero.mpr (hf.1 i hi)

theorem word_neg_axis (x : Conf n) (z e : Point) (S : Block n) (hf : free x z e S) :
    word x z (-e) S = bar (word x z e S) := by
  have ho := (sorted_spec _ _ _ _ hf).1
  have hp : SortedAt x z (-e) S (orderAt x z e S) := by
    simpa only [SortedAt, rankAt, slope_neg_axis] using ho
  unfold word bar
  rw [(sorted_spec _ _ _ _ hf.neg_axis).2 _ hp, List.map_map]
  apply List.map_congr_left
  intro i hi
  have hn := hf.1 i (by rw [← ho.2.1, List.mem_toFinset]; exact hi)
  have hd : det (-e) (x i - z) = -det e (x i - z) := by
    simp [det, neg_mul, sub_eq_add_neg, add_comm]
  rcases lt_or_gt_of_ne hn with h | h <;> simp [bit, hd, h, h.not_gt]

end PlaneCount

namespace PlaneCount

variable {n : ℕ}

private theorem pxc_pos_mul {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    0 < a * b ↔ (0 < a ↔ 0 < b) := by
  rcases lt_or_gt_of_ne ha with h | h <;> rcases lt_or_gt_of_ne hb with k | k <;>
    simp [mul_pos_iff, h, k, h.not_gt, k.not_gt]

theorem slope_lt_iff_bits (e v w : Point) (hv : det e v ≠ 0) (hw : det e w ≠ 0)
    (hd : det v w ≠ 0) :
    slope e w < slope e v ↔ (0 < det v w ↔ decide (0 < det e v) = decide (0 < det e w)) := by
  have hn := (slope_eq_iff_det e v w hv hw).not.mpr hd
  rw [decide_eq_decide, iff_left_comm, ← mul_pos_iff_of_pos_left (rank_coeff_pos e v hv),
    ← rank_formula e v w hv hw, mul_assoc, pxc_pos_mul (sub_ne_zero.mpr hn) (mul_ne_zero hv hw),
    sub_pos, pxc_pos_mul hv hw]

private theorem pxc_pivot (e f v : Point) (hp : 0 < det e f)
    (hv : det e v ≠ 0) (hf : det f v ≠ 0) :
    (slope e v < slope e f ↔ decide (0 < det f v) = decide (0 < det e v)) ∧
    (slope f v < slope f e ↔ decide (0 < det f v) ≠ decide (0 < det e v)) := by
  have hn : det f e < 0 := by
    rw [show det f e = -det e f by unfold det; ring]
    exact neg_neg_of_pos hp
  rw [slope_lt_iff_bits e f v hp.ne' hv hf, slope_lt_iff_bits f e v hn.ne hf hv]
  simp only [decide_eq_decide, hp, hn.not_gt, true_iff, false_iff, ne_eq, not_iff]
  exact ⟨True.intro, iff_comm⟩

theorem turn_order (x : Conf n) (z e f : Point) (S : Block n) (A B : List (Fin n))
    (hf : free x z e S) (hs : SortedAt x z e S (A ++ B)) (hp : 0 < det e f)
    (ha : ∀ i ∈ A, slope e f < rankAt x z e i) (hb : ∀ i ∈ B, rankAt x z e i < slope e f) :
    orderAt x z f S = B ++ A ∧
    (∀ i ∈ B, slope f e < rankAt x z f i) ∧ (∀ i ∈ A, rankAt x z f i < slope f e) ∧
    B.map (bit x z f) = B.map (bit x z e) ∧
    A.map (bit x z f) = bar (A.map (bit x z e)) := by
  have hm (i : Fin n) : i ∈ S ↔ i ∈ A ∨ i ∈ B := by
    rw [← hs.2.1, List.mem_toFinset, List.mem_append]
  have ma (i) (hi : i ∈ A) := (hm i).mpr (Or.inl hi)
  have mb (i) (hi : i ∈ B) := (hm i).mpr (Or.inr hi)
  have hg : free x z f S := by
    refine ⟨fun i hi => ?_, hf.2⟩
    apply (slope_eq_iff_det e f _ hp.ne' (hf.1 i hi)).not.mp
    rcases (hm i).mp hi with h | h
    · exact (ha i h).ne
    · exact (hb i h).ne'
  have piv (i) (hi : i ∈ S) :
      (rankAt x z e i < slope e f ↔ bit x z f i = bit x z e i) ∧
      (rankAt x z f i < slope f e ↔ bit x z f i ≠ bit x z e i) :=
    pxc_pivot e f _ hp (hf.1 i hi) (hg.1 i hi)
  have ba (i) (hi : i ∈ A) : bit x z f i ≠ bit x z e i :=
    (piv i (ma i hi)).1.not.mp (ha i hi).not_gt
  have bb (i) (hi : i ∈ B) : bit x z f i = bit x z e i :=
    (piv i (mb i hi)).1.mp (hb i hi)
  have ra (i) (hi : i ∈ A) : rankAt x z f i < slope f e :=
    (piv i (ma i hi)).2.mpr (ba i hi)
  have rb (i) (hi : i ∈ B) : slope f e < rankAt x z f i := by
    have hn : det f e ≠ 0 := by
      rw [show det f e = -det e f by unfold det; ring]
      exact neg_ne_zero.mpr hp.ne'
    exact lt_of_le_of_ne (le_of_not_gt fun h => (piv i (mb i hi)).2.mp h (bb i hi))
      ((slope_eq_iff_det f e _ hn (hg.1 i (mb i hi))).not.mpr (hf.1 i (mb i hi)))
  have keep (L : List (Fin n)) (mem : ∀ i ∈ L, i ∈ S)
      (same : ∀ i ∈ L, ∀ j ∈ L, (bit x z f i = bit x z f j ↔ bit x z e i = bit x z e j))
      (hw : L.Pairwise (fun i j => rankAt x z e j < rankAt x z e i)) :
      L.Pairwise (fun i j => rankAt x z f j < rankAt x z f i) := by
    apply hw.imp_of_mem
    intro i j hi hj hij
    have mi := mem i hi
    have mj := mem j hj
    have hd := hf.2 i mi j mj (fun he => hij.ne (congrArg (rankAt x z e) he.symm))
    apply (slope_lt_iff_bits f _ _ (hg.1 i mi) (hg.1 j mj) hd).mpr
    exact ((slope_lt_iff_bits e _ _ (hf.1 i mi) (hf.1 j mj) hd).mp hij).trans
      (same i hi j hj).symm
  refine ⟨(sorted_spec _ _ _ _ hg).2 _ ?_, rb, ra, List.map_congr_left bb, ?_⟩
  · have perm : (A ++ B).Perm (B ++ A) := List.perm_append_comm
    obtain ⟨hA,hB,_⟩ := List.pairwise_append.mp hs.2.2
    refine ⟨perm.nodup hs.1, (List.toFinset_eq_of_perm _ _ perm.symm).trans hs.2.1,
      List.pairwise_append.mpr ⟨keep B mb ?_ hB, keep A ma ?_ hA,
        fun i hi j hj => (ra j hj).trans (rb i hi)⟩⟩
    · intro i hi j hj
      rw [bb i hi, bb j hj]
    · intro i hi j hj
      rw [Bool.eq_not_of_ne (ba i hi), Bool.eq_not_of_ne (ba j hj), Bool.not_inj_iff]
  · rw [bar, List.map_map]
    exact List.map_congr_left fun i hi => Bool.eq_not_of_ne (ba i hi)

end PlaneCount

namespace PlaneCount

open Classical
variable {n : ℕ}

private theorem pxc_site_det (x : Conf n) (hx : GP x) (i j k : Fin n)
    (hj : j ≠ i) (hk : k ≠ i) (hkj : k ≠ j) :
    det (x j - x i) (x k - x i) ≠ 0 := by
  rcases lt_or_gt_of_ne hj with h | h
  · have he : det (x j - x i) (x k - x i) = -det (x i - x j) (x k - x j) := by
      simp only [det, PiLp.sub_apply]
      ring
    rw [he, neg_ne_zero]
    exact hx.2.1 (j,i) (by simp [edges, h]) k (by simp [ends, hk, hkj])
  · exact hx.2.1 (i,j) (by simp [edges, h]) k (by simp [ends, hk, hkj])

theorem site_free (x : Conf n) (hx : GP x) (i : Fin n) :
    free x (x i) (refDir x i) (Finset.univ.erase i) := by
  let v (j : Fin n) := x j - x i
  obtain ⟨t,ht⟩ := (Set.finite_range (fun j => v j 1 / v j 0)).exists_notMem
  let e : Point := WithLp.toLp 2 ![(1 : ℝ), t]
  refine epsilon_spec (p := fun d => free x (x i) d (Finset.univ.erase i)) ?_
  refine ⟨e, ?_, ?_⟩
  · intro j hj h
    change 1 * v j 1 - t * v j 0 = 0 at h
    rw [one_mul, sub_eq_zero] at h
    have hn : v j 0 ≠ 0 := by
      intro h0
      have h1 : v j 1 = 0 := by rw [h, h0, mul_zero]
      have hz : v j = 0 := by
        apply PiLp.ext
        intro a
        fin_cases a
        · exact h0
        · exact h1
      exact (Finset.mem_erase.mp hj).1 (hx.1 (sub_eq_zero.mp hz))
    exact ht ⟨j, (div_eq_iff hn).mpr h⟩
  · intro j hj k hk hjk
    exact pxc_site_det x hx i j k (Finset.mem_erase.mp hj).1 (Finset.mem_erase.mp hk).1 hjk.symm

theorem expose (x : Conf n) (hx : GP x) (i j : Fin n) (A B : List (Fin n))
    (hf : free x (x i) (refDir x i) (Finset.univ.erase i))
    (hl : orderAt x (x i) (refDir x i) (Finset.univ.erase i) = A ++ j :: B) :
    let b := bit x (x i) (refDir x i)
    outgoing x i j = turn (A.map b) (b j) (B.map b) := by
  let e := refDir x i
  let f := x j - x i
  let S : Block n := Finset.univ \ {i,j}
  have hs : SortedAt x (x i) e (Finset.univ.erase i) (A ++ j :: B) :=
    hl ▸ (sorted_spec _ _ _ _ hf).1
  have pm : (A ++ j :: B).Perm (j :: (A ++ B)) := List.perm_middle
  obtain ⟨hn,hd⟩ := List.nodup_cons.mp (pm.nodup hs.1)
  have hj : j ∈ Finset.univ.erase i := by
    rw [← hs.2.1, List.mem_toFinset, pm.mem_iff]
    exact List.mem_cons_self ..
  have hm (k) : k ∈ S ↔ k ∈ Finset.univ.erase i ∧ k ≠ j := by
    simp [S, not_or]
  have he : (A ++ B).toFinset = S := by
    ext k
    rw [hm, ← hs.2.1, List.mem_toFinset, List.mem_toFinset, pm.mem_iff, List.mem_cons]
    by_cases h : k = j <;> simp [h, hn]
  have hf' : free x (x i) e S :=
    ⟨fun k hk => hf.1 k ((hm k).mp hk).1, fun k hk l hl' =>
      hf.2 k ((hm k).mp hk).1 l ((hm l).mp hl').1⟩
  have hs' : SortedAt x (x i) e S (A ++ B) :=
    ⟨hd, he, hs.2.2.sublist ((List.sublist_cons_self j B).append_left A)⟩
  obtain ⟨_, hJB, hab⟩ := List.pairwise_append.mp hs.2.2
  have hw (g : Point) (hg : 0 < det e g) (hr : slope e g = slope e f) :
      word x (x i) g S = B.map (bit x (x i) e) ++ bar (A.map (bit x (x i) e)) := by
    have ha (k) (hk : k ∈ A) : slope e g < rankAt x (x i) e k := by
      rw [hr]
      exact hab k hk j (List.mem_cons_self ..)
    have hb (k) (hk : k ∈ B) : rankAt x (x i) e k < slope e g := by
      rw [hr]
      exact (List.pairwise_cons.mp hJB).1 k hk
    obtain ⟨ho,_,_,hB,hA⟩ := turn_order x (x i) e g S A B hf' hs' hg ha hb
    rw [word, ho, List.map_append, hB, hA]
  change word x (x i) f S =
    turn (A.map (bit x (x i) e)) (decide (0 < det e f)) (B.map (bit x (x i) e))
  have hne : det e f ≠ 0 := hf.1 j hj
  rcases lt_or_gt_of_ne hne with h | h
  · have hg : free x (x i) f S := by
      refine ⟨fun k hk => ?_, hf'.2⟩
      obtain ⟨hk',hkj⟩ := (hm k).mp hk
      exact pxc_site_det x hx i j k (Finset.mem_erase.mp hj).1 (Finset.mem_erase.mp hk').1 hkj
    have hneg : det e (-f) = -det e f := by
      simp only [det, PiLp.neg_apply]
      ring
    have hr : slope e (-f) = slope e f := by
      rw [slope, slope, hneg]
      simp only [PiLp.neg_apply, mul_neg, ← neg_add, neg_div_neg_eq]
    have hback := word_neg_axis x (x i) (-f) S hg.neg_axis
    rw [neg_neg, hw (-f) (by rw [hneg]; exact neg_pos.mpr h) hr] at hback
    rw [turn, if_neg (by simpa using h.not_gt)]
    exact hback
  · rw [turn, if_pos (decide_eq_true h)]
    exact hw f h rfl

end PlaneCount

namespace PlaneCount

variable {n : ℕ}

private theorem pxc_det_combination (u v w : Point) :
    (-det v w) • u + det u w • v + (-det u v) • w = (0 : Point) := by
  apply PiLp.ext
  intro k
  fin_cases k <;> simp [det] <;> ring

private theorem pxc_triangle (x : Conf n) (z : Point) (i j h : Fin n) (a b c : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : a • (x i - z) + b • (x j - z) + c • (x h - z) = 0) :
    Hull x z {i,j,h} := by
  let w : Fin 3 → ℝ := ![a,b,c]
  let y : Fin 3 → Point := ![x i,x j,x h]
  have hw : 0 < ∑ k, w k := by
    rw [Fin.sum_univ_three]
    exact add_pos (add_pos ha hb) hc
  have hm : ∑ k, w k • y k = (∑ k, w k) • z := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    rw [smul_sub, smul_sub, smul_sub, sub_add_sub_comm, sub_add_sub_comm,
      sub_eq_zero, ← add_smul, ← add_smul] at hs
    exact hs
  have hz : Finset.univ.centerMass w y = z := by
    rw [Finset.centerMass, hm, inv_smul_smul₀ hw.ne']
  unfold Hull
  rw [← hz]
  apply Finset.centerMass_mem_convexHull _ _ hw
  · intro k _
    fin_cases k
    · exact ⟨i, by simp, rfl⟩
    · exact ⟨j, by simp, rfl⟩
    · exact ⟨h, by simp, rfl⟩
  · intro k _
    fin_cases k
    · exact ha.le
    · exact hb.le
    · exact hc.le

theorem alternating (x : Conf n) (z e : Point) (i j h : Fin n)
    (hi : det e (x i - z) ≠ 0) (hj : det e (x j - z) ≠ 0) (hh : det e (x h - z) ≠ 0)
    (hij : rankAt x z e j < rankAt x z e i) (hjh : rankAt x z e h < rankAt x z e j)
    (hb : bit x z e j ≠ bit x z e i) (hc : bit x z e h = bit x z e i) :
    Hull x z {i,j,h} := by
  have signs (s t : Fin n) (hs : det e (x s - z) ≠ 0) (ht : det e (x t - z) ≠ 0)
      (hlt : rankAt x z e t < rankAt x z e s) :
      det (x s - z) (x t - z) ≠ 0 ∧
      (0 < det (x s - z) (x t - z) ↔ bit x z e s = bit x z e t) := by
    have hd := (rankAt_ne_iff_det x z e s t hs ht).mp hlt.ne'
    exact ⟨hd, (slope_lt_iff_bits e _ _ hs ht hd).mp hlt⟩
  obtain ⟨h₁,p₁⟩ := signs j h hj hh hjh
  obtain ⟨_,p₂⟩ := signs i h hi hh (hjh.trans hij)
  obtain ⟨h₃,p₃⟩ := signs i j hi hj hij
  refine pxc_triangle x z i j h _ _ _ ?_ (p₂.mpr hc.symm) ?_
    (pxc_det_combination (x i - z) (x j - z) (x h - z))
  · exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt fun h => hb ((p₁.mp h).trans hc)) h₁)
  · exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt fun h => hb (p₃.mp h).symm) h₃)

end PlaneCount

namespace PlaneCount

variable {n : ℕ}

theorem pxd_det_swap (e f : Point) : det f e = -det e f := by
  unfold det
  ring

theorem pxd_det_sub (e v w : Point) : det e (v - w) = det e v - det e w := by
  simp only [det, PiLp.sub_apply]
  ring

theorem pxd_det_basis (e f v : Point) (h : det e f ≠ 0)
    (he : det e v = 0) (hf : det f v = 0) : v = 0 := by
  apply PiLp.ext
  intro i
  have hi : det e f * v i = det e v * f i - det f v * e i := by
    fin_cases i <;> simp [det] <;> ring
  rw [he, hf, zero_mul, zero_mul, sub_zero] at hi
  exact (mul_eq_zero.mp hi).resolve_left h

theorem along_onLine (x : Conf n) (p : Edge n) (t : ℝ) :
    onLine x (along x p t) p := by
  simp only [onLine, along, add_sub_cancel_left, det, PiLp.smul_apply, smul_eq_mul]
  ring

theorem onLine_along_iff (x : Conf n) (p q : Edge n) (t : ℝ) :
    onLine x (along x p t) q ↔
      det (x q.1 - x p.1) (vec x q) = t * det (vec x p) (vec x q) := by
  have he : det (vec x q) (along x p t - x q.1) =
      det (x q.1 - x p.1) (vec x q) - t * det (vec x p) (vec x q) := by
    simp only [along, det, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [onLine, he, sub_eq_zero]

theorem onLine_pair (x : Conf n) (z : Point) (p : Edge n) :
    onLine x z p ↔ det (x p.1 - z) (x p.2 - z) = 0 := by
  have he : det (vec x p) (z - x p.1) = det (x p.1 - z) (x p.2 - z) := by
    simp only [vec, det, PiLp.sub_apply]
    ring
  rw [onLine, he]

theorem det_along (x : Conf n) (p : Edge n) (t : ℝ) (y : Point) :
    det (vec x p) (y - along x p t) = det (vec x p) (y - x p.1) := by
  rw [← sub_sub_sub_cancel_right y (along x p t) (x p.1), pxd_det_sub,
    show det (vec x p) (along x p t - x p.1) = 0 from along_onLine x p t, sub_zero]

theorem meet_onLine (x : Conf n) (p q : Edge n) (h : det (vec x p) (vec x q) ≠ 0) :
    onLine x (meet x p q) q := by
  rw [meet, onLine_along_iff, timeAt, div_mul_cancel₀ _ h]

theorem pxd_det_of_line (x : Conf n) (p : Edge n) (z w : Point)
    (hz : onLine x z p) (hw : onLine x w p) : det (vec x p) (z - w) = 0 := by
  unfold onLine at hz hw
  rw [← sub_sub_sub_cancel_right z w (x p.1), pxd_det_sub, hz, hw, sub_zero]

theorem meet_swap (x : Conf n) (p q : Edge n) (h : det (vec x p) (vec x q) ≠ 0) :
    meet x p q = meet x q p := by
  have h' : det (vec x q) (vec x p) ≠ 0 := by rw [pxd_det_swap]; exact neg_ne_zero.mpr h
  apply sub_eq_zero.mp
  exact pxd_det_basis _ _ _ h
    (pxd_det_of_line x p _ _ (along_onLine x p _) (meet_onLine x q p h'))
    (pxd_det_of_line x q _ _ (meet_onLine x p q h) (along_onLine x q _))

theorem pxd_along_zero (x : Conf n) (p : Edge n) : along x p 0 = x p.1 := by
  simp [along]

theorem pxd_along_one (x : Conf n) (p : Edge n) : along x p 1 = x p.2 := by
  rw [along, one_smul, vec, add_comm, sub_add_cancel]

theorem event_of_onLine (x : Conf n) (hx : GP x) (p q : Edge n)
    (_hp : p ∈ edges n) (hq : q ∈ edges n) (hd : Disjoint (ends p) (ends q))
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hl : onLine x (along x p t) q) :
    Event x p q ∧ timeAt x p q = t := by
  have ha := hx.2.1 q hq p.1 (Finset.disjoint_left.mp hd (by simp [ends]))
  have hb := hx.2.1 q hq p.2 (Finset.disjoint_left.mp hd (by simp [ends]))
  have he := (onLine_along_iff x p q t).mp hl
  have h : det (vec x p) (vec x q) ≠ 0 := by
    intro hz
    apply ha
    rw [← pxd_along_zero x p, onLine_along_iff, he, hz, mul_zero, mul_zero]
  have hs : timeAt x p q = t := (div_eq_iff h).mpr he
  refine ⟨⟨hd, h, ?_⟩, hs⟩
  rw [hs]
  refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
  · intro h0
    rw [← h0, pxd_along_zero] at hl
    exact ha hl
  · intro h1
    rw [h1, pxd_along_one] at hl
    exact hb hl

end PlaneCount

namespace PlaneCount

open Classical
variable {n : ℕ}

theorem pxd_pair_line (x : Conf n) (z : Point) (i j : Fin n)
    (hne : i ≠ j) (h : det (x i - z) (x j - z) = 0) :
    ∃ u ∈ edges n, ends u = {i,j} ∧ onLine x z u := by
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl,
      (onLine_pair x z _).mpr h⟩
  · refine ⟨(j,i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Finset.pair_comm _ _,
      (onLine_pair x z _).mpr ?_⟩
    change det (x j - z) (x i - z) = 0
    rw [pxd_det_swap (x i - z) (x j - z), h, neg_zero]

theorem pxd_off (x : Conf n) (hx : GP x) (p : Edge n) (hp : p ∈ edges n)
    (t : ℝ) (i : Fin n) (hi : i ∉ ends p) :
    det (vec x p) (x i - along x p t) ≠ 0 := by
  rw [det_along]
  exact hx.2.1 p hp i hi

-- Only the two endpoints attain the threshold, including at same-side events.
theorem pxd_rank_mem (x : Conf n) (hx : GP x) (p q : Edge n)
    (hp : p ∈ edges n) (hq : q ∈ events x p) (i : Fin n) (hi : i ∉ ends p) :
    rankAt x (meet x p q) (vec x p) i = slope (vec x p) (vec x q) ↔ i ∈ ends q := by
  obtain ⟨hq',he⟩ := Finset.mem_filter.mp hq
  have hd : det (vec x p) (x i - meet x p q) ≠ 0 := pxd_off x hx p hp _ i hi
  rw [rankAt, slope_eq_iff_det _ _ _ hd he.2.1,
    pxd_det_swap (vec x q), neg_eq_zero, meet_swap x p q he.2.1, meet, det_along]
  change onLine x (x i) q ↔ i ∈ ends q
  constructor
  · exact fun hl => byContradiction fun hn => hx.2.1 q hq' i hn hl
  · intro hm
    rw [onLine_pair]
    simp only [ends, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> simp [det]

theorem time_unique (x : Conf n) (hx : GP x) (p : Edge n) (hp : p ∈ edges n) :
    Set.InjOn (timeAt x p) (events x p : Set (Edge n)) := by
  intro q hq u hu ht
  obtain ⟨hq',he⟩ := Finset.mem_filter.mp hq
  obtain ⟨hu',hg⟩ := Finset.mem_filter.mp hu
  have hz : meet x p q = meet x p u := congrArg (along x p) ht
  by_cases hd : Disjoint (ends q) (ends u)
  · have hl : onLine x (meet x p q) u := hz.symm ▸ meet_onLine x p u hg.2.1
    exact (hx.2.2 p hp q hq' u hu' he.1 hg.1 hd (meet x p q) (along_onLine x p _)
      (meet_onLine x p q he.2.1) hl).elim
  obtain ⟨i,hi,hj⟩ := Finset.not_disjoint_iff.mp hd
  have hpi := Finset.disjoint_right.mp he.1 hi
  have hs : slope (vec x p) (vec x q) = slope (vec x p) (vec x u) := by
    rw [← (pxd_rank_mem x hx p q hp hq i hpi).mpr hi, hz]
    exact (pxd_rank_mem x hx p u hp hu i hpi).mpr hj
  have sub (j : Fin n) (hj : j ∈ ends q) : j ∈ ends u := by
    have hpj := Finset.disjoint_right.mp he.1 hj
    rw [← pxd_rank_mem x hx p u hp hu j hpj, ← hz, ← hs]
    exact (pxd_rank_mem x hx p q hp hq j hpj).mpr hj
  have ha := sub q.1 (by simp [ends])
  have hb := sub q.2 (by simp [ends])
  simp only [ends, Finset.mem_insert, Finset.mem_singleton] at ha hb
  have hlt : q.1 < q.2 := (Finset.mem_filter.mp hq').2
  have hlt' : u.1 < u.2 := (Finset.mem_filter.mp hu').2
  exact Prod.ext (by omega) (by omega)

theorem event_free (x : Conf n) (hx : GP x) (p q : Edge n)
    (hp : p ∈ edges n) (hq : q ∈ events x p) :
    free x (meet x p q) (vec x p) (rest p q) ∧
    ∀ i ∈ rest p q, rankAt x (meet x p q) (vec x p) i ≠ slope (vec x p) (vec x q) := by
  obtain ⟨hq',he⟩ := Finset.mem_filter.mp hq
  have off (i : Fin n) (hi : i ∈ rest p q) : i ∉ ends p ∧ i ∉ ends q :=
    not_or.mp (fun hm => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union.mpr hm))
  refine ⟨⟨fun i hi => pxd_off x hx p hp _ i (off i hi).1, ?_⟩, ?_⟩
  · intro i hi j hj hij heq
    obtain ⟨u,hu,heu,hl⟩ := pxd_pair_line x _ i j hij heq
    have hd : Disjoint (ends p) (ends u) := by
      rw [heu]
      simp [(off i hi).1, (off j hj).1]
    have hd' : Disjoint (ends q) (ends u) := by
      rw [heu]
      simp [(off i hi).2, (off j hj).2]
    exact hx.2.2 p hp q hq' u hu he.1 hd hd' (meet x p q)
      (along_onLine x p _) (meet_onLine x p q he.2.1) hl
  · intro i hi
    exact mt (pxd_rank_mem x hx p q hp hq i (off i hi).1).mp (off i hi).2

end PlaneCount

namespace PlaneCount

open Classical
variable {n : ℕ}

theorem pxd_hull (x : Conf n) (p q : Edge n) (he : Event x p q) :
    Hull x (meet x p q) (ends p) := by
  unfold Hull
  refine segment_subset_convexHull (𝕜 := ℝ) (s := x '' (ends p : Set (Fin n)))
    (x := x p.1) (y := x p.2)
    ⟨p.1, by simp [ends], rfl⟩ ⟨p.2, by simp [ends], rfl⟩ ?_
  rw [segment_eq_image']
  exact ⟨timeAt x p q, ⟨he.2.2.1.le, he.2.2.2.le⟩, rfl⟩

theorem fixed_hull (x : Conf n) (a : Place n) (ha : a ∈ places x) :
    ∀ D ∈ fixed a, Hull x (center x a) D := by
  intro D hD
  rcases a with i | ⟨p,q⟩
  · rw [fixed, Finset.mem_singleton] at hD
    subst D
    rw [Hull, center]
    exact subset_convexHull ℝ _ ⟨i, by simp, rfl⟩
  · have hc : (p,q) ∈ crossings x := Finset.inr_mem_disjSum.mp ha
    have he : Cross x p q := (Finset.mem_filter.mp hc).2
    rw [fixed, Finset.mem_insert, Finset.mem_singleton] at hD
    rw [center]
    rcases hD with rfl | rfl
    · exact pxd_hull x p q he.1
    · rw [meet_swap x p q he.1.2.1]
      exact pxd_hull x q p he.2.1

theorem ends_word (x : Conf n) (hx : GP x) (p : Edge n) (hp : p ∈ edges n) :
    moving x p 0 = outgoing x p.1 p.2 ∧ moving x p 1 = bar (outgoing x p.2 p.1) := by
  constructor
  · rw [moving, pxd_along_zero]
    rfl
  have hf : free x (x p.2) (vec x p) (Finset.univ \ ends p) := by
    constructor
    · intro i hi
      rw [← pxd_along_one x p]
      exact pxd_off x hx p hp 1 i (Finset.mem_sdiff.mp hi).2
    · intro i hi j hj hij heq
      obtain ⟨u,hu,heu,hl⟩ := pxd_pair_line x _ i j hij heq
      refine hx.2.1 u hu p.2 ?_ hl
      have hne (k) (hk : k ∈ Finset.univ \ ends p) : p.2 ≠ k :=
        fun he => (Finset.mem_sdiff.mp hk).2 (he ▸ (by simp [ends] : p.2 ∈ ends p))
      rw [heu]
      simp [hne i hi, hne j hj]
  have h := word_neg_axis _ _ _ _ hf.neg_axis
  rw [neg_neg] at h
  rw [moving, pxd_along_one, outgoing, Finset.pair_comm p.2 p.1, ← neg_sub (x p.2) (x p.1)]
  exact h

end PlaneCount

namespace PlaneCount

open Classical
variable {n : ℕ}

private theorem pxd_cut {α : Type} (r : α → ℝ) (t : ℝ) (l A B : List α)
    (hl : l = A ++ B) (ha : ∀ i ∈ A, t < r i) (hb : ∀ i ∈ B, r i < t) :
    l.filter (fun i => decide (t < r i)) = A ∧
    l.filter (fun i => decide (r i < t)) = B := by
  have aa : A.filter (fun i => decide (t < r i)) = A :=
    List.filter_eq_self.mpr fun i hi => decide_eq_true (ha i hi)
  have ab : A.filter (fun i => decide (r i < t)) = [] :=
    List.filter_eq_nil_iff.mpr fun i hi hh => (ha i hi).not_gt (of_decide_eq_true hh)
  have ba : B.filter (fun i => decide (t < r i)) = [] :=
    List.filter_eq_nil_iff.mpr fun i hi hh => (hb i hi).not_gt (of_decide_eq_true hh)
  have bb : B.filter (fun i => decide (r i < t)) = B :=
    List.filter_eq_self.mpr fun i hi => decide_eq_true (hb i hi)
  constructor <;> simp only [hl, List.filter_append, aa, ab, ba, bb, List.append_nil,
    List.nil_append]

theorem exchange (x : Conf n) (hx : GP x) (p q : Edge n) (hc : (p,q) ∈ crossings x) :
    splitAtLine x q p = ((splitAtLine x p q).2, bar (splitAtLine x p q).1) := by
  obtain ⟨hpq,he⟩ := Finset.mem_filter.mp hc
  obtain ⟨hp,hq⟩ := Finset.mem_product.mp hpq
  obtain ⟨hf,ht⟩ := event_free x hx p q hp (Finset.mem_filter.mpr ⟨hq,he.1⟩)
  let z := meet x p q
  let e := vec x p
  let f := vec x q
  let S := rest p q
  let l := orderAt x z e S
  let A := l.filter fun i => decide (slope e f < rankAt x z e i)
  let B := l.filter fun i => decide (rankAt x z e i < slope e f)
  have ho : SortedAt x z e S l := (sorted_spec _ _ _ _ hf).1
  have hl : A ++ B = l := by
    apply split_rank_list (rankAt x z e) (slope e f) l ho.2.2
    intro i hi
    apply ht
    change i ∈ S
    rw [← ho.2.1, List.mem_toFinset]
    exact hi
  have ha : ∀ i ∈ A, slope e f < rankAt x z e i :=
    fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2
  have hb : ∀ i ∈ B, rankAt x z e i < slope e f :=
    fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2
  obtain ⟨hturn,hB,hA,keep,flip⟩ := turn_order x z e f S A B hf
    (by rw [hl]; exact ho) he.2.2 ha hb
  obtain ⟨hleft,hright⟩ := pxd_cut (rankAt x z f) (slope f e) _ B A hturn hB hA
  have hr : rest q p = rest p q := by rw [rest, rest, Finset.union_comm]
  rw [splitAtLine, ← meet_swap x p q he.1.2.1, hr]
  exact Prod.ext ((congrArg (List.map (bit x z f)) hleft).trans keep)
    ((congrArg (List.map (bit x z f)) hright).trans flip)

end PlaneCount

namespace PlaneCount

open Classical
variable {n : ℕ}

-- A family of disjoint subsets indexed by labels can pay for a fold over positions.
theorem pxe_marks_bound {α : Type} [Finite α] (l : List (Fin n)) (hd : l.Nodup)
    (b : Fin n → Bool) (f : Word → Bool → Word → ℕ)
    (U : Set α) (T : Fin n → Set α)
    (hs : ∀ j, T j ⊆ U)
    (hu : ∀ {j k a}, a ∈ T j → a ∈ T k → j = k)
    (hf : ∀ A j B, l = A ++ j :: B → f (A.map b) (b j) (B.map b) ≤ (T j).ncard) :
    marks f [] (l.map b) ≤ U.ncard := by
  let W (v : List (Fin n)) : Set α := {a | ∃ j ∈ v, a ∈ T j}
  have aux (P v : List (Fin n)) (he : l = P ++ v) (hv : v.Nodup) :
      marks f (P.map b) (v.map b) ≤ (W v).ncard := by
    induction v generalizing P with
    | nil => exact Nat.zero_le _
    | cons j v ih =>
      obtain ⟨hn,hdv⟩ := List.nodup_cons.mp hv
      have hdis : Disjoint (T j) (W v) := by
        apply Set.disjoint_left.mpr
        rintro a ha ⟨k,hk,hak⟩
        exact hn ((hu ha hak).symm ▸ hk)
      have hw : W (j :: v) = T j ∪ W v := by
        ext a
        simp [W, or_and_right, exists_or]
      have hr := ih (P ++ [j]) (by simpa using he) hdv
      rw [List.map_append, List.map_singleton] at hr
      rw [List.map_cons, marks, hw, Set.ncard_union_eq hdis]
      exact Nat.add_le_add (hf P j v he) hr
  refine (aux [] l rfl hd).trans (Set.ncard_le_ncard ?_)
  rintro a ⟨j,_,hj⟩
  exact hs j hj

-- Insert a new tile with support disjoint from the old cover.
theorem pxe_extend (x : Conf n) (z : Point) (S D : Block n) (m : ℕ)
    (hd : Disjoint D S) (hc : D.card = 3) (hh : Hull x z D) :
    (Tiles x z S m).ncard ≤
      {M ∈ Tiles x z (D ∪ S) (m + 1) | D ∈ M}.ncard := by
  have hn : D.Nonempty := Finset.card_pos.mp (by omega)
  have hsep (M : Family n) (hm : M ∈ Tiles x z S m) (E : Block n) (he : E ∈ M) :
      Disjoint D E := by
    exact hd.mono_right fun i hi => (hm.2.1.2.2 i).mpr ⟨E,he,hi⟩
  have hnew (M : Family n) (hm : M ∈ Tiles x z S m) : D ∉ M := by
    intro h
    obtain ⟨i,hi⟩ := hn
    exact Finset.disjoint_left.mp (hsep M hm D h) hi hi
  apply Set.ncard_le_ncard_of_injOn (fun M => insert D M)
  · intro M hm
    obtain ⟨hnum, ⟨hne,hpair,hcov⟩, htiles⟩ := hm
    refine ⟨⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩, Finset.mem_insert_self _ _⟩
    · rw [Finset.card_insert_of_notMem (hnew M ⟨hnum,⟨hne,hpair,hcov⟩,htiles⟩), hnum]
    · intro E he
      rcases Finset.mem_insert.mp he with rfl | h
      · exact hn
      · exact hne _ h
    · have hs := hsep M ⟨hnum,⟨hne,hpair,hcov⟩,htiles⟩
      intro E he F hf hne'
      rcases Finset.mem_insert.mp he with rfl | he' <;>
        rcases Finset.mem_insert.mp hf with rfl | hf'
      · exact (hne' rfl).elim
      · exact hs _ hf'
      · exact (hs _ he').symm
      · exact hpair _ he' _ hf' hne'
    · intro i
      rw [Finset.mem_union, hcov i]
      constructor
      · rintro (hi | ⟨E,he,hi⟩)
        · exact ⟨D,Finset.mem_insert_self _ _,hi⟩
        · exact ⟨E,Finset.mem_insert_of_mem he,hi⟩
      · rintro ⟨E,he,hi⟩
        rcases Finset.mem_insert.mp he with rfl | he'
        · exact Or.inl hi
        · exact Or.inr ⟨E,he',hi⟩
    · intro E he
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact ⟨hc,hh⟩
      · exact htiles E he'
  · intro M hm N hn' he
    have h := congrArg (fun K : Family n => K.erase D) he
    simpa only [Finset.erase_insert (hnew M hm), Finset.erase_insert (hnew N hn')] using h

-- The bit tests distinguish the two marked labels in the block containing i.
def pxe_class (U : Set (Family n)) (b : Fin n → Bool) (i j h : Fin n) : Set (Family n) :=
  {M | M ∈ U ∧ {i,j,h} ∈ M ∧ b j ≠ b i ∧ b h = b i ∧ h ≠ i}

theorem pxe_unique {x : Conf n} {z : Point} {S : Block n} {m : ℕ}
    {b : Fin n → Bool} {i j h j' h' : Fin n} {M : Family n}
    (ha : M ∈ pxe_class (Tiles x z S m) b i j h)
    (hb : M ∈ pxe_class (Tiles x z S m) b i j' h') :
    j = j' ∧ h = h' := by
  obtain ⟨hm,hd,hj,hh,hne⟩ := ha
  obtain ⟨_,hd',hj',hh',_⟩ := hb
  have he : ({i,j,h} : Block n) = {i,j',h'} := by
    by_contra hn
    exact Finset.disjoint_left.mp (hm.2.1.2.1 _ hd _ hd' hn)
      (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
  have hjm : j ∈ ({i,j',h'} : Block n) := by rw [← he]; simp
  have hhm : h ∈ ({i,j',h'} : Block n) := by rw [← he]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hjm hhm
  constructor
  · rcases hjm with e | e | e
    · exact (hj (congrArg b e)).elim
    · exact e
    · exact (hj ((congrArg b e).trans hh')).elim
  · rcases hhm with e | e | e
    · exact (hne e).elim
    · exact (hj' ((congrArg b e.symm).trans hh)).elim
    · exact e

end PlaneCount

namespace PlaneCount

open Classical
variable {n : ℕ}

-- Both the chosen triple and the residual list keep their original order.
theorem pxe_split (x : Conf n) (z : Point) (b : Fin n → Bool)
    (m : ℕ) (l : List (Fin n)) (hd : l.Nodup) (hlen : l.length = (m + 1) * 3)
    (ht : ∀ i j h, List.Sublist [i,j,h] l → b j ≠ b i → b h = b i → Hull x z {i,j,h})
    (ih : ∀ r : List (Fin n), r.Sublist l → r.Nodup → r.length = m * 3 →
      birch m (r.map b) ≤ (Tiles x z r.toFinset m).ncard)
    (i j h : Fin n) (A B C : List (Fin n))
    (he : l = i :: (A ++ j :: (B ++ h :: C))) (hj : b j ≠ b i) (hh : b h = b i) :
    birch m ((A ++ B ++ C).map b) ≤
      (pxe_class (Tiles x z l.toFinset (m + 1)) b i j h).ncard := by
  have hs : List.Sublist [i,j,h] l := by
    rw [he]
    exact .cons_cons i (List.sublist_append_of_sublist_right
      (.cons_cons j (List.sublist_append_of_sublist_right (.cons_cons h (List.nil_sublist _)))))
  have hr : List.Sublist (A ++ B ++ C) l := by
    rw [he, List.append_assoc]
    exact .cons i ((List.Sublist.cons j ((List.sublist_cons_self h C).append_left B)).append_left A)
  have hp : l.Perm ([i,j,h] ++ (A ++ B ++ C)) := by
    rw [he]
    apply List.Perm.cons
    refine List.perm_middle.trans (List.Perm.cons j ?_)
    rw [← List.append_assoc]
    exact List.perm_middle
  obtain ⟨htd,hrd,hdis⟩ := List.nodup_append.mp (hp.nodup hd)
  have hlen' := hp.length_eq
  rw [hlen, List.length_append] at hlen'
  have hlenr : (A ++ B ++ C).length = m * 3 := by
    change (m + 1) * 3 = 3 + _ at hlen'
    omega
  have htset : [i,j,h].toFinset = ({i,j,h} : Block n) := by simp
  have hc : ({i,j,h} : Block n).card = 3 := by
    rw [← htset, List.toFinset_card_of_nodup htd]
    rfl
  have hd' : Disjoint ({i,j,h} : Block n) (A ++ B ++ C).toFinset := by
    rw [← htset]
    apply Finset.disjoint_left.mpr
    intro a h1 h2
    exact hdis a (List.mem_toFinset.mp h1) a (List.mem_toFinset.mp h2) rfl
  have heq : l.toFinset = ({i,j,h} : Block n) ∪ (A ++ B ++ C).toFinset := by
    rw [List.toFinset_eq_of_perm _ _ hp, List.toFinset_append, htset]
  have hne : h ≠ i := fun e => (List.nodup_cons.mp htd).1 (by simp [e])
  refine (ih _ hr hrd hlenr).trans ?_
  rw [heq]
  refine (pxe_extend x z _ _ m hd' hc (ht i j h hs hj hh)).trans (Set.ncard_le_ncard ?_)
  exact fun _ hm => ⟨hm.1,hm.2,hj,hh,hne⟩

theorem tiles_lower (x : Conf n) (z : Point) (b : Fin n → Bool)
    (m : ℕ) (l : List (Fin n)) (hd : l.Nodup) (hlen : l.length = m * 3)
    (ht : ∀ i j h, List.Sublist [i,j,h] l → b j ≠ b i → b h = b i → Hull x z {i,j,h}) :
    birch m (l.map b) ≤ (Tiles x z l.toFinset m).ncard := by
  induction m generalizing l with
  | zero =>
    have he : l = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    subst l
    change 0 < (Tiles x z [].toFinset 0).ncard
    apply (Set.ncard_pos (Set.toFinite _)).mpr
    exact ⟨∅, by simp [Tiles, Covers]⟩
  | succ m ih =>
    cases l with
    | nil => simp at hlen
    | cons i w =>
      let U := Tiles x z (i :: w).toFinset (m + 1)
      let T := pxe_class U b i
      let V (j : Fin n) : Set (Family n) := {M | ∃ h, M ∈ T j h}
      have hw := (List.nodup_cons.mp hd).2
      rw [List.map_cons, birch]
      refine pxe_marks_bound w hw b _ U V ?_ ?_ ?_
      · rintro j M ⟨h,hm⟩
        exact hm.1
      · rintro j k M ⟨h,hm⟩ ⟨a,ha⟩
        exact (pxe_unique hm ha).1
      intro A j v he
      by_cases hj : b j = b i
      · simp [hj]
      simp only [beq_iff_eq, if_neg hj]
      have hv : v.Nodup := (List.sublist_append_of_sublist_right
        (List.sublist_cons_self j v) : v.Sublist (A ++ j :: v)).nodup (he ▸ hw)
      refine pxe_marks_bound v hv b _ (V j) (T j) ?_ ?_ ?_
      · exact fun h _ hm => ⟨h,hm⟩
      · exact fun ha hb => (pxe_unique ha hb).2
      intro B h C he'
      by_cases hh : b h = b i
      · simp only [if_pos hh, ← List.map_append]
        refine pxe_split x z b m (i :: w) hd hlen ht ?_ i j h A B C ?_ hj hh
        · intro r hs hr hl
          exact ih r hr hl fun a d c ht' => ht a d c (ht'.trans hs)
        · rw [he, he']
      · simp [hh]

end PlaneCount

namespace PlaneCount

open Classical
variable {n : ℕ}

theorem marks_sum (l : List (Fin n)) (hd : l.Nodup) (b : Fin n → Bool)
    (F : Potential) (g : Fin n → ℤ)
    (h : ∀ A j B, l = A ++ j :: B → g j = F (turn (A.map b) (b j) (B.map b))) :
    atSite F (l.map b) = ∑ j ∈ l.toFinset, g j := by
  have aux (P v : List (Fin n)) (he : l = P ++ v) (hv : v.Nodup) :
      marks (fun A a B => F (turn A a B)) (P.map b) (v.map b) =
        ∑ j ∈ v.toFinset, g j := by
    induction v generalizing P with
    | nil => simp [marks]
    | cons j v ih =>
      obtain ⟨hn,hv'⟩ := List.nodup_cons.mp hv
      have hr := ih (P ++ [j]) (by simpa using he) hv'
      rw [List.map_append, List.map_singleton] at hr
      rw [List.map_cons, marks, List.toFinset_cons,
        Finset.sum_insert (by simpa using hn), h P j v he, hr]
  exact aux [] l rfl hd

-- The second summand is summed in the opposite order over the square.
theorem pxe_orient {α : Type} (s : Finset α) (g : α → α → ℤ)
    (E R : α → α → Prop) [DecidableRel E] [DecidableRel R]
    (h : ∀ i ∈ s, ∀ j ∈ s, (if E i j then g i j else 0) =
      (if R i j then g i j else 0) + (if R j i then g i j else 0)) :
    ∑ i ∈ s, ∑ j ∈ s.filter (E i), g i j =
      ∑ p ∈ (s ×ˢ s).filter (fun p => R p.1 p.2), (g p.1 p.2 + g p.2 p.1) := by
  rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter,
    Finset.sum_product, Finset.sum_product_right, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (h i hi)

theorem endpoint_sum (g : Fin n → Fin n → ℤ) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, g i j =
      ∑ p ∈ edges n, (g p.1 p.2 + g p.2 p.1) := by
  have h := pxe_orient Finset.univ g (fun i j => i ≠ j) (fun i j => i < j) (by
    intro i _ j _
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, hij.ne, hij.not_gt]
    · simp
    · simp [hji, hji.ne', hji.not_gt])
  simpa only [Finset.filter_ne, Finset.univ_product_univ, edges] using h

theorem collect (x : Conf n) (J : Edge n → Edge n → ℤ)
    (h0 : ∀ p ∈ edges n, ∀ q ∈ events x p, ¬ Event x q p → J p q = 0) :
    ∑ p ∈ edges n, ∑ q ∈ events x p, J p q =
      ∑ c ∈ crossings x, (J c.1 c.2 + J c.2 c.1) := by
  apply pxe_orient (edges n) J (Event x) (Cross x)
  intro p hp q hq
  by_cases hpq : Event x p q
  · by_cases hqp : Event x q p
    · have hs : det (vec x q) (vec x p) = -det (vec x p) (vec x q) := by
        simp only [det, neg_sub, mul_comm]
      rcases lt_or_gt_of_ne hpq.2.1 with hn | hn
      · have hr : 0 < det (vec x q) (vec x p) := hs.symm ▸ neg_pos.mpr hn
        simp [Cross, hpq, hqp, hr, hn.not_gt]
      · have hr : det (vec x q) (vec x p) < 0 := hs.symm ▸ neg_neg_of_pos hn
        simp [Cross, hpq, hqp, hn, hr.not_gt]
    · simp [Cross, hpq, hqp, h0 p hp q (Finset.mem_filter.mpr ⟨hq,hpq⟩) hqp]
  · simp [Cross, hpq]

end PlaneCount

namespace PlaneCount.Sweep

open Classical
variable {n : ℕ}

noncomputable def den (x : Conf n) (p : Edge n) (i : Fin n) : ℝ :=
  det (vec x p) (x i - x p.1)

noncomputable def rate (x : Conf n) (p : Edge n) (i : Fin n) : ℝ :=
  ((vec x p) 0 ^ 2 + (vec x p) 1 ^ 2) / den x p i

theorem affine (x : Conf n) (p : Edge n) (i : Fin n) (s : ℝ) :
    rankAt x (along x p s) (vec x p) i =
      rankAt x (x p.1) (vec x p) i - s * rate x p i := by
  unfold rankAt slope rate den
  rw [det_along, ← mul_div_assoc, ← sub_div]
  congr 1
  simp only [along, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem sides (x : Conf n) (p : Edge n) (i j : Fin n) (t : ℝ)
    (ht : rankAt x (along x p t) (vec x p) i = rankAt x (along x p t) (vec x p) j)
    (hr : rate x p j < rate x p i) (s : ℝ) :
    (s < t → rankAt x (along x p s) (vec x p) j < rankAt x (along x p s) (vec x p) i) ∧
    (t < s → rankAt x (along x p s) (vec x p) i < rankAt x (along x p s) (vec x p) j) := by
  have h : rankAt x (along x p s) (vec x p) i - rankAt x (along x p s) (vec x p) j =
      (t - s) * (rate x p i - rate x p j) := by
    rw [affine, affine] at ht ⊢
    rw [sub_eq_iff_eq_add.mp ht]
    ring
  constructor
  · intro hst
    apply sub_pos.mp
    rw [h]
    exact mul_pos (sub_pos.mpr hst) (sub_pos.mpr hr)
  · intro hts
    apply sub_neg.mp
    rw [h]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hts) (sub_pos.mpr hr)

theorem interior (c d : ℝ) (hc : c ≠ 0) (hd : d ≠ 0) (hne : c - d ≠ 0) :
    c / (c - d) ∈ Set.Ioo (0 : ℝ) 1 ↔ decide (0 < c) ≠ decide (0 < d) := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [Set.mem_Ioo, lt_div_iff_of_neg h, zero_mul, div_lt_one_of_neg h, sub_lt_self_iff]
    rcases lt_or_gt_of_ne hc with k | k
    · simp [k, k.not_gt]
    · simp [k, k.not_gt, k.trans (sub_neg.mp h)]
  · rw [Set.mem_Ioo, lt_div_iff₀ h, zero_mul, div_lt_one₀ h, lt_sub_iff_add_lt,
      add_lt_iff_neg_left]
    rcases lt_or_gt_of_ne hd with k | k
    · simp [k, k.not_gt]
    · simp [k, k.not_gt, k.trans (sub_pos.mp h)]

theorem end_den (x : Conf n) (hx : GP x) (p q : Edge n) (hp : p ∈ edges n)
    (he : Event x p q) (i : Fin n) (hi : i ∈ ends q) : den x p i ≠ 0 :=
  hx.2.1 p hp i (Finset.disjoint_right.mp he.1 hi)

theorem end_rank (x : Conf n) (hx : GP x) (p q : Edge n) (hp : p ∈ edges n)
    (he : Event x p q) (i : Fin n) (hi : i ∈ ends q) :
    rankAt x (meet x p q) (vec x p) i = slope (vec x p) (vec x q) := by
  have h : det (vec x p) (x i - meet x p q) ≠ 0 := by
    rw [meet, det_along]
    exact end_den x hx p q hp he i hi
  have hl : onLine x (x i) q := by
    rw [onLine_pair]
    simp only [ends, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp [det]
  apply (slope_eq_iff_det _ _ _ h he.2.1).mpr
  rw [pxd_det_swap (vec x q), pxd_det_of_line x q _ _ hl (meet_onLine x p q he.2.1),
    neg_zero]

-- Choose the left-hand order, with the faster drop first.
theorem orient (x : Conf n) (hx : GP x) (p q : Edge n) (hp : p ∈ edges n)
    (he : Event x p q) :
    ∃ i j, ends q = {i,j} ∧ rate x p j < rate x p i ∧
      (Event x q p ↔ bit x (x p.1) (vec x p) i ≠ bit x (x p.1) (vec x p) j) := by
  have hc := end_den x hx p q hp he q.1 (by simp [ends])
  have hd := end_den x hx p q hp he q.2 (by simp [ends])
  have hn : det (vec x q) (vec x p) ≠ 0 := by
    rw [pxd_det_swap]
    exact neg_ne_zero.mpr he.2.1
  have hD : det (vec x q) (vec x p) = den x p q.1 - den x p q.2 := by
    rw [pxd_det_swap (vec x p), den, den, ← pxd_det_sub, sub_sub_sub_cancel_right,
      ← neg_sub (x q.2) (x q.1)]
    simp only [vec, det, PiLp.neg_apply]
    ring
  have hne := hD ▸ hn
  have hb : Event x q p ↔ bit x (x p.1) (vec x p) q.1 ≠ bit x (x p.1) (vec x p) q.2 := by
    have heq : det (x p.1 - x q.1) (vec x p) = den x p q.1 := by
      simp only [den, det, PiLp.sub_apply]
      ring
    rw [Event, and_iff_right he.1.symm, and_iff_right hn, timeAt, heq, hD]
    exact interior _ _ hc hd hne
  have hr : rate x p q.1 ≠ rate x p q.2 := by
    have hpos := rank_coeff_pos (vec x p) (x q.1 - x p.1) hc
    unfold rate
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact fun h => hne (sub_eq_zero.mpr (inv_injective (mul_left_cancel₀ hpos.ne' h)))
  rcases lt_or_gt_of_ne hr with h | h
  · exact ⟨q.2, q.1, Finset.pair_comm _ _, h, hb.trans ne_comm⟩
  · exact ⟨q.1, q.2, rfl, h, hb⟩

theorem swap_value (x : Conf n) (p q : Edge n) (i j : Fin n)
    (hi : den x p i ≠ 0) (hj : den x p j ≠ 0) (hr : rate x p j < rate x p i)
    (he : Event x q p ↔ bit x (x p.1) (vec x p) i ≠ bit x (x p.1) (vec x p) j)
    (F : Potential) :
    let b := bit x (x p.1) (vec x p)
    let A := (splitAtLine x p q).1
    let B := (splitAtLine x p q).2
    F (A ++ b j :: b i :: B) - F (A ++ b i :: b j :: B) = step x F p q := by
  let b := bit x (x p.1) (vec x p)
  have pos (k : Fin n) (hk : den x p k ≠ 0) : b k = true ↔ 0 < rate x p k := by
    rw [rate, div_pos_iff_of_pos_left (rank_coeff_pos (vec x p) (x k - x p.1) hk)]
    exact decide_eq_true_iff
  have h : b j = true → b i = true := fun ht => (pos i hi).mpr (((pos j hj).mp ht).trans hr)
  change Event x q p ↔ b i ≠ b j at he
  dsimp only
  unfold step
  by_cases hv : Event x q p
  · have hd := he.mp hv
    have hbi : b i = true := by
      by_contra hn
      exact hd ((Bool.eq_false_iff.mpr hn).trans (Bool.eq_false_iff.mpr (mt h hn)).symm)
    have hbj : b j = false := Bool.eq_false_iff.mpr (fun hw => hd (hbi.trans hw.symm))
    rw [if_pos hv, show bit x (x p.1) (vec x p) i = true from hbi,
      show bit x (x p.1) (vec x p) j = false from hbj]
    rfl
  · have hd := not_ne_iff.mp (mt he.mpr hv)
    change bit x (x p.1) (vec x p) i = bit x (x p.1) (vec x p) j at hd
    rw [if_neg hv, hd, sub_self]

end PlaneCount.Sweep

namespace PlaneCount.Sweep

open Classical Filter
open scoped Topology
variable {n : ℕ}

-- At a tie keep just the strict comparisons. This also works at regular times.
theorem persist (x : Conf n) (p : Edge n) (t : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ u ∈ Set.Ioo (t-d) (t+d), ∀ i j,
      rankAt x (along x p t) (vec x p) i < rankAt x (along x p t) (vec x p) j →
      rankAt x (along x p u) (vec x p) i < rankAt x (along x p u) (vec x p) j := by
  have hc (i : Fin n) : Continuous (fun s => rankAt x (along x p s) (vec x p) i) := by
    simp_rw [affine]
    exact continuous_const.sub (continuous_id.mul continuous_const)
  have h : ∀ᶠ u in 𝓝 t, ∀ i j,
      rankAt x (along x p t) (vec x p) i < rankAt x (along x p t) (vec x p) j →
      rankAt x (along x p u) (vec x p) i < rankAt x (along x p u) (vec x p) j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : rankAt x (along x p t) (vec x p) i < rankAt x (along x p t) (vec x p) j
    · exact ((hc i).continuousAt.eventually_lt (hc j).continuousAt hij).mono fun _ hu _ => hu
    · exact Eventually.of_forall fun _ h' => (hij h').elim
  simpa only [Real.ball_eq_Ioo] using Metric.eventually_nhds_iff_ball.mp h

theorem bits (x : Conf n) (p : Edge n) (t : ℝ) :
    bit x (along x p t) (vec x p) = bit x (x p.1) (vec x p) := by
  funext i
  simp only [bit, det_along]

theorem off_det (x : Conf n) (hx : GP x) (p : Edge n) (hp : p ∈ edges n) (t : ℝ)
    (i : Fin n) (hi : i ∈ Finset.univ \ ends p) :
    det (vec x p) (x i - along x p t) ≠ 0 := by
  rw [det_along]
  exact hx.2.1 p hp i (Finset.mem_sdiff.mp hi).2

theorem word_of_order (x : Conf n) (hx : GP x) (p : Edge n) (hp : p ∈ edges n)
    (s : ℝ) (l : List (Fin n)) (hl : l.toFinset = Finset.univ \ ends p)
    (hs : l.Pairwise (fun i j =>
      rankAt x (along x p s) (vec x p) j < rankAt x (along x p s) (vec x p) i)) :
    moving x p s = l.map (bit x (x p.1) (vec x p)) := by
  let r := rankAt x (along x p s) (vec x p)
  have hn : l.Nodup := hs.imp fun {i j} h he => h.ne (congrArg r he.symm)
  have hf : free x (along x p s) (vec x p) (Finset.univ \ ends p) := by
    have hdet := off_det x hx p hp s
    refine ⟨hdet, fun i hi j hj hij => ?_⟩
    apply (rankAt_ne_iff_det _ _ _ _ _ (hdet i hi) (hdet j hj)).mp
    rw [← hl, List.mem_toFinset] at hi hj
    exact List.Pairwise.forall_of_forall_of_flip (R := fun a b => a ≠ b → r a ≠ r b)
      (fun _ _ h => (h rfl).elim) (hs.imp fun h _ => h.ne') (hs.imp fun h _ => h.ne)
      hi hj hij
  rw [moving, word, (sorted_spec _ _ _ _ hf).2 l ⟨hn, hl, hs⟩, bits]

theorem insert_order (r r' : Fin n → ℝ) (v : ℝ) (A B : List (Fin n)) (i j : Fin n)
    (hs : (A ++ B).Pairwise (fun a b => r b < r a))
    (ha : ∀ a ∈ A, v < r a) (hb : ∀ b ∈ B, r b < v)
    (hi : r i = v) (hj : r j = v)
    (hp : ∀ a b, r a < r b → r' a < r' b) (hij : r' j < r' i) :
    (A ++ i :: j :: B).Pairwise (fun a b => r' b < r' a) := by
  obtain ⟨hA, hB, hAB⟩ := List.pairwise_append.mp hs
  refine List.pairwise_append.mpr ⟨hA.imp (hp _ _), ?_, ?_⟩
  · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, hB.imp (hp _ _)⟩⟩
    · intro b h
      rcases List.mem_cons.mp h with rfl | h
      · exact hij
      · exact hp b i ((hb b h).trans_eq hi.symm)
    · exact fun b h => hp b j ((hb b h).trans_eq hj.symm)
  · intro a h b h'
    apply hp
    simp only [List.mem_cons] at h'
    rcases h' with rfl | rfl | h'
    · exact hi.trans_lt (ha a h)
    · exact hj.trans_lt (ha a h)
    · exact hAB a h b h'

theorem insert_cover (p q : Edge n) (hd : Disjoint (ends p) (ends q))
    (A B : List (Fin n)) (hl : (A ++ B).toFinset = rest p q)
    (i j : Fin n) (hij : ends q = {i,j}) :
    (A ++ i :: j :: B).toFinset = Finset.univ \ ends p := by
  ext k
  have he : k = i ∨ k = j ↔ k ∈ ends q := by simp [hij]
  rw [List.mem_toFinset, List.mem_append, List.mem_cons, List.mem_cons,
    ← @or_assoc (k = i) (k = j) (k ∈ B), he, or_left_comm, ← List.mem_append,
    ← List.mem_toFinset, hl]
  by_cases hk : k ∈ ends q
  · simp [hk, Finset.disjoint_right.mp hd hk]
  · simp [rest, hk]

theorem insert_word (x : Conf n) (hx : GP x) (p q : Edge n) (hp : p ∈ edges n)
    (he : Event x p q) (hf : free x (meet x p q) (vec x p) (rest p q))
    (ht : ∀ i ∈ rest p q, rankAt x (meet x p q) (vec x p) i ≠ slope (vec x p) (vec x q))
    (i j : Fin n) (hij : ends q = {i,j}) (s : ℝ)
    (hs : ∀ a b, rankAt x (meet x p q) (vec x p) a < rankAt x (meet x p q) (vec x p) b →
      rankAt x (along x p s) (vec x p) a < rankAt x (along x p s) (vec x p) b)
    (hji : rankAt x (along x p s) (vec x p) j < rankAt x (along x p s) (vec x p) i) :
    let b := bit x (x p.1) (vec x p)
    moving x p s = (splitAtLine x p q).1 ++ b i :: b j :: (splitAtLine x p q).2 := by
  let r := rankAt x (meet x p q) (vec x p)
  let v := slope (vec x p) (vec x q)
  let l := orderAt x (meet x p q) (vec x p) (rest p q)
  let A := l.filter fun a => decide (v < r a)
  let B := l.filter fun a => decide (r a < v)
  obtain ⟨_, hl, ho⟩ := (sorted_spec _ _ _ _ hf).1
  have hab : A ++ B = l := split_rank_list r v l ho (by
    intro a ha
    apply ht
    rw [← hl, List.mem_toFinset]
    exact ha)
  have hc := insert_cover p q he.1 A B (by rw [hab]; exact hl) i j hij
  have hr := end_rank x hx p q hp he
  have h := insert_order r (rankAt x (along x p s) (vec x p)) v A B i j
    (by rw [hab]; exact ho)
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
    (hr i (by simp [hij])) (hr j (by simp [hij])) hs hji
  have hb : bit x (meet x p q) (vec x p) = bit x (x p.1) (vec x p) := bits x p _
  rw [word_of_order x hx p hp s _ hc h, List.map_append, List.map_cons, List.map_cons]
  dsimp only [splitAtLine]
  rw [hb]

end PlaneCount.Sweep

namespace PlaneCount

open Classical Sweep
variable {n : ℕ}

theorem adjacent (x : Conf n) (hx : GP x) (p q : Edge n)
    (hp : p ∈ edges n) (hq : q ∈ events x p)
    (hf : free x (meet x p q) (vec x p) (rest p q))
    (ht : ∀ i ∈ rest p q, rankAt x (meet x p q) (vec x p) i ≠ slope (vec x p) (vec x q)) :
    let t := timeAt x p q
    ∃ L R : Word, (∀ F : Potential, F R - F L = step x F p q) ∧
      ∃ d : ℝ, 0 < d ∧
        (∀ u ∈ Set.Ioo (t-d) t, moving x p u = L) ∧
        (∀ u ∈ Set.Ioo t (t+d), moving x p u = R) := by
  let t := timeAt x p q
  let b := bit x (x p.1) (vec x p)
  let A := (splitAtLine x p q).1
  let B := (splitAtLine x p q).2
  have he : Event x p q := (Finset.mem_filter.mp hq).2
  obtain ⟨i, j, hij, hr, hb⟩ := orient x hx p q hp he
  have hi : i ∈ ends q := by simp [hij]
  have hj : j ∈ ends q := by simp [hij]
  have hen := end_den x hx p q hp he
  have her := end_rank x hx p q hp he
  have hside := sides x p i j t ((her i hi).trans (her j hj).symm) hr
  obtain ⟨d, hd, h⟩ := persist x p t
  refine ⟨A ++ b i :: b j :: B, A ++ b j :: b i :: B,
    swap_value x p q i j (hen i hi) (hen j hj) hr hb, d, hd, ?_, ?_⟩
  · intro u hu
    exact insert_word x hx p q hp he hf ht i j hij u
      (h u ⟨hu.1, hu.2.trans (lt_add_of_pos_right t hd)⟩) ((hside u).1 hu.2)
  · intro u hu
    exact insert_word x hx p q hp he hf ht j i (hij.trans (Finset.pair_comm _ _)) u
      (h u ⟨(sub_lt_self t hd).trans hu.1, hu.2⟩) ((hside u).2 hu.1)

theorem regular_interval (x : Conf n) (hx : GP x) (p : Edge n) (hp : p ∈ edges n)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hr : ∀ q ∈ events x p, timeAt x p q ≠ t) :
    ∃ d : ℝ, 0 < d ∧ ∀ u ∈ Set.Ioo (t-d) (t+d), moving x p u = moving x p t := by
  have hf : free x (along x p t) (vec x p) (Finset.univ \ ends p) := by
    refine ⟨off_det x hx p hp t, ?_⟩
    intro i hi j hj hij hz
    obtain ⟨q,hq,hends,hl⟩ := pxd_pair_line x _ i j hij hz
    have hd : Disjoint (ends p) (ends q) := by
      rw [hends]
      simp [(Finset.mem_sdiff.mp hi).2, (Finset.mem_sdiff.mp hj).2]
    obtain ⟨he,heq⟩ := event_of_onLine x hx p q hp hq hd t ht hl
    exact hr q (Finset.mem_filter.mpr ⟨hq,he⟩) heq
  obtain ⟨_,hl,ho⟩ := (sorted_spec _ _ _ _ hf).1
  obtain ⟨d,hd,h⟩ := persist x p t
  refine ⟨d,hd,fun u hu => ?_⟩
  exact (word_of_order x hx p hp u _ hl (ho.imp (h u hu _ _))).trans
    (word_of_order x hx p hp t _ hl ho).symm

end PlaneCount

namespace PlaneCount

open OMA.S_sierksma_tverberg_partitions_conjecture

theorem ordered {n r : ℕ} (x : Conf n) :
    r.factorial * (Boards x r).ncard ≤ (tverbergPartitionSet (r := r) x).ncard := by
  classical
  let e (M : Boards x r) : Fin r ≃ ↥M.val :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, M.property.1])
  let f (M : Boards x r) (a : Equiv.Perm (Fin r)) (i : Fin r) := (e M (a i)).val
  have mem (M : Boards x r) (a : Equiv.Perm (Fin r)) (D : Block n) :
      D ∈ M.val ↔ ∃ i, f M a i = D := by
    constructor
    · intro h
      obtain ⟨i,hi⟩ := (a.trans (e M)).surjective ⟨D,h⟩
      exact ⟨i, congrArg Subtype.val hi⟩
    · rintro ⟨i,rfl⟩
      exact (e M (a i)).property
  have ok (M : Boards x r) (a : Equiv.Perm (Fin r)) :
      IsTverbergPartition x (f M a) := by
    obtain ⟨_, ⟨h1,h2,h3⟩, z,hz⟩ := M.property
    have hm (i : Fin r) : f M a i ∈ M.val := (e M (a i)).property
    refine ⟨fun i => h1 _ (hm i), ?_, ?_, z, fun i => hz _ (hm i)⟩
    · exact fun i j hij => h2 _ (hm i) _ (hm j) fun he =>
        hij (a.injective ((e M).injective (Subtype.ext he)))
    · intro i
      obtain ⟨D,hD,hi⟩ := (h3 i).mp (Finset.mem_univ i)
      obtain ⟨j,rfl⟩ := (mem M a D).mp hD
      exact ⟨j,hi⟩
  let send (p : Equiv.Perm (Fin r) × Boards x r) : tverbergPartitionSet (r := r) x :=
    ⟨f p.2 p.1, ok p.2 p.1⟩
  have hi : Function.Injective send := by
    rintro ⟨a,M⟩ ⟨b,N⟩ h
    have he : f M a = f N b := congrArg Subtype.val h
    have hmn : M = N := by
      apply Subtype.ext
      ext D
      rw [mem M a, mem N b, he]
    subst N
    have hab : a = b := Equiv.ext fun i => (e M).injective (Subtype.ext (congrFun he i))
    rw [hab]
  simpa only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
    Set.fintypeCard_eq_ncard] using Fintype.card_le_of_injective send hi

theorem sum_inject {α β γ : Type} [Fintype β] [Fintype γ]
    (s : Finset α) (T : α → Set β) (B : Set γ) (f : α → β → γ)
    (hm : ∀ a ∈ s, ∀ b ∈ T a, f a b ∈ B)
    (hi : ∀ a ∈ s, ∀ b ∈ T a, ∀ a' ∈ s, ∀ b' ∈ T a', f a b = f a' b' → a = a' ∧ b = b') :
    ∑ a ∈ s, (T a).ncard ≤ B.ncard := by
  classical
  let t := s.sigma fun a => (T a).toFinset
  have h : t.card ≤ B.toFinset.card := by
    apply Finset.card_le_card_of_injOn (fun p => f p.1 p.2)
    · rintro ⟨a,b⟩ hab
      have h' : a ∈ s ∧ b ∈ T a := by simpa [t] using hab
      exact Set.mem_toFinset.mpr (hm a h'.1 b h'.2)
    · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
      have h₁ : a ∈ s ∧ b ∈ T a := by simpa [t] using hab
      have h₂ : c ∈ s ∧ d ∈ T c := by simpa [t] using hcd
      obtain ⟨rfl,rfl⟩ := hi a h₁.1 b h₁.2 c h₂.1 d h₂.2 he
      rfl
  simpa only [t, Finset.card_sigma, ← Set.ncard_eq_toFinset_card'] using h

end PlaneCount


namespace PlaneCount

open OMA.S_sierksma_tverberg_partitions_conjecture
open Classical
variable {n : ℕ}

theorem word_lower (x : Conf n) (z e : Point) (S : Block n) (h : free x z e S)
    (m : ℕ) (hl : (word x z e S).length = m * 3) :
    birch m (word x z e S) ≤ (Tiles x z S m).ncard := by
  obtain ⟨hd, he, hs⟩ := (sorted_spec x z e S h).1
  unfold word at hl ⊢
  rw [List.length_map] at hl
  have hmain := tiles_lower x z (bit x z e) m (orderAt x z e S) hd hl
  rw [he] at hmain
  apply hmain
  intro i j k hsub hb hc
  have ht := hs.sublist hsub
  have hij := (List.pairwise_cons.mp ht).1 j (by simp)
  have hjk := (List.pairwise_cons.mp (List.pairwise_cons.mp ht).2).1 k (by simp)
  have hv : ∀ a ∈ [i,j,k], det e (x a - z) ≠ 0 := by
    intro a ha
    apply h.1
    rw [← he, List.mem_toFinset]
    exact hsub.subset ha
  exact alternating x z e i j k (hv i (by simp)) (hv j (by simp)) (hv k (by simp))
    hij hjk hb hc

theorem frame (x : Conf n) (hx : GP x) (a : Place n) (ha : a ∈ places x) :
    free x (center x a) (axis x a) (unused a) ∧
    flat (row x a) = word x (center x a) (axis x a) (unused a) := by
  rcases a with i | ⟨p,q⟩
  · exact ⟨site_free x hx i, rfl⟩
  · have hc : (p,q) ∈ crossings x := Finset.inr_mem_disjSum.mp ha
    obtain ⟨hpq,hc'⟩ := Finset.mem_filter.mp hc
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hpq
    obtain ⟨hf,ht⟩ := event_free x hx p q hp (Finset.mem_filter.mpr ⟨hq,hc'.1⟩)
    exact ⟨hf, split_join x p q hf ht⟩

theorem row_size (k : ℕ) (hk : 2 ≤ k) (x : Conf (k * 3 + 1)) (hx : GP x)
    (a : Place (k * 3 + 1)) (ha : a ∈ places x) : Size k (row x a) := by
  obtain ⟨hf,he⟩ := frame x hx a ha
  obtain ⟨hd,hl,_⟩ := (sorted_spec _ _ _ _ hf).1
  have h : (flat (row x a)).length = depthIndex k a * 3 := by
    rw [he, word, List.length_map, ← List.toFinset_card_of_nodup hd, hl,
      unused_card k hk x a ha]
  rcases a with i | ⟨p,q⟩
  · exact h
  · exact List.length_append.symm.trans h

theorem board_bound (k : ℕ) (hk : 2 ≤ k) (x : Conf (k * 3 + 1)) (hx : GP x) :
    ∑ a ∈ places x, earn k (row x a) ≤ (Boards x (k + 1)).ncard := by
  apply le_trans _ (sum_inject (places x)
    (fun a => Tiles x (center x a) (unused a) (depthIndex k a)) (Boards x (k + 1))
    (fun a M => fixed a ∪ M)
    (fun a ha => complete_board k hk x a ha (fixed_hull x a ha)) (recover k x))
  apply Finset.sum_le_sum
  intro a ha
  obtain ⟨hf,he⟩ := frame x hx a ha
  have hl : (flat (row x a)).length = depthIndex k a * 3 := by
    have hs := row_size k hk x hx a ha
    rcases a with i | ⟨p,q⟩
    · exact hs
    · exact List.length_append.trans hs
  have hc : earn k (row x a) = birch (depthIndex k a) (flat (row x a)) := by
    rcases a with i | ⟨p,q⟩ <;> rfl
  rw [hc, he]
  rw [he] at hl
  exact word_lower _ _ _ _ hf _ hl

theorem edge_balance (x : Conf n) (hx : GP x) (F : Potential) (hF : Anti F)
    (p : Edge n) (hp : p ∈ edges n) :
    F (outgoing x p.1 p.2) + F (outgoing x p.2 p.1) +
      ∑ q ∈ events x p, step x F p q = 0 := by
  have hj := telescope (events x p) (timeAt x p) (fun u => F (moving x p u))
    (step x F p) (fun _ hq => (Finset.mem_filter.mp hq).2.2.2)
    (time_unique x hx p hp)
    (by
      intro v hv hr
      obtain ⟨d,hd,he⟩ := regular_interval x hx p hp v hv hr
      exact ⟨d,hd,fun u hu => congrArg F (he u hu)⟩)
    (by
      intro q hq
      obtain ⟨hf,ht⟩ := event_free x hx p q hp hq
      obtain ⟨L,R,hj,d,hd,hl,hr⟩ := adjacent x hx p q hp hq hf ht
      exact ⟨F L,F R,hj F,d,hd,fun u hu => congrArg F (hl u hu),
        fun u hu => congrArg F (hr u hu)⟩)
  obtain ⟨h₀,h₁⟩ := ends_word x hx p hp
  rw [h₁, h₀, hF (outgoing x p.2 p.1)] at hj
  omega

theorem balance (x : Conf n) (hx : GP x) (F : Potential) (hF : Anti F) :
    ∑ a ∈ places x, delta F (row x a) = 0 := by
  have hs : ∑ i, delta F (row x (.inl i)) =
      ∑ p ∈ edges n, (F (outgoing x p.1 p.2) + F (outgoing x p.2 p.1)) := by
    rw [← endpoint_sum (fun i j => F (outgoing x i j))]
    apply Finset.sum_congr rfl
    intro i _
    have hf := site_free x hx i
    obtain ⟨hd,hl,_⟩ := (sorted_spec _ _ _ _ hf).1
    exact (marks_sum _ hd (bit x (x i) (refDir x i)) F (fun j => F (outgoing x i j))
      (fun A j B he => congrArg F (expose x hx i j A B hf he))).trans (by rw [hl])
  have hc : ∑ c ∈ crossings x, delta F (row x (.inr c)) =
      ∑ p ∈ edges n, ∑ q ∈ events x p, step x F p q := by
    rw [collect x (step x F) (fun p _ q _ h => if_neg h)]
    apply Finset.sum_congr rfl
    rintro ⟨p,q⟩ h
    have h' : Cross x p q := (Finset.mem_filter.mp h).2
    change jump F (splitAtLine x p q).1 (splitAtLine x p q).2 +
      jump F (splitAtLine x p q).2 (bar (splitAtLine x p q).1) =
      step x F p q + step x F q p
    simp only [step, if_pos h'.1, if_pos h'.2.1, exchange x hx p q h]
  rw [places, Finset.sum_disjSum, hs, hc, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero (edge_balance x hx F hF)

theorem generic_count (k : ℕ) (hk : k = 2 ∨ k = 3) (x : Conf (k * 3 + 1)) (hx : GP x) :
    (k+1).factorial * k.factorial ^ 2 ≤ (tverbergPartitionSet (r := k+1) x).ncard := by
  have hd : ∑ a ∈ places x, due (row x a) = (↑(k * 3 + 1 : ℕ) : ℤ) := by
    rw [places, Finset.sum_disjSum]
    simp [row, due]
  have hk' : 2 ≤ k := by omega
  have hb := pay (places x) (row x) hk (row_size k hk' x hx) hd (balance x hx)
  exact (Nat.mul_le_mul_left _ (hb.trans (board_bound k hk' x hx))).trans (ordered x)

theorem arbitrary_count (k : ℕ) (hk : k = 2 ∨ k = 3) (x : Conf (k * 3 + 1)) :
    (k+1).factorial * k.factorial ^ 2 ≤ (tverbergPartitionSet (r := k+1) x).ncard := by
  obtain ⟨U,hu,hx,hsub⟩ := stable x (k+1)
  obtain ⟨y,hy,hg⟩ := generic_in_open U hu ⟨x,hx⟩
  exact (generic_count k hk y hg).trans (Set.ncard_le_ncard (hsub y hy))

end PlaneCount

theorem OMA.solution : OMA.R_sierksma_tverberg_partitions_conjecture_R1_H1_R1_H1_R1.H1 := by
  intro r hr hr' x
  have he : r = 3 ∨ r = 4 := by omega
  rcases he with rfl | rfl
  · exact PlaneCount.arbitrary_count 2 (Or.inl rfl) x
  · exact PlaneCount.arbitrary_count 3 (Or.inr rfl) x
