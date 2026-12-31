import OMAReductions.R_bounded_cfl_inherent_ambiguity_decidable_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_bounded_cfl_inherent_ambiguity_decidable_R1_H2

abbrev C := ℕ × List ℕ × List ℕ
def gv (l : List ℕ) : ℕ → ℕ := fun i => l.getD i 0
def addL (x y : List ℕ) : List ℕ :=
  (List.range (x.length + y.length)).map fun i => x.getD i 0 + y.getD i 0
lemma gv_add (x y : List ℕ) : gv (addL x y) = gv x + gv y := by
  funext i
  simp only [gv, addL, Pi.add_apply]
  by_cases h : i < x.length + y.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  · have h1 : x.length ≤ i := by omega
    have h2 : y.length ≤ i := by omega
    have h3 : (List.range (x.length + y.length))[i]? = none := by
      rw [List.getElem?_eq_none]; simp; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h1, List.getElem?_eq_none h2, h3]
def addC (x y : C) : C := (x.1 + y.1, addL x.2.1 y.2.1, addL x.2.2 y.2.2)
def ev (x : C) : ℕ × (ℕ → ℕ) × (ℕ → ℕ) := (x.1, gv x.2.1, gv x.2.2)
lemma ev_add (x y : C) : ev (addC x y) = ev x + ev y := by
  simp [ev, addC, gv_add]
def zC : C := (0, [], [])
lemma ev_z : ev zC = 0 := by
  have : gv [] = 0 := by funext i; simp [gv]
  simp [ev, zC, this]
def sums (W : List C) (n : ℕ) : List C :=
  Nat.rec [zC] (fun _ S => S ++ S.flatMap fun x => W.map (addC x)) n
def cl (W : List C) : AddSubmonoid (ℕ × (ℕ → ℕ) × (ℕ → ℕ)) :=
  AddSubmonoid.closure (ev '' {y | y ∈ W})

lemma cl_iff (W : List C) (x) : x ∈ cl W ↔ ∃ l : List C, (∀ y ∈ l, y ∈ W) ∧ (l.map ev).sum = x := by
  constructor
  · intro h
    induction h using AddSubmonoid.closure_induction with
    | mem x hx => obtain ⟨y, hy, rfl⟩ := hx; exact ⟨[y], by simpa using hy, by simp⟩
    | zero => exact ⟨[], by simp, rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨l, h1, rfl⟩ := hx
      obtain ⟨k, h2, rfl⟩ := hy
      exact ⟨l ++ k, fun y hy => (List.mem_append.mp hy).elim (h1 y) (h2 y), by simp⟩
  · rintro ⟨l, h, rfl⟩
    apply AddSubmonoid.list_sum_mem
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact AddSubmonoid.subset_closure ⟨y, h y hy, rfl⟩

lemma sums_of (W : List C) (n : ℕ) : ∀ l : List C, (∀ y ∈ l, y ∈ W) → l.length ≤ n →
    ∃ x ∈ sums W n, ev x = (l.map ev).sum := by
  induction n with
  | zero =>
    intro l _ h
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    exact ⟨zC, by simp [sums], by simp [ev_z]⟩
  | succ n ih =>
    intro l hl h
    cases l with
    | nil =>
      obtain ⟨x, hx, e⟩ := ih [] (by simp) (by simp)
      exact ⟨x, List.mem_append_left _ hx, e⟩
    | cons a l =>
      obtain ⟨x, hx, e⟩ := ih l (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (by simpa using h)
      refine ⟨addC x a, List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr
        ⟨a, hl a (by simp), rfl⟩⟩), ?_⟩
      rw [ev_add, e, List.map_cons, List.sum_cons, add_comm]

lemma sums_cl (W : List C) (n : ℕ) : ∀ x ∈ sums W n, ev x ∈ cl W := by
  induction n with
  | zero =>
    intro x hx
    have : x = zC := by simpa [sums] using hx
    rw [this, ev_z]; exact zero_mem _
  | succ n ih =>
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact ih x h
    · obtain ⟨y, hy, h⟩ := List.mem_flatMap.mp h
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      rw [ev_add]
      exact add_mem (ih y hy) (AddSubmonoid.subset_closure ⟨a, ha, rfl⟩)

lemma greedy {α : Type*} (f : α → ℤ) (a : ℕ) (n : ℕ) : ∀ (L : List α) (p : ℤ), L.length = n →
    (∀ x ∈ L, |f x| ≤ a) → |p| ≤ a → p + (L.map f).sum = 0 →
    ∃ L' : List α, L'.Perm L ∧ ∀ k, |p + ((L'.take k).map f).sum| ≤ a := by
  induction n with
  | zero =>
    intro L p h _ hp _
    have : L = [] := List.length_eq_zero_iff.mp h
    subst this
    exact ⟨[], List.Perm.refl _, by simpa using hp⟩
  | succ n ih =>
    intro L p h hL hp hs
    have hne : L ≠ [] := by rintro rfl; simp at h
    have : ∃ x ∈ L, |p + f x| ≤ a := by
      by_cases h0 : 0 < p
      · obtain ⟨x, hx, h1⟩ := List.exists_lt_of_sum_lt (l := L) (f := f) (g := fun _ => 0)
          (by simp; omega)
        have := hL x hx
        rw [abs_le] at *
        exact ⟨x, hx, by rw [abs_le]; constructor <;> omega⟩
      · obtain ⟨x, hx, h1⟩ := List.exists_le_of_sum_le (l := L) hne (f := fun _ => 0) (g := f)
          (by simp; omega)
        have := hL x hx
        rw [abs_le] at *
        exact ⟨x, hx, by rw [abs_le]; constructor <;> omega⟩
    obtain ⟨x, hx, h1⟩ := this
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
    obtain ⟨L', hp', h2⟩ := ih (s ++ t) (p + f x) (by simp at h ⊢; omega)
      (fun y hy => hL y (by simp at hy ⊢; tauto)) h1 (by simp at hs ⊢; omega)
    refine ⟨x :: L', (hp'.cons x).trans List.perm_middle.symm, ?_⟩
    intro k
    cases k with
    | zero => simpa using hp
    | succ k => simpa [add_assoc] using h2 k

lemma block {α : Type*} (f : α → ℤ) (a : ℕ) (L : List α) (hne : L ≠ [])
    (hL : ∀ x ∈ L, |f x| ≤ a) (hs : (L.map f).sum = 0) :
    ∃ B R : List α, B ≠ [] ∧ B.length ≤ 2 * a + 1 ∧ (B.map f).sum = 0 ∧ (B ++ R).Perm L := by
  obtain ⟨L', hp, h⟩ := greedy f a _ L 0 rfl hL (by simp) (by simpa using hs)
  simp only [zero_add] at h
  by_cases hl : L'.length ≤ 2 * a + 1
  · refine ⟨L', [], ?_, hl, ?_, by simpa using hp⟩
    · rintro rfl; exact hne hp.nil_eq.symm
    · rw [← hs]; exact (hp.map f).sum_eq
  · push Not at hl
    obtain ⟨i, hi, j, hj, hij, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (2 * a + 2)) (t := Finset.Icc (-(a:ℤ)) a)
      (f := fun k => ((L'.take k).map f).sum) (by simp; omega)
      (by intro k _; have := h k; rw [abs_le] at this; simpa using this)
    have key : ∀ i j : ℕ, i < j → j < 2 * a + 2 →
        ((L'.take i).map f).sum = ((L'.take j).map f).sum →
        ∃ B R : List α, B ≠ [] ∧ B.length ≤ 2 * a + 1 ∧ (B.map f).sum = 0 ∧ (B ++ R).Perm L := by
      intro i j hij hj he
      have e1 : L'.take j = L'.take i ++ (L'.take j).drop i := by
        conv_lhs => rw [← List.take_append_drop i (L'.take j)]
        rw [List.take_take, min_eq_left hij.le]
      refine ⟨(L'.take j).drop i, L'.take i ++ L'.drop j, ?_, ?_, ?_, ?_⟩
      · intro h0
        have := congrArg List.length h0
        simp at this; omega
      · simp; omega
      · rw [e1, List.map_append, List.sum_append] at he
        omega
      · refine List.Perm.trans ?_ hp
        have e2 : L' = L'.take i ++ (L'.take j).drop i ++ L'.drop j := by
          rw [← e1, List.take_append_drop]
        conv_rhs => rw [e2]
        rw [← List.append_assoc]
        exact List.perm_append_comm.append_right _
    simp only [Finset.mem_range] at hi hj
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact key i j h1 hj he
    · exact key j i h1 hi he.symm

def bd (W : List C) : ℕ := (W.map fun w => w.2.1.sum + w.2.2.sum).sum
def elim (e : ℕ) (W : List C) : List C :=
  (sums W (2 * bd W + 1)).filter fun x => x.2.1.getD e 0 = x.2.2.getD e 0

lemma mem_le_sum (l : List ℕ) : ∀ x ∈ l, x ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · simp
    · have := ih x h; simp; omega
lemma getD_le_sum (l : List ℕ) (i : ℕ) : l.getD i 0 ≤ l.sum := by
  by_cases h : i < l.length
  · rw [List.getD_eq_getElem _ _ h]; exact mem_le_sum l _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (by omega)]; omega

def df (e : ℕ) : (ℕ × (ℕ → ℕ) × (ℕ → ℕ)) →+ ℤ where
  toFun x := (x.2.1 e : ℤ) - x.2.2 e
  map_zero' := by simp
  map_add' x y := by simp; ring

lemma elim_iff (e : ℕ) (W : List C) (x) :
    x ∈ cl (elim e W) ↔ x ∈ cl W ∧ x.2.1 e = x.2.2 e := by
  constructor
  · intro h
    induction h using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      have := List.mem_filter.mp hy
      exact ⟨sums_cl _ _ _ this.1, by simpa [ev, gv] using this.2⟩
    | zero => exact ⟨zero_mem _, rfl⟩
    | add x y _ _ hx hy =>
      exact ⟨add_mem hx.1 hy.1, by simp [hx.2, hy.2]⟩
  · rintro ⟨h, he⟩
    obtain ⟨l, hl, rfl⟩ := (cl_iff _ _).mp h
    have hz : df e (l.map ev).sum = 0 := by simp [df, he]
    clear he h
    induction hn : l.length using Nat.strong_induction_on generalizing l with
    | _ n ih =>
      by_cases h0 : l = []
      · subst h0; simp
      · have bound : ∀ x ∈ l, |df e (ev x)| ≤ (bd W : ℕ) := by
          intro x hx
          have h1 : x.2.1.sum + x.2.2.sum ≤ bd W :=
            mem_le_sum _ _ (List.mem_map.mpr ⟨x, hl x hx, rfl⟩)
          have h2 := getD_le_sum x.2.1 e
          have h3 := getD_le_sum x.2.2 e
          simp only [df, ev, gv, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          rw [abs_le]; constructor <;> omega
        have hs : (l.map fun x => df e (ev x)).sum = 0 := by
          rw [map_list_sum, List.map_map] at hz; exact hz
        obtain ⟨B, R, hB, hlen, hB0, hp⟩ := block (fun x => df e (ev x)) (bd W) l h0 bound hs
        have hsub : ∀ y ∈ B ++ R, y ∈ W := fun y hy => hl y (hp.mem_iff.mp hy)
        rw [← (hp.map ev).sum_eq, List.map_append, List.sum_append]
        rw [← (hp.map _).sum_eq, List.map_append, List.sum_append, hB0, zero_add] at hs
        apply add_mem
        · obtain ⟨x, hx, ex⟩ := sums_of W _ B (fun y hy => hsub y (by simp [hy])) hlen
          rw [← ex]
          refine AddSubmonoid.subset_closure ⟨x, List.mem_filter.mpr ⟨hx, ?_⟩, rfl⟩
          have : df e (ev x) = 0 := by
            rw [ex, map_list_sum, List.map_map]; exact hB0
          simp only [df, ev, gv, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
          simp only [decide_eq_true_eq]
          omega
        · refine ih R.length ?_ R (fun y hy => hsub y (by simp [hy])) ?_ rfl
          · have := hp.length_eq
            have : 0 < B.length := List.length_pos_iff.mpr hB
            simp at *; omega
          · rw [map_list_sum, List.map_map]; exact hs

def solve (d : ℕ) (W : List C) : List C := Nat.rec W (fun e W => elim e W) d
lemma solve_iff (d : ℕ) (W : List C) (x) :
    x ∈ cl (solve d W) ↔ x ∈ cl W ∧ ∀ e < d, x.2.1 e = x.2.2 e := by
  induction d with
  | zero => simp [solve]
  | succ d ih =>
    change x ∈ cl (elim d (solve d W)) ↔ _
    rw [elim_iff, ih, Nat.forall_lt_succ_right, and_assoc]

def feasC (d : ℕ) (W : List C) : Bool := decide (∃ x ∈ solve d W, x.1 = 1)
lemma feasC_iff (d : ℕ) (W : List C) :
    feasC d W = true ↔ ∃ x ∈ cl W, x.1 = 1 ∧ ∀ e < d, x.2.1 e = x.2.2 e := by
  simp only [feasC, decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, h1⟩
    have := (solve_iff d W (ev x)).mp (AddSubmonoid.subset_closure ⟨x, hx, rfl⟩)
    exact ⟨ev x, this.1, h1, this.2⟩
  · rintro ⟨x, hx, h1, h2⟩
    have h := (solve_iff d W x).mpr ⟨hx, h2⟩
    clear hx h2
    induction h using AddSubmonoid.closure_induction with
    | mem x hx => obtain ⟨y, hy, rfl⟩ := hx; exact ⟨y, hy, h1⟩
    | zero => simp at h1
    | add x y _ _ hx hy =>
      have : x.1 + y.1 = 1 := h1
      by_cases h : x.1 = 1
      · exact hx h
      · exact hy (by omega)

def feas (d : ℕ) (A b B : List ℕ) (P : List (List ℕ)) : Bool :=
  feasC d ((1, A, b) :: (0, B, []) :: P.map fun p => (0, [], p))
def vd (d : ℕ) (l : List ℕ) : Fin d → ℕ := fun i => l.getD i.val 0
def Sp (d : ℕ) (P : List (List ℕ)) : AddSubmonoid (Fin d → ℕ) :=
  AddSubmonoid.closure (vd d '' {p | p ∈ P})

lemma feas_iff (d : ℕ) (A b B : List ℕ) (P : List (List ℕ)) :
    feas d A b B P = true ↔ ∃ j : ℕ, ∃ y ∈ Sp d P, vd d A + j • vd d B = vd d b + y := by
  have g0 : gv [] = 0 := by funext i; simp [gv]
  rw [feas, feasC_iff]
  constructor
  · rintro ⟨x, hx, h1, h2⟩
    have : ∃ j : ℕ, ∃ y : ℕ → ℕ, (fun i : Fin d => y i) ∈ Sp d P ∧
        x.2.1 = x.1 • gv A + j • gv B ∧ x.2.2 = x.1 • gv b + y := by
      clear h1 h2
      induction hx using AddSubmonoid.closure_induction with
      | mem x hx =>
        obtain ⟨y, hy, rfl⟩ := hx
        simp only [Set.mem_ofPred_eq, List.mem_cons, List.mem_map] at hy
        rcases hy with rfl | rfl | ⟨p, hp, rfl⟩
        · exact ⟨0, 0, zero_mem _, by simp [ev], by simp [ev]⟩
        · exact ⟨1, 0, zero_mem _, by simp [ev], by simp [ev, g0]⟩
        · exact ⟨0, gv p, AddSubmonoid.subset_closure ⟨p, hp, rfl⟩, by simp [ev, g0], by simp [ev]⟩
      | zero => exact ⟨0, 0, zero_mem _, by simp, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨j, u, a1, a2, a3⟩ := hx
        obtain ⟨k, w, b1, b2, b3⟩ := hy
        refine ⟨j + k, u + w, add_mem a1 b1, ?_, ?_⟩
        · simp only [Prod.snd_add, Prod.fst_add, a2, b2, add_smul]; abel
        · simp only [Prod.snd_add, Prod.fst_add, a3, b3, add_smul]; abel
    obtain ⟨j, y, hy, e1, e2⟩ := this
    refine ⟨j, _, hy, ?_⟩
    funext i
    have := h2 i i.2
    rw [e1, e2, h1] at this
    simpa [gv, vd] using this
  · rintro ⟨j, y, hy, he⟩
    set W : List C := (1, A, b) :: (0, B, []) :: P.map fun p => (0, [], p) with hW
    have : ∃ y' : ℕ → ℕ, (fun i : Fin d => y' i) = y ∧ (0, 0, y') ∈ cl W := by
      clear he
      induction hy using AddSubmonoid.closure_induction with
      | mem x hx =>
        obtain ⟨p, hp, rfl⟩ := hx
        refine ⟨gv p, rfl, AddSubmonoid.subset_closure ⟨(0, [], p), ?_, by simp [ev, g0]⟩⟩
        simp only [hW, Set.mem_ofPred_eq, List.mem_cons, List.mem_map]
        exact Or.inr (Or.inr ⟨p, hp, rfl⟩)
      | zero => exact ⟨0, rfl, zero_mem _⟩
      | add x y _ _ hx hy =>
        obtain ⟨u, rfl, h1⟩ := hx
        obtain ⟨w, rfl, h2⟩ := hy
        exact ⟨u + w, rfl, by simpa using add_mem h1 h2⟩
    obtain ⟨y', rfl, hy'⟩ := this
    refine ⟨ev (1, A, b) + j • ev (0, B, []) + (0, 0, y'), add_mem (add_mem ?_ (nsmul_mem ?_ _)) hy',
      by simp [ev], ?_⟩
    · exact AddSubmonoid.subset_closure ⟨_, by simp [hW], rfl⟩
    · exact AddSubmonoid.subset_closure ⟨_, by simp [hW], rfl⟩
    · intro e he'
      have := congrFun he ⟨e, he'⟩
      simpa [ev, gv, vd] using this
section Comp
open Primrec
abbrev LA := List ℕ × List (List ℕ)
abbrev EN := List ℕ × ℕ × List ℕ
def lin (d m : ℕ) (c r : List ℕ) : List ℕ :=
  (List.range d).map fun i => m * c.getD i 0 + r.getD i 0
def box (d m : ℕ) : List (List ℕ) :=
  Nat.rec [[]] (fun _ S => S.flatMap fun l => (List.range m).map fun a => a :: l) d
def beta (a : LA) : ℕ := a.1.sum + (a.2.map List.sum).sum + 1
def ok1 (d m : ℕ) (r : List ℕ) (a : LA) (c : List ℕ) : Bool := feas d (lin d m c r) a.1 [] a.2
def ok2 (d M : ℕ) (v : List ℕ) (a : LA) (c : List ℕ) : Bool := feas d (lin d M c v) [] [] a.2
def ok3 (d m : ℕ) (r : List ℕ) (M : ℕ) (v : List ℕ) (a : LA) (c : List ℕ) : Bool :=
  feas d (lin d m c r) a.1 (lin d M c v) a.2
def sec (d m : ℕ) (r : List ℕ) (L : List LA) : List LA :=
  L.flatMap fun a => ((box d (beta a)).filter fun c => ok1 d m r a c).map fun c => (c, a.2)
def chkE (d m : ℕ) (L : List LA) (e : EN) : Bool :=
  (box d m).any (fun x => decide (x = e.1)) && (!(e.2.1 == 0) && (m % e.2.1 == 0 &&
    ((box d (e.2.1 + 1)).any (fun x => decide (x = e.2.2)) &&
      L.all fun a => (box d (beta a)).all fun c =>
        (ok1 d m e.1 a c && ok2 d e.2.1 e.2.2 a c) || !(ok3 d m e.1 e.2.1 e.2.2 a c))))
def chk (q : ℕ × List LA) (o : ℕ × List EN) : Bool :=
  !(o.1 == 0) && ((box q.1 o.1).all (fun r => o.2.any fun e => decide (e.1 = r)) &&
    o.2.all fun e => chkE q.1 o.1 q.2 e)
def out (q : ℕ × List LA) (o : ℕ × List EN) : List (ℕ × List ℕ × List LA) :=
  o.2.map fun e => (e.2.1, e.2.2, sec q.1 o.1 e.1 q.2)

variable {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]

lemma pFilter {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).filter (p a) := by
  refine (Primrec.list_flatMap hf (g := fun a b => cond (p a b) [b] [])
    (Primrec.cond hp (Primrec.list_cons.comp Primrec.snd (Primrec.const []))
      (Primrec.const []))).of_eq ?_
  intro a
  induction f a with
  | nil => rfl
  | cons b l ih => cases h : p a b <;> simp [List.flatMap_cons, h, ih]
lemma pAll {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).all (p a) := by
  refine (Primrec.list_foldr (h := fun a (x : β × Bool) => p a x.1 && x.2) hf (Primrec.const true)
    (Primrec.and.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))).of_eq ?_
  intro a
  induction f a with
  | nil => rfl
  | cons b l ih => simp only [List.foldr_cons, ih, List.all_cons]
lemma pAny {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).any (p a) := by
  refine (Primrec.list_foldr (h := fun a (x : β × Bool) => p a x.1 || x.2) hf (Primrec.const false)
    (Primrec.or.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))).of_eq ?_
  intro a
  induction f a with
  | nil => rfl
  | cons b l ih => simp only [List.foldr_cons, ih, List.any_cons]
lemma pSum : Primrec (List.sum : List ℕ → ℕ) := by
  refine (Primrec.list_foldr (f := fun l : List ℕ => l) (g := fun _ => 0)
    (h := fun _ (x : ℕ × ℕ) => x.1 + x.2) Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))).of_eq ?_
  intro l
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.foldr_cons, ih, List.sum_cons]
lemma pGet {f : α → List ℕ} {g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => (f a).getD (g a) 0 := (Primrec.list_getD 0).comp hf hg
lemma pEq {f g : α → β} [DecidableEq β] (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a == g a := Primrec.beq.comp hf hg
lemma pNe {f g : α → β} [DecidableEq β] (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => !(f a == g a) := Primrec.not.comp (pEq hf hg)

lemma pAddL {f g : α → List ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => addL (f a) (g a) :=
  Primrec.list_map (Primrec.list_range.comp (Primrec.nat_add.comp (Primrec.list_length.comp hf)
    (Primrec.list_length.comp hg)))
    (Primrec.nat_add.comp (pGet (hf.comp Primrec.fst) Primrec.snd)
      (pGet (hg.comp Primrec.fst) Primrec.snd))
lemma pAddC : Primrec₂ addC :=
  Primrec.pair (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    (Primrec.pair
      (pAddL (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (pAddL (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
lemma pSums : Primrec₂ sums := by
  refine Primrec.nat_rec (f := fun _ : List C => [zC])
    (g := fun W (p : ℕ × List C) => p.2 ++ p.2.flatMap fun x => W.map (addC x)) (Primrec.const _) ?_
  refine Primrec.list_append.comp (Primrec.snd.comp Primrec.snd) ?_
  refine Primrec.list_flatMap (Primrec.snd.comp Primrec.snd) ?_
  refine Primrec.list_map (Primrec.fst.comp Primrec.fst) ?_
  exact pAddC.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
lemma pBd : Primrec bd :=
  pSum.comp (Primrec.list_map Primrec.id (Primrec.nat_add.comp
    (pSum.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
    (pSum.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
lemma pElim : Primrec₂ elim := by
  have h : Primrec fun x : ℕ × List C => (sums x.2 (2 * bd x.2 + 1)).filter
      fun y => y.2.1.getD x.1 0 == y.2.2.getD x.1 0 := by
    refine pFilter (pSums.comp Primrec.snd (Primrec.succ.comp (Primrec.nat_mul.comp
      (Primrec.const 2) (pBd.comp Primrec.snd)))) ?_
    exact pEq (pGet (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.fst.comp Primrec.fst))
      (pGet (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (Primrec.fst.comp Primrec.fst))
  exact h.of_eq fun x => rfl
lemma pSolve : Primrec₂ fun (W : List C) d => solve d W :=
  Primrec.nat_rec (f := fun W : List C => W) (g := fun _ (p : ℕ × List C) => elim p.1 p.2)
    Primrec.id (pElim.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
lemma pFeasC : Primrec₂ feasC := by
  have h : Primrec fun x : ℕ × List C => (solve x.1 x.2).any fun y => y.1 == 1 :=
    pAny (pSolve.comp Primrec.snd Primrec.fst)
      (pEq (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
  refine h.of_eq fun x => ?_
  rw [Bool.eq_iff_iff]
  simp [feasC]
lemma pFeas {d : α → ℕ} {A b B : α → List ℕ} {P : α → List (List ℕ)} (hd : Primrec d)
    (hA : Primrec A) (hb : Primrec b) (hB : Primrec B) (hP : Primrec P) :
    Primrec fun a => feas (d a) (A a) (b a) (B a) (P a) := by
  refine pFeasC.comp hd (Primrec.list_cons.comp ((Primrec.const 1).pair (hA.pair hb))
    (Primrec.list_cons.comp ((Primrec.const 0).pair (hB.pair (Primrec.const [])))
      (Primrec.list_map hP ?_)))
  exact (Primrec.const 0).pair ((Primrec.const []).pair Primrec.snd)
lemma pLin {d m : α → ℕ} {c r : α → List ℕ} (hd : Primrec d) (hm : Primrec m)
    (hc : Primrec c) (hr : Primrec r) : Primrec fun a => lin (d a) (m a) (c a) (r a) :=
  Primrec.list_map (Primrec.list_range.comp hd) (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (hm.comp Primrec.fst) (pGet (hc.comp Primrec.fst) Primrec.snd))
    (pGet (hr.comp Primrec.fst) Primrec.snd))
lemma pBox {d m : α → ℕ} (hd : Primrec d) (hm : Primrec m) : Primrec fun a => box (d a) (m a) := by
  have h : Primrec₂ fun (m d : ℕ) => box d m := by
    refine Primrec.nat_rec (f := fun _ : ℕ => [[]]) (g := fun m (p : ℕ × List (List ℕ)) =>
      p.2.flatMap fun l => (List.range m).map fun a => a :: l) (Primrec.const _) ?_
    refine Primrec.list_flatMap (Primrec.snd.comp Primrec.snd) ?_
    refine Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) ?_
    exact Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)
  exact h.comp hm hd
lemma pBeta : Primrec beta :=
  Primrec.succ.comp (Primrec.nat_add.comp (pSum.comp Primrec.fst)
    (pSum.comp (Primrec.list_map Primrec.snd (pSum.comp Primrec.snd))))
lemma pSec {d m : α → ℕ} {r : α → List ℕ} {L : α → List LA} (hd : Primrec d) (hm : Primrec m)
    (hr : Primrec r) (hL : Primrec L) : Primrec fun a => sec (d a) (m a) (r a) (L a) := by
  refine Primrec.list_flatMap hL ?_
  refine Primrec.list_map (pFilter (pBox (hd.comp Primrec.fst) (pBeta.comp Primrec.snd)) ?_) ?_
  · have d' := hd.comp (Primrec.fst.comp (Primrec.fst (α := α × LA) (β := List ℕ)))
    exact pFeas d' (pLin d' (hm.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
      (hr.comp (Primrec.fst.comp Primrec.fst))) (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.const []) (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  · exact Primrec.pair Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
lemma pOut : Primrec₂ out := by
  refine Primrec.list_map (Primrec.snd.comp Primrec.snd) ?_
  refine Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) ?_)
  exact pSec (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
lemma pChkE {d m : α → ℕ} {L : α → List LA} {e : α → EN} (hd : Primrec d) (hm : Primrec m)
    (hL : Primrec L) (he : Primrec e) : Primrec fun a => chkE (d a) (m a) (L a) (e a) := by
  have hr := Primrec.fst.comp he
  have hM := Primrec.fst.comp (Primrec.snd.comp he)
  have hv := Primrec.snd.comp (Primrec.snd.comp he)
  refine Primrec.and.comp (pAny (pBox hd hm) (pEq Primrec.snd (hr.comp Primrec.fst))) ?_
  refine Primrec.and.comp (pNe hM (Primrec.const 0)) ?_
  refine Primrec.and.comp (pEq (Primrec.nat_mod.comp hm hM) (Primrec.const 0)) ?_
  refine Primrec.and.comp (pAny (pBox hd (Primrec.succ.comp hM))
    (pEq Primrec.snd (hv.comp Primrec.fst))) ?_
  refine pAll hL (pAll (pBox (hd.comp Primrec.fst) (pBeta.comp Primrec.snd)) ?_)
  have f2 := Primrec.fst.comp (Primrec.fst (α := α × LA) (β := List ℕ))
  have hb := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst (α := α × LA) (β := List ℕ)))
  have hP := Primrec.snd.comp (Primrec.snd.comp (Primrec.fst (α := α × LA) (β := List ℕ)))
  have l1 := pLin (hd.comp f2) (hm.comp f2) Primrec.snd (hr.comp f2)
  have l2 := pLin (hd.comp f2) (hM.comp f2) Primrec.snd (hv.comp f2)
  exact Primrec.or.comp (Primrec.and.comp
    (pFeas (hd.comp f2) l1 hb (Primrec.const []) hP)
    (pFeas (hd.comp f2) l2 (Primrec.const []) (Primrec.const []) hP))
    (Primrec.not.comp (pFeas (hd.comp f2) l1 hb l2 hP))
lemma pChk : Primrec₂ chk := by
  have ho := Primrec.fst.comp (Primrec.snd (α := ℕ × List LA) (β := ℕ × List EN))
  have hE := Primrec.snd.comp (Primrec.snd (α := ℕ × List LA) (β := ℕ × List EN))
  have hd := Primrec.fst.comp (Primrec.fst (α := ℕ × List LA) (β := ℕ × List EN))
  have hL := Primrec.snd.comp (Primrec.fst (α := ℕ × List LA) (β := ℕ × List EN))
  refine Primrec.and.comp (pNe ho (Primrec.const 0)) (Primrec.and.comp ?_ ?_)
  · refine pAll (pBox hd ho) (pAny (hE.comp Primrec.fst) ?_)
    exact pEq (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)
  · exact pAll hE (pChkE (hd.comp Primrec.fst) (ho.comp Primrec.fst) (hL.comp Primrec.fst)
      Primrec.snd)

lemma search (c : α → β → Bool) (hc : Primrec₂ c) (h : ∀ a, ∃ b, c a b = true) :
    ∃ f : α → β, Computable f ∧ ∀ a, c a (f a) = true := by
  let p : α → ℕ → Bool := fun a n =>
    Option.casesOn (motive := fun _ => Bool) (Encodable.decode (α := β) n) false (fun b => c a b)
  have hp : Primrec₂ p := by
    refine Primrec.option_casesOn (Primrec.decode.comp Primrec.snd) (Primrec.const false) ?_
    exact hc.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have ex : ∀ a, ∃ n, p a n = true := by
    intro a
    obtain ⟨b, hb⟩ := h a
    exact ⟨Encodable.encode b, by simp only [p, Encodable.encodek]; exact hb⟩
  let g : α → ℕ := fun a => Nat.find (p := fun n => p a n = true) (ex a)
  have gs : ∀ a, p a (g a) = true := fun a => Nat.find_spec (p := fun n => p a n = true) (ex a)
  have gm : ∀ a m, m < g a → ¬ p a m = true := fun a m h =>
    Nat.find_min (p := fun n => p a n = true) (ex a) h
  have hg : Computable g := by
    have h1 : Partrec fun a : α => Nat.rfind fun n => Part.some (p a n) :=
      Partrec.rfind (hp.to_comp.partrec₂)
    refine h1.of_eq fun a => ?_
    apply Part.eq_some_iff.mpr
    refine (@Nat.mem_rfind (fun n => Part.some (p a n)) (g a)).mpr ⟨by simpa using (gs a).symm, fun {m} hm => ?_⟩
    have := gm a m hm
    simpa using this
  have key : ∀ a, ∃ b, Encodable.decode (α := β) (g a) = some b ∧ c a b = true := by
    intro a
    have := gs a
    simp only [p] at this
    cases hd : Encodable.decode (α := β) (g a) with
    | none => rw [hd] at this; simp at this
    | some b => rw [hd] at this; exact ⟨b, rfl, this⟩
  choose f h1 h2 using key
  refine ⟨f, ?_, h2⟩
  rw [← Computable.option_some_iff]
  exact (Computable.decode.comp hg).of_eq h1
end Comp
section Sem
lemma mem_box (d m : ℕ) : ∀ l : List ℕ, l ∈ box d m ↔ l.length = d ∧ ∀ x ∈ l, x < m := by
  induction d with
  | zero => intro l
            change l ∈ [[]] ↔ _
            simp only [List.mem_singleton, List.length_eq_zero_iff]
            constructor
            · rintro rfl; simp
            · exact fun h => h.1
  | succ d ih =>
    intro l
    change l ∈ (box d m).flatMap _ ↔ _
    simp only [List.mem_flatMap, List.mem_map, List.mem_range, ih]
    constructor
    · rintro ⟨k, ⟨h1, h2⟩, a, ha, rfl⟩
      exact ⟨by simp [h1], by simpa using ⟨ha, h2⟩⟩
    · rintro ⟨h1, h2⟩
      cases l with
      | nil => simp at h1
      | cons a k =>
        exact ⟨k, ⟨by simpa using h1, fun x hx => h2 x (by simp [hx])⟩, a, h2 a (by simp), rfl⟩
lemma vd_ofFn {d : ℕ} (x : Fin d → ℕ) : vd d (List.ofFn x) = x := by
  funext i
  simp [vd, List.getD_eq_getElem?_getD]
lemma ofFn_box {d m : ℕ} (x : Fin d → ℕ) (h : ∀ i, x i < m) : List.ofFn x ∈ box d m := by
  rw [mem_box]
  refine ⟨by simp, fun y hy => ?_⟩
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hy
  exact h i
lemma box_lt {d m : ℕ} {l : List ℕ} (h : l ∈ box d m) (i : Fin d) : vd d l i < m := by
  obtain ⟨h1, h2⟩ := (mem_box d m l).mp h
  have hi : i.val < l.length := by rw [h1]; exact i.2
  change l.getD i.val 0 < m
  rw [List.getD_eq_getElem _ _ hi]
  exact h2 _ (List.getElem_mem hi)
lemma vd_lin (d m : ℕ) (c r : List ℕ) : vd d (lin d m c r) = m • vd d c + vd d r := by
  funext i
  simp [vd, lin, List.getD_eq_getElem?_getD, List.getElem?_range i.2]
lemma vd_nil (d : ℕ) : vd d [] = 0 := by funext i; simp [vd]

lemma Sp_iff (d : ℕ) (P : List (List ℕ)) (y : Fin d → ℕ) :
    y ∈ Sp d P ↔ ∃ u : Fin P.length → ℕ, y = ∑ i, u i • vd d (P.get i) := by
  constructor
  · intro h
    induction h using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨p, hp, rfl⟩ := hx
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
      refine ⟨Pi.single i 1, ?_⟩
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · simp
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨w, rfl⟩ := hy
      exact ⟨u + w, by simp [add_smul, Finset.sum_add_distrib]⟩
  · rintro ⟨u, rfl⟩
    refine sum_mem fun i _ => nsmul_mem ?_ _
    exact AddSubmonoid.subset_closure ⟨P.get i, List.get_mem P i, rfl⟩

lemma sum_get_le (d : ℕ) (j : Fin d) (P : List (List ℕ)) :
    ∑ i : Fin P.length, vd d (P.get i) j ≤ (P.map List.sum).sum := by
  induction P with
  | nil => simp
  | cons p P ih =>
    have := getD_le_sum p j
    simp only [List.length_cons, Fin.sum_univ_succ, List.map_cons, List.sum_cons]
    exact add_le_add this ih

lemma reduce {d m : ℕ} (hm : 0 < m) (a : LA) (x r y : Fin d → ℕ) (hr : ∀ i, r i < m)
    (hy : y ∈ Sp d a.2) (he : m • x + r = vd d a.1 + y) :
    ∃ c : Fin d → ℕ, (∀ i, c i < beta a) ∧ (∃ z ∈ Sp d a.2, m • c + r = vd d a.1 + z) ∧
      ∃ z ∈ Sp d a.2, x = c + z := by
  obtain ⟨u, rfl⟩ := (Sp_iff _ _ _).mp hy
  set z := ∑ i, (u i / m) • vd d (a.2.get i) with hz
  set y' := ∑ i, (u i % m) • vd d (a.2.get i) with hy'
  have split : ∑ i, u i • vd d (a.2.get i) = m • z + y' := by
    rw [hz, hy', Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, ← add_smul, Nat.div_add_mod]
  rw [split] at he
  have pt : ∀ i, m * x i + r i = vd d a.1 i + (m * z i + y' i) := fun i => congrFun he i
  have le : ∀ i, z i ≤ x i := by
    intro i
    by_contra h
    have h1 : m * (x i + 1) ≤ m * z i := Nat.mul_le_mul_left m (by omega)
    have := pt i
    have := hr i
    rw [mul_add] at h1
    omega
  have eqc : ∀ i, m * (x i - z i) + r i = vd d a.1 i + y' i := by
    intro i
    have := pt i
    have h2 : m * z i ≤ m * x i := Nat.mul_le_mul_left m (le i)
    rw [Nat.mul_sub]
    omega
  refine ⟨fun i => x i - z i, ?_, ⟨y', (Sp_iff _ _ _).mpr ⟨_, rfl⟩, funext eqc⟩,
    z, (Sp_iff _ _ _).mpr ⟨_, rfl⟩, ?_⟩
  · intro i
    have b1 : y' i ≤ m * (a.2.map List.sum).sum := by
      rw [hy', Finset.sum_apply]
      refine le_trans ?_ (Nat.mul_le_mul_left m (sum_get_le d i a.2))
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => Nat.mul_le_mul_right _ (Nat.mod_lt _ hm).le
    have b2 : vd d a.1 i ≤ a.1.sum := getD_le_sum _ _
    have b3 : a.1.sum ≤ m * a.1.sum := Nat.le_mul_of_pos_left _ hm
    have := eqc i
    have h4 : m * (x i - z i) ≤ m * (a.1.sum + (a.2.map List.sum).sum) := by
      rw [mul_add]; omega
    have := Nat.le_of_mul_le_mul_left h4 hm
    simp only [beta]; omega
  · funext i
    have := le i
    simp only [Pi.add_apply]; omega

def TL (d : ℕ) (L : List LA) : Set (Fin d → ℕ) :=
  {x | ∃ a ∈ L, ∃ y ∈ Sp d a.2, x = vd d a.1 + y}

lemma sect {d m : ℕ} (hm : 0 < m) (L : List LA) (r x : Fin d → ℕ) (hr : ∀ i, r i < m) :
    m • x + r ∈ TL d L ↔ ∃ a ∈ L, ∃ c ∈ box d (beta a),
      (∃ y ∈ Sp d a.2, m • vd d c + r = vd d a.1 + y) ∧ ∃ y ∈ Sp d a.2, x = vd d c + y := by
  constructor
  · rintro ⟨a, ha, y, hy, he⟩
    obtain ⟨c, h1, h2, h3⟩ := reduce hm a x r y hr hy he
    refine ⟨a, ha, List.ofFn c, ofFn_box c h1, ?_⟩
    rw [vd_ofFn]
    exact ⟨h2, h3⟩
  · rintro ⟨a, ha, c, -, ⟨y, hy, he⟩, z, hz, rfl⟩
    refine ⟨a, ha, y + m • z, add_mem hy (nsmul_mem hz _), ?_⟩
    rw [← add_assoc, ← he, smul_add]; abel

lemma ok1_iff (d m : ℕ) (r : List ℕ) (a : LA) (c : List ℕ) :
    ok1 d m r a c = true ↔ ∃ y ∈ Sp d a.2, m • vd d c + vd d r = vd d a.1 + y := by
  rw [ok1, feas_iff]; simp [vd_nil, vd_lin]
lemma ok2_iff (d M : ℕ) (v : List ℕ) (a : LA) (c : List ℕ) :
    ok2 d M v a c = true ↔ M • vd d c + vd d v ∈ Sp d a.2 := by
  rw [ok2, feas_iff]; simp [vd_nil, vd_lin]
lemma ok3_iff (d m : ℕ) (r : List ℕ) (M : ℕ) (v : List ℕ) (a : LA) (c : List ℕ) :
    ok3 d m r M v a c = true ↔ ∃ j : ℕ, ∃ y ∈ Sp d a.2,
      (m • vd d c + vd d r) + j • (M • vd d c + vd d v) = vd d a.1 + y := by
  rw [ok3, feas_iff]; simp only [vd_lin]

lemma sec_iff (d m : ℕ) (r : List ℕ) (L : List LA) (x : Fin d → ℕ) :
    x ∈ TL d (sec d m r L) ↔ ∃ a ∈ L, ∃ c ∈ box d (beta a),
      (∃ y ∈ Sp d a.2, m • vd d c + vd d r = vd d a.1 + y) ∧ ∃ y ∈ Sp d a.2, x = vd d c + y := by
  constructor
  · rintro ⟨a', ha', y, hy, he⟩
    obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp ha'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hc
    exact ⟨a, ha, c, h1, (ok1_iff _ _ _ _ _).mp h2, y, hy, he⟩
  · rintro ⟨a, ha, c, hc, h, y, hy, he⟩
    exact ⟨(c, a.2), List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨c, List.mem_filter.mpr
      ⟨hc, (ok1_iff _ _ _ _ _).mpr h⟩, rfl⟩⟩, y, hy, he⟩

lemma chkE_iff (d m : ℕ) (L : List LA) (e : EN) : chkE d m L e = true ↔
    e.1 ∈ box d m ∧ e.2.1 ≠ 0 ∧ e.2.1 ∣ m ∧ e.2.2 ∈ box d (e.2.1 + 1) ∧
    ∀ a ∈ L, ∀ c ∈ box d (beta a), (ok1 d m e.1 a c = true ∧ ok2 d e.2.1 e.2.2 a c = true) ∨
      ¬ ok3 d m e.1 e.2.1 e.2.2 a c = true := by
  simp [chkE, Nat.dvd_iff_mod_eq_zero]
lemma chk_iff (q : ℕ × List LA) (o : ℕ × List EN) : chk q o = true ↔
    o.1 ≠ 0 ∧ (∀ r ∈ box q.1 o.1, ∃ e ∈ o.2, e.1 = r) ∧ ∀ e ∈ o.2, chkE q.1 o.1 q.2 e = true := by
  simp only [chk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', beq_eq_false_iff_ne]

lemma sound (q : ℕ × List LA) (o : ℕ × List EN) (h : chk q o = true) :
    (∃ m : ℕ, 0 < m ∧ ∀ r : Fin q.1 → ℕ, (∀ j, r j < m) →
      ∃ R ∈ out q o, {x : Fin q.1 → ℕ | m • x + r ∈ TL q.1 q.2} = TL q.1 R.2.2) ∧
    (∀ R ∈ out q o, 0 < R.1 ∧ (∀ j, vd q.1 R.2.1 j ≤ R.1) ∧
      ∃ w z : Fin q.1 → ℕ, ∀ D : ℕ, 0 < D → ∃ n : ℕ, 0 < n ∧ D ∣ n ∧
        ∀ x : Fin q.1 → ℕ, x ∈ TL q.1 R.2.2 ↔
          ∃ y ∈ TL q.1 q.2, n • (R.1 • x + vd q.1 R.2.1) + w = y + z) := by
  obtain ⟨d, L⟩ := q
  obtain ⟨m, E⟩ := o
  obtain ⟨hm, h1, h2⟩ := (chk_iff _ _).mp h
  simp only at hm h1 h2 ⊢
  have hm0 : 0 < m := Nat.pos_of_ne_zero hm
  constructor
  · refine ⟨m, hm0, fun r hr => ?_⟩
    obtain ⟨e, he, e1⟩ := h1 _ (ofFn_box r hr)
    refine ⟨_, List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
    ext x
    rw [sec_iff, e1, vd_ofFn]
    exact sect hm0 L r x hr
  · intro R hR
    obtain ⟨⟨r, M, v⟩, he, rfl⟩ := List.mem_map.mp hR
    obtain ⟨hr, hM, ⟨k, hk⟩, hv, hc⟩ := (chkE_iff _ _ _ _).mp (h2 _ he)
    simp only at hr hM hk hv hc ⊢
    have hv' : ∀ j, vd d v j ≤ M := fun j => Nat.lt_succ_iff.mp (box_lt hv j)
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · simp at hk; exact absurd hk hm
      · exact h
    refine ⟨Nat.pos_of_ne_zero hM, hv', vd d r, k • vd d v, fun D hD =>
      ⟨D * k, Nat.mul_pos hD hk0, dvd_mul_right _ _, fun x => ?_⟩⟩
    obtain ⟨j, hj⟩ : ∃ j, D * k = j + k :=
      ⟨D * k - k, (Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hD)).symm⟩
    rw [hj]
    have e1 : (j + k) • (M • x + vd d v) + vd d r =
        ((m + j * M) • x + (vd d r + j • vd d v)) + k • vd d v := by
      rw [hk]; funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have e2 : (∃ y ∈ TL d L, (j + k) • (M • x + vd d v) + vd d r = y + k • vd d v) ↔
        (m + j * M) • x + (vd d r + j • vd d v) ∈ TL d L := by
      rw [e1]
      constructor
      · rintro ⟨y, hy, h⟩; rw [add_right_cancel h]; exact hy
      · exact fun h => ⟨_, h, rfl⟩
    rw [e2, sect (by omega) L _ x ?_]
    · change x ∈ TL d (sec d m r L) ↔ _
      rw [sec_iff]
      have key : ∀ a ∈ L, ∀ c ∈ box d (beta a),
          ((∃ y ∈ Sp d a.2, m • vd d c + vd d r = vd d a.1 + y) ↔
          ∃ y ∈ Sp d a.2, (m + j * M) • vd d c + (vd d r + j • vd d v) = vd d a.1 + y) := by
        intro a ha c hcb
        have e3 : (m + j * M) • vd d c + (vd d r + j • vd d v) =
            (m • vd d c + vd d r) + j • (M • vd d c + vd d v) := by
          funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [e3]
        rcases hc a ha c hcb with ⟨g1, g2⟩ | g3
        · obtain ⟨y, hy, g1⟩ := (ok1_iff _ _ _ _ _).mp g1
          have g2 := (ok2_iff _ _ _ _ _).mp g2
          exact ⟨fun _ => ⟨y + j • (M • vd d c + vd d v), add_mem hy (nsmul_mem g2 _), by
            rw [g1, add_assoc]⟩, fun _ => ⟨y, hy, g1⟩⟩
        · rw [ok3_iff] at g3
          constructor
          · rintro ⟨y, hy, g⟩; exact absurd ⟨0, y, hy, by simpa using g⟩ g3
          · rintro ⟨y, hy, g⟩; exact absurd ⟨j, y, hy, g⟩ g3
      constructor
      · rintro ⟨a, ha, c, hcb, g, g'⟩; exact ⟨a, ha, c, hcb, (key a ha c hcb).mp g, g'⟩
      · rintro ⟨a, ha, c, hcb, g, g'⟩; exact ⟨a, ha, c, hcb, (key a ha c hcb).mpr g, g'⟩
    · intro i
      have a1 := box_lt hr i
      have a2 := Nat.mul_le_mul_left j (hv' i)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; omega

lemma common {ι : Type*} {s : Set ι} (hs : s.Finite) (φ : ι → ℕ → Prop)
    (mul : ∀ i n k, 0 < k → φ i n → φ i (k * n)) (h : ∀ i ∈ s, ∃ n, 0 < n ∧ φ i n) :
    ∃ n, 0 < n ∧ ∀ i ∈ s, φ i n := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert _ _ ih =>
    obtain ⟨n, hn, h1⟩ := ih fun i hi => h i (Set.mem_insert_of_mem _ hi)
    obtain ⟨k, hk, h2⟩ := h _ (Set.mem_insert _ _)
    refine ⟨n * k, Nat.mul_pos hn hk, ?_⟩
    intro i hi
    rcases Set.mem_insert_iff.mp hi with rfl | hi
    · exact mul _ _ _ hn h2
    · rw [mul_comm]; exact mul _ _ _ hk (h1 i hi)

lemma dickson {d : ℕ} (P : List (List ℕ)) (b y0 Y : Fin d → ℕ)
    (h : ∀ j : ℕ, ∃ y ∈ Sp d P, y0 + j • Y = b + y) : ∃ N, 0 < N ∧ N • Y ∈ Sp d P := by
  have : ∀ j : ℕ, ∃ u : Fin P.length → ℕ, y0 + j • Y = b + ∑ i, u i • vd d (P.get i) := by
    intro j
    obtain ⟨y, hy, he⟩ := h j
    obtain ⟨u, rfl⟩ := (Sp_iff _ _ _).mp hy
    exact ⟨u, he⟩
  choose u hu using this
  obtain ⟨j, k, hjk, hle⟩ := wellQuasiOrdered_le u
  refine ⟨k - j, Nat.sub_pos_of_lt hjk, (Sp_iff _ _ _).mpr ⟨fun i => u k i - u j i, ?_⟩⟩
  have e1 := hu j
  have e2 := hu k
  have e3 : ∑ i, u k i • vd d (P.get i) =
      ∑ i, u j i • vd d (P.get i) + ∑ i, (u k i - u j i) • vd d (P.get i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_smul, Nat.add_sub_cancel' (hle i)]
  have e4 : k • Y = j • Y + (k - j) • Y := by rw [← add_smul, Nat.add_sub_cancel' hjk.le]
  rw [e3, e4, ← add_assoc, ← add_assoc, e1] at e2
  exact add_left_cancel e2

open Pointwise in
lemma splitting {M : Type*} [AddCancelCommMonoid M] [AddMonoid.FG M] (I : List (Set M))
    (hI : ∀ Q ∈ I, IsSemilinearSet Q) : ∀ A : Set M, IsSemilinearSet A →
    ∃ F : Set (Set M), F.Finite ∧ (∀ U ∈ F, IsLinearSet U ∧ U ⊆ A ∧
      ∀ Q ∈ I, U ⊆ Q ∨ ∀ x ∈ U, x ∉ Q) ∧ ∀ x ∈ A, ∃ U ∈ F, x ∈ U := by
  induction I with
  | nil =>
    intro A hA
    obtain ⟨S, hS, h1, rfl⟩ := hA
    exact ⟨S, hS, fun U hU => ⟨h1 U hU, Set.subset_sUnion_of_mem hU, by simp⟩,
      fun x hx => Set.mem_sUnion.mp hx⟩
  | cons Q I ih =>
    intro A hA
    have hQ := hI Q (by simp)
    have ih := ih fun Q hQ => hI Q (by simp [hQ])
    obtain ⟨F, f1, f2, f3⟩ := ih _ (hA.inter hQ)
    obtain ⟨G, g1, g2, g3⟩ := ih _ (hA.inter hQ.compl)
    refine ⟨F ∪ G, f1.union g1, ?_, ?_⟩
    · rintro U (hU | hU)
      · obtain ⟨a, b, c⟩ := f2 U hU
        refine ⟨a, fun x hx => (b hx).1, fun R hR => ?_⟩
        rcases List.mem_cons.mp hR with rfl | hR
        · exact Or.inl fun x hx => (b hx).2
        · exact c R hR
      · obtain ⟨a, b, c⟩ := g2 U hU
        refine ⟨a, fun x hx => (b hx).1, fun R hR => ?_⟩
        rcases List.mem_cons.mp hR with rfl | hR
        · exact Or.inr fun x hx => (b hx).2
        · exact c R hR
    · intro x hx
      by_cases h : x ∈ Q
      · obtain ⟨U, hU, h⟩ := f3 x ⟨hx, h⟩; exact ⟨U, Or.inl hU, h⟩
      · obtain ⟨U, hU, h⟩ := g3 x ⟨hx, h⟩; exact ⟨U, Or.inr hU, h⟩

def ph {d : ℕ} (c : Fin d → ℕ) : (ℕ × (Fin d → ℕ)) →+ (Fin d → ℕ) where
  toFun p := p.1 • c + p.2
  map_zero' := by simp
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
def Qs (d : ℕ) (a : LA) (c : List ℕ) : Set (ℕ × (Fin d → ℕ)) :=
  {p | ∃ y ∈ Sp d a.2, p.1 • vd d c + p.2 = vd d a.1 + y}
def Dom (d : ℕ) : Set (ℕ × (Fin d → ℕ)) := {p | ∀ j, p.2 j < p.1}

lemma Qs_semi (d : ℕ) (a : LA) (c : List ℕ) : IsSemilinearSet (Qs d a c) := by
  have h : IsSemilinearSet {x : Fin d → ℕ | ∃ y ∈ Sp d a.2, x = vd d a.1 + y} := by
    have h1 : IsSemilinearSet ((Sp d a.2 : AddSubmonoid (Fin d → ℕ)) : Set (Fin d → ℕ)) :=
      IsSemilinearSet.closure_of_finite ((List.finite_toSet a.2).image _)
    convert h1.vadd (vd d a.1) using 1
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_vadd_set, SetLike.mem_coe, vadd_eq_add]
    exact exists_congr fun y => and_congr_right fun _ => eq_comm
  exact h.preimage (ph (vd d c))

lemma lt_semi : IsSemilinearSet {p : ℕ × ℕ | p.2 < p.1} := by
  have h1 : IsSemilinearSet ((AddSubmonoid.closure {((1:ℕ), (0:ℕ)), (1, 1)} : AddSubmonoid (ℕ × ℕ)) :
      Set (ℕ × ℕ)) := IsSemilinearSet.closure_of_finite (by simp)
  convert h1.vadd ((1 : ℕ), (0 : ℕ)) using 1
  ext ⟨m, r⟩
  simp only [Set.mem_ofPred_eq, Set.mem_vadd_set, SetLike.mem_coe, vadd_eq_add]
  constructor
  · intro h
    refine ⟨(m - r - 1) • (1, 0) + r • (1, 1), add_mem (nsmul_mem (AddSubmonoid.subset_closure
      (by simp)) _) (nsmul_mem (AddSubmonoid.subset_closure (by simp)) _), ?_⟩
    ext <;> simp; omega
  · rintro ⟨y, hy, he⟩
    have : y.2 ≤ y.1 := by
      clear he
      induction hy using AddSubmonoid.closure_induction with
      | mem x hx => rcases hx with rfl | rfl <;> simp
      | zero => simp
      | add x y _ _ hx hy => simp only [Prod.fst_add, Prod.snd_add]; omega
    have e1 := congrArg Prod.fst he
    have e2 := congrArg Prod.snd he
    simp at e1 e2
    omega

def pj {d : ℕ} (j : Fin d) : (ℕ × (Fin d → ℕ)) →+ (ℕ × ℕ) where
  toFun p := (p.1, p.2 j)
  map_zero' := by simp
  map_add' x y := by simp
lemma Dom_semi (d : ℕ) : IsSemilinearSet (Dom d) := by
  have : Dom d = ⋂ j : Fin d, (pj j) ⁻¹' {p : ℕ × ℕ | p.2 < p.1} := by
    ext p; simp [Dom, pj]
  rw [this]
  exact IsSemilinearSet.iInter fun j => lt_semi.preimage (pj j)

def Psi (d : ℕ) (L : List LA) (U : Set (ℕ × (Fin d → ℕ))) (m : ℕ) : Prop :=
  ∀ r, (m, r) ∈ U → ∃ (M : ℕ) (v : Fin d → ℕ), 0 < M ∧ M ∣ m ∧
    (∀ j : ℕ, (m + j * M, r + j • v) ∈ U) ∧
    ∀ a ∈ L, ∀ c ∈ box d (beta a), U ⊆ Qs d a c → M • vd d c + v ∈ Sp d a.2

open Pointwise in
lemma exPsi (d : ℕ) (L : List LA) (U : Set (ℕ × (Fin d → ℕ))) (hU : IsLinearSet U) :
    ∃ n, 0 < n ∧ ∀ k, 0 < k → Psi d L U (k * n) := by
  obtain ⟨β, t, ht, rfl⟩ := hU
  set U : Set (ℕ × (Fin d → ℕ)) := β +ᵥ (AddSubmonoid.closure t : Set (ℕ × (Fin d → ℕ))) with hU
  have memU : ∀ x ∈ AddSubmonoid.closure t, β + x ∈ U := fun x hx =>
    Set.mem_vadd_set.mpr ⟨x, hx, rfl⟩
  obtain ⟨N, hN, h1⟩ := common ht
    (fun p N => ∀ a ∈ L, ∀ c ∈ box d (beta a), U ⊆ Qs d a c →
      N • (p.1 • vd d c + p.2) ∈ Sp d a.2)
    (fun p n k _ h a ha c hc hs => by rw [mul_smul]; exact nsmul_mem (h a ha c hc hs) _) (by
      intro p hp
      obtain ⟨N, hN, h⟩ := common (List.finite_toSet L)
        (fun a N => ∀ c ∈ box d (beta a), U ⊆ Qs d a c →
          N • (p.1 • vd d c + p.2) ∈ Sp d a.2)
        (fun a n k _ h c hc hs => by rw [mul_smul]; exact nsmul_mem (h c hc hs) _) (by
          intro a _
          obtain ⟨N, hN, h⟩ := common (List.finite_toSet (box d (beta a)))
            (fun c N => U ⊆ Qs d a c → N • (p.1 • vd d c + p.2) ∈ Sp d a.2)
            (fun c n k _ h hs => by rw [mul_smul]; exact nsmul_mem (h hs) _) (by
              intro c _
              by_cases hs : U ⊆ Qs d a c
              · obtain ⟨N, hN, h⟩ := dickson a.2 (vd d a.1) (β.1 • vd d c + β.2)
                  (p.1 • vd d c + p.2) (by
                    intro j
                    obtain ⟨y, hy, he⟩ := hs (memU _ (nsmul_mem (AddSubmonoid.subset_closure hp) j))
                    refine ⟨y, hy, ?_⟩
                    rw [← he]
                    exact ((ph (vd d c)).map_add β (j • p) |>.trans
                      (by rw [map_nsmul]; rfl)).symm)
                exact ⟨N, hN, fun _ => h⟩
              · exact ⟨1, one_pos, fun h => absurd h hs⟩)
          exact ⟨N, hN, h⟩)
      exact ⟨N, hN, h⟩)
  obtain ⟨n, hn, h2⟩ := common ht (fun p n => 0 < p.1 → N * p.1 ∣ n)
    (fun p n k _ h hp => Dvd.dvd.mul_left (h hp) k) (fun p _ => by
      by_cases h : 0 < p.1
      · exact ⟨N * p.1, Nat.mul_pos hN h, fun _ => dvd_rfl⟩
      · exact ⟨1, one_pos, fun h' => absurd h' h⟩)
  refine ⟨(β.1 + 1) * n, Nat.mul_pos (by omega) hn, fun k hk r hr => ?_⟩
  obtain ⟨y, hy, he⟩ := Set.mem_vadd_set.mp hr
  have ex : ∃ p ∈ t, 0 < p.1 := by
    by_contra hno
    push Not at hno
    have : y.1 = 0 := by
      have h0 : AddSubmonoid.closure t ≤ AddMonoidHom.mker (AddMonoidHom.fst ℕ (Fin d → ℕ)) := by
        rw [AddSubmonoid.closure_le]
        intro p hp
        have := hno p hp
        simp only [SetLike.mem_coe, AddMonoidHom.mem_mker, AddMonoidHom.coe_fst]; omega
      exact h0 hy
    have e1 := congrArg Prod.fst he
    simp only [vadd_eq_add, Prod.fst_add, this] at e1
    have g1 : β.1 + 1 ≤ (β.1 + 1) * n := Nat.le_mul_of_pos_right _ hn
    have g2 : (β.1 + 1) * n ≤ k * ((β.1 + 1) * n) := Nat.le_mul_of_pos_left _ hk
    omega
  obtain ⟨p, hp, hp0⟩ := ex
  refine ⟨N * p.1, N • p.2, Nat.mul_pos hN hp0,
    Dvd.dvd.mul_left (Dvd.dvd.mul_left (h2 p hp hp0) _) _, ?_, ?_⟩
  · intro j
    have := memU _ (add_mem hy (nsmul_mem (AddSubmonoid.subset_closure hp) (j * N)))
    rw [← add_assoc] at this
    rw [vadd_eq_add] at he
    rw [he] at this
    convert this using 1
    ext
    · simp [mul_assoc]
    · simp [mul_assoc]
  · intro a ha c hc hs
    have := h1 p hp a ha c hc hs
    rwa [smul_add, smul_smul] at this

lemma complete (q : ℕ × List LA) : ∃ o : ℕ × List EN, chk q o = true := by
  obtain ⟨d, L⟩ := q
  obtain ⟨F, f1, f2, f3⟩ := splitting
    (L.flatMap fun a => (box d (beta a)).map fun c => Qs d a c) (by
      intro Q hQ
      obtain ⟨a, _, h⟩ := List.mem_flatMap.mp hQ
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp h
      exact Qs_semi d a c) (Dom d) (Dom_semi d)
  obtain ⟨m, hm, h1⟩ := common f1 (fun U n => ∀ k, 0 < k → Psi d L U (k * n))
    (fun U n k hk h k' hk' => by rw [← mul_assoc]; exact h _ (Nat.mul_pos hk' hk))
    (fun U hU => exPsi d L U (f2 U hU).1)
  have : ∀ r : List ℕ, ∃ g : ℕ × List ℕ, r ∈ box d m → chkE d m L (r, g) = true := by
    intro r
    by_cases hr : r ∈ box d m
    · obtain ⟨U, hU, hrU⟩ := f3 (m, vd d r) (fun j => box_lt hr j)
      obtain ⟨_, hD, hQ⟩ := f2 U hU
      have hP := h1 U hU 1 one_pos
      rw [one_mul] at hP
      obtain ⟨M, v, hM, hd, hj, hc⟩ := hP _ hrU
      refine ⟨(M, List.ofFn v), fun _ => (chkE_iff _ _ _ _).mpr
        ⟨hr, hM.ne', hd, ofFn_box v ?_, ?_⟩⟩
      · intro i
        by_contra hlt
        have := hD (hj m) i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this hlt
        have g := Nat.mul_le_mul_left m (not_lt.mp hlt)
        rw [mul_add] at g
        omega
      · intro a ha c hcb
        simp only [ok1_iff, ok2_iff, ok3_iff, vd_ofFn]
        rcases hQ (Qs d a c) (List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨c, hcb, rfl⟩⟩) with h | h
        · exact Or.inl ⟨h hrU, hc a ha c hcb h⟩
        · refine Or.inr ?_
          rintro ⟨j, y, hy, he⟩
          refine h _ (hj j) ⟨y, hy, ?_⟩
          rw [← he]
          funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · exact ⟨(0, []), fun h => absurd h hr⟩
  choose g hg using this
  refine ⟨(m, (box d m).map fun r => (r, g r)), (chk_iff _ _).mpr ⟨hm.ne', ?_, ?_⟩⟩
  · intro r hr
    exact ⟨_, List.mem_map.mpr ⟨r, hr, rfl⟩, rfl⟩
  · intro e he
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
    exact hg r hr

lemma TL_eq (d : ℕ) (L : List LA) : {x : Fin d → ℕ | ∃ a ∈ L, ∃ u : Fin a.2.length → ℕ,
    x = (fun i : Fin d => a.1.getD i.val 0) +
      ∑ i, u i • (fun k : Fin d => (a.2.get i).getD k.val 0)} = TL d L := by
  ext x
  constructor
  · rintro ⟨a, ha, u, rfl⟩
    exact ⟨a, ha, _, (Sp_iff _ _ _).mpr ⟨u, rfl⟩, rfl⟩
  · rintro ⟨a, ha, y, hy, rfl⟩
    obtain ⟨u, rfl⟩ := (Sp_iff _ _ _).mp hy
    exact ⟨a, ha, u, rfl⟩
end Sem

section Flow
lemma rtg_mono {α : Type} {R S : α → α → Prop} (h : ∀ a b, R a b → S a b) {a b : α}
    (x : Relation.ReflTransGen R a b) : Relation.ReflTransGen S a b := by
  induction x with
  | refl => exact .refl
  | tail _ h1 ih => exact ih.tail (h _ _ h1)
open Multiset
variable {ν : Type} [DecidableEq ν]
abbrev Ru (ν : Type) := ν × List ν × List ℕ

inductive De (RI : List (Ru ν)) : Multiset ν → Multiset (Ru ν) → Prop
  | nil : De RI 0 0
  | step (r : Ru ν) (M : Multiset ν) (m : Multiset (Ru ν)) (hr : r ∈ RI)
      (h : De RI ((r.2.1 : Multiset ν) + M) m) : De RI (r.1 ::ₘ M) (r ::ₘ m)

def rh (m : Multiset (Ru ν)) : Multiset ν := (m.map fun r => (r.2.1 : Multiset ν)).sum
def lh (m : Multiset (Ru ν)) : Multiset ν := m.map fun r => r.1
omit [DecidableEq ν] in
lemma rh_cons (r : Ru ν) (m) : rh (r ::ₘ m) = (r.2.1 : Multiset ν) + rh m := by simp [rh]
omit [DecidableEq ν] in
lemma lh_cons (r : Ru ν) (m) : lh (r ::ₘ m) = r.1 ::ₘ lh m := by simp [lh]

omit [DecidableEq ν] in
lemma mem_rh (a : ν) (m : Multiset (Ru ν)) : a ∈ rh m → ∃ r ∈ m, a ∈ r.2.1 := by
  induction m using Multiset.induction_on with
  | empty => simp [rh]
  | cons r m ih =>
    intro h
    rw [rh_cons] at h
    rcases Multiset.mem_add.mp h with h | h
    · exact ⟨r, by simp, by simpa using h⟩
    · obtain ⟨s, hs, h⟩ := ih h
      exact ⟨s, by simp [hs], h⟩

omit [DecidableEq ν] in
lemma De_add {RI : List (Ru ν)} {M M' : Multiset ν} {m m'} (h : De RI M m) (h' : De RI M' m') :
    De RI (M + M') (m + m') := by
  induction h with
  | nil => simpa using h'
  | step r M m hr _ ih =>
    rw [cons_add, cons_add]
    exact De.step r _ _ hr (by rw [← add_assoc]; exact ih)

lemma De_split {RI : List (Ru ν)} {N : Multiset ν} {m} (h : De RI N m) :
    ∀ M M', N = M + M' → ∃ m1 m2, m = m1 + m2 ∧ De RI M m1 ∧ De RI M' m2 := by
  induction h with
  | nil =>
    intro M M' h
    have h := (add_eq_zero.mp h.symm)
    rw [h.1, h.2]
    exact ⟨0, 0, by simp, De.nil, De.nil⟩
  | step r K m hr _ ih =>
    intro M M' h
    have : r.1 ∈ M + M' := h ▸ mem_cons_self _ _
    rcases Multiset.mem_add.mp this with h1 | h1
    · obtain ⟨M1, rfl⟩ := exists_cons_of_mem h1
      rw [cons_add, cons_inj_right] at h
      obtain ⟨m1, m2, rfl, a, b⟩ := ih ((r.2.1 : Multiset ν) + M1) M' (by rw [h, add_assoc])
      exact ⟨r ::ₘ m1, m2, by rw [cons_add], De.step r _ _ hr a, b⟩
    · obtain ⟨M1, rfl⟩ := exists_cons_of_mem h1
      rw [add_cons, cons_inj_right] at h
      obtain ⟨m1, m2, rfl, a, b⟩ := ih M ((r.2.1 : Multiset ν) + M1) (by rw [h]; abel)
      exact ⟨m1, r ::ₘ m2, by rw [add_cons], a, De.step r _ _ hr b⟩

omit [DecidableEq ν] in
lemma De_bal {RI : List (Ru ν)} {N : Multiset ν} {m} (h : De RI N m) : N + rh m = lh m := by
  induction h with
  | nil => simp [rh, lh]
  | step r K m hr _ ih => rw [rh_cons, lh_cons, ← ih, cons_add]; congr 1; abel
omit [DecidableEq ν] in
lemma De_sub {RI : List (Ru ν)} {N : Multiset ν} {m} (h : De RI N m) : ∀ r ∈ m, r ∈ RI := by
  induction h with
  | nil => simp
  | step r K m hr _ ih =>
    intro x hx
    rcases mem_cons.mp hx with rfl | h
    · exact hr
    · exact ih x h

/-- greedy completion -/
lemma gre {RI : List (Ru ν)} (n : ℕ) : ∀ (M : Multiset ν) (m : Multiset (Ru ν)), card m = n →
    (∀ r ∈ m, r ∈ RI) → M + rh m = lh m →
    ∃ m1 m2, m = m1 + m2 ∧ rh m2 = lh m2 ∧ ∀ N k, De RI N k → De RI (M + N) (m1 + k) := by
  induction n with
  | zero =>
    intro M m h _ hb
    have : m = 0 := card_eq_zero.mp h
    subst this
    have : M = 0 := by simpa [rh, lh] using hb
    subst this
    exact ⟨0, 0, by simp, by simp [rh, lh], fun N k h => by simpa using h⟩
  | succ n ih =>
    intro M m h hs hb
    rcases M.empty_or_exists_mem with rfl | ⟨B, hB⟩
    · exact ⟨0, m, by simp, by simpa using hb, fun N k h => by simpa using h⟩
    · obtain ⟨M', rfl⟩ := exists_cons_of_mem hB
      have : B ∈ lh m := by rw [← hb]; simp
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp this
      obtain ⟨m', rfl⟩ := exists_cons_of_mem hr
      rw [rh_cons, lh_cons, cons_add, cons_inj_right] at hb
      obtain ⟨m1, m2, rfl, a, b⟩ := ih ((r.2.1 : Multiset ν) + M') m' (by simpa using h)
        (fun x hx => hs x (mem_cons_of_mem hx)) (by rw [← hb]; abel)
      refine ⟨r ::ₘ m1, m2, by rw [cons_add], a, fun N k hk => ?_⟩
      rw [cons_add, cons_add]
      exact De.step r _ _ (hs r (mem_cons_self _ _)) (by rw [← add_assoc]; exact b N k hk)

def Re (m : Multiset (Ru ν)) (x y : ν) : Prop := ∃ r ∈ m, r.1 = x ∧ y ∈ r.2.1

lemma lastVisit {R : ν → ν → Prop} (c B : ν) {x : ν} (h : Relation.ReflTransGen R x B) :
    Relation.ReflTransGen (fun a b => R a b ∧ a ≠ c) x B ∨
    ∃ y, R c y ∧ Relation.ReflTransGen (fun a b => R a b ∧ a ≠ c) y B := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl .refl
  | @head x y hxy _ ih =>
    rcases ih with ih | ih
    · by_cases hx : x = c
      · subst hx; exact Or.inr ⟨y, hxy, ih⟩
      · exact Or.inl (.head ⟨hxy, hx⟩ ih)
    · exact Or.inr ih

lemma cyc {RI : List (Ru ν)} (B : ν) (n : ℕ) : ∀ (M : Multiset ν) (m : Multiset (Ru ν)) (c : ν),
    card m = n → (∀ r ∈ m, r ∈ RI) → c ∈ M → Relation.ReflTransGen (Re m) c B →
    M + rh m = B ::ₘ lh m →
    ∃ m1 m2, m = m1 + m2 ∧ rh m2 = lh m2 ∧ ∀ N k, De RI (B ::ₘ N) k → De RI (M + N) (m1 + k) := by
  induction n with
  | zero =>
    intro M m c h _ _ _ hb
    have : m = 0 := card_eq_zero.mp h
    subst this
    have : M = {B} := by simpa [rh, lh] using hb
    subst this
    exact ⟨0, 0, by simp, by simp [rh, lh], fun N k h => by simpa using h⟩
  | succ n ih =>
    intro M m c h hs hc hR hb
    obtain ⟨M', rfl⟩ := exists_cons_of_mem hc
    by_cases hcB : c = B
    · subst hcB
      rw [cons_add, cons_inj_right] at hb
      obtain ⟨m1, m2, e, a, b⟩ := gre (RI := RI) _ M' m rfl hs hb
      refine ⟨m1, m2, e, a, fun N k hk => ?_⟩
      have := b _ _ hk
      rwa [add_cons, ← cons_add] at this
    · have : ∃ y, Re m c y ∧ Relation.ReflTransGen (fun a b => Re m a b ∧ a ≠ c) y B := by
        rcases lastVisit c B hR with h1 | h1
        · rcases Relation.ReflTransGen.cases_head h1 with h2 | ⟨y, h2, _⟩
          · exact absurd h2 hcB
          · exact absurd rfl h2.2
        · exact h1
      obtain ⟨y, ⟨r, hr, rfl, hy⟩, hR'⟩ := this
      obtain ⟨m', rfl⟩ := exists_cons_of_mem hr
      have hR'' : Relation.ReflTransGen (Re m') y B := by
        refine rtg_mono ?_ hR'
        rintro a b ⟨⟨s, hs, h1, h2⟩, hne⟩
        rcases mem_cons.mp hs with rfl | hs
        · exact absurd h1.symm hne
        · exact ⟨s, hs, h1, h2⟩
      rw [rh_cons, lh_cons, cons_add, cons_swap, cons_inj_right] at hb
      obtain ⟨m1, m2, rfl, a, b⟩ := ih ((r.2.1 : Multiset ν) + M') m' y (by simpa using h)
        (fun x hx => hs x (mem_cons_of_mem hx)) (Multiset.mem_add.mpr (Or.inl (by simpa using hy)))
        hR'' (by rw [← hb]; abel)
      refine ⟨r ::ₘ m1, m2, by rw [cons_add], a, fun N k hk => ?_⟩
      rw [cons_add, cons_add]
      exact De.step r _ _ (hs r (mem_cons_self _ _)) (by rw [← add_assoc]; exact b N k hk)

lemma ins {RI : List (Ru ν)} {N : Multiset ν} {m} (h : De RI N m) (B : ν) (hB : B ∈ lh m)
    (m3 : Multiset (Ru ν)) (h3 : ∀ N k, De RI (B ::ₘ N) k → De RI (B ::ₘ N) (m3 + k)) :
    De RI N (m3 + m) := by
  induction h with
  | nil => simp [lh] at hB
  | step r K m hr h ih =>
    by_cases hb : B = r.1
    · subst hb; exact h3 _ _ (De.step r K m hr h)
    · rw [lh_cons, mem_cons] at hB
      rw [add_cons]
      exact De.step r _ _ hr (ih (hB.resolve_left hb))

def conn : List ν → List (Ru ν) → Prop
  | _, [] => True
  | av, r :: l => r.1 ∈ av ∧ conn (r.2.1 ++ av) l

omit [DecidableEq ν] in
lemma conn_mono (l : List (Ru ν)) : ∀ av av' : List ν, av ⊆ av' → conn av l → conn av' l := by
  induction l with
  | nil => intros; trivial
  | cons r l ih =>
    intro av av' h hc
    refine ⟨h hc.1, ih _ _ ?_ hc.2⟩
    intro x hx
    rcases List.mem_append.mp hx with h1 | h1
    · exact List.mem_append_left _ h1
    · exact List.mem_append_right _ (h h1)

lemma conn_filter (r : Ru ν) (l : List (Ru ν)) : ∀ av : List ν, r.2.1 ⊆ av → conn av l →
    conn av (l.filter (· ≠ r)) := by
  induction l with
  | nil => intros; trivial
  | cons s l ih =>
    intro av h hc
    by_cases hs : s = r
    · subst hs
      rw [List.filter_cons_of_neg (by simp)]
      refine ih av h (conn_mono _ _ _ ?_ hc.2)
      intro x hx
      rcases List.mem_append.mp hx with h1 | h1
      · exact h h1
      · exact h1
    · rw [List.filter_cons_of_pos (by simpa using hs)]
      exact ⟨hc.1, ih _ (fun x hx => List.mem_append_right _ (h hx)) hc.2⟩

lemma De_conn {RI : List (Ru ν)} {N : Multiset ν} {m} (h : De RI N m) : ∀ av : List ν,
    (∀ x ∈ N, x ∈ av) → ∃ l : List (Ru ν), conn av l ∧ l.Nodup ∧ ∀ r, r ∈ l ↔ r ∈ m := by
  induction h with
  | nil => exact fun av _ => ⟨[], trivial, List.nodup_nil, by simp⟩
  | step r K m hr h ih =>
    intro av hav
    obtain ⟨l, h1, h2, h3⟩ := ih (r.2.1 ++ av) (by
      intro x hx
      rcases Multiset.mem_add.mp hx with h | h
      · exact List.mem_append_left _ (by simpa using h)
      · exact List.mem_append_right _ (hav x (mem_cons_of_mem h)))
    refine ⟨r :: l.filter (· ≠ r), ⟨hav _ (mem_cons_self _ _),
      conn_filter r l _ (fun x hx => List.mem_append_left _ hx) h1⟩, ?_, ?_⟩
    · rw [List.nodup_cons]
      exact ⟨by simp, h2.filter _⟩
    · intro s
      by_cases hs : s = r <;> simp [hs, h3]

/-- every used nonterminal is reachable from the root -/
lemma conn_reach (P : ν → Prop) (m : Multiset (Ru ν)) (hP : ∀ x y, P x → Re m x y → P y)
    (l : List (Ru ν)) : ∀ av : List ν, (∀ x ∈ av, P x) → (∀ r ∈ l, r ∈ m) → conn av l →
    ∀ r ∈ l, P r.1 := by
  induction l with
  | nil => intro _ _ _ _ r hr; simp at hr
  | cons s l ih =>
    intro av hav hl hc r hr
    have hs := hav _ hc.1
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hs
    · refine ih _ ?_ (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hc.2 r hr
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact hP _ _ hs ⟨s, hl s (by simp), rfl, h⟩
      · exact hav x h

lemma complete_aux {RI : List (Ru ν)} (X : ν) (l : List (Ru ν)) (hc : conn [X] l) (n : ℕ) :
    ∀ m1 m2 : Multiset (Ru ν), card m2 = n → (∀ r ∈ m1 + m2, r ∈ RI) → (∀ r ∈ l, r ∈ m1 + m2) →
    (∀ r ∈ m1 + m2, r ∈ l) → De RI {X} m1 → rh m2 = lh m2 → De RI {X} (m1 + m2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m1 m2 hn hs hl1 hl2 hD hb
    by_cases h0 : m2 = 0
    · subst h0; simpa using hD
    have hXW : X ∈ lh m1 := by rw [← De_bal hD]; simp
    -- everything in lh m1 is closed under m1
    have hcl : ∀ x y, x ∈ lh m1 → Re m1 x y → y ∈ lh m1 := by
      rintro x y _ ⟨r, hr, _, hy⟩
      rw [← De_bal hD]
      refine Multiset.mem_add.mpr (Or.inr ?_)
      obtain ⟨m', rfl⟩ := exists_cons_of_mem hr
      rw [rh_cons]
      exact Multiset.mem_add.mpr (Or.inl (by simpa using hy))
    -- reachability from the shared nonterminals
    let A : Set ν := {x | x ∈ lh m1 ∧ x ∈ lh m2}
    have reach : ∀ r ∈ l, r.1 ∈ lh m1 ∨ ∃ a ∈ A, Relation.ReflTransGen (Re m2) a r.1 := by
      refine conn_reach (fun x => x ∈ lh m1 ∨ ∃ a ∈ A, Relation.ReflTransGen (Re m2) a x) (m1 + m2) ?_
        l [X] (by simpa using Or.inl hXW) hl1 hc
      rintro x y hx ⟨r, hr, rfl, hy⟩
      rcases Multiset.mem_add.mp hr with hr | hr
      · exact Or.inl (hcl _ _ (mem_map_of_mem _ hr) ⟨r, hr, rfl, hy⟩)
      · rcases hx with hx | ⟨a, ha, hx⟩
        · exact Or.inr ⟨r.1, ⟨hx, mem_map_of_mem _ hr⟩, .single ⟨r, hr, rfl, hy⟩⟩
        · exact Or.inr ⟨a, ha, hx.tail ⟨r, hr, rfl, hy⟩⟩
    have reach2 : ∀ x ∈ lh m2, ∃ a ∈ A, Relation.ReflTransGen (Re m2) a x := by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
      rcases reach r (hl2 r (Multiset.mem_add.mpr (Or.inr hr))) with h | h
      · exact ⟨_, ⟨h, hx⟩, .refl⟩
      · exact h
    have pred : ∀ a ∈ A, ∃ b ∈ A, Relation.TransGen (Re m2) b a := by
      intro a ha
      have h1 : a ∈ rh m2 := hb ▸ ha.2
      have : ∃ r ∈ m2, a ∈ r.2.1 := by
        exact mem_rh _ _ h1
      obtain ⟨r, hr, har⟩ := this
      obtain ⟨b, hb, h⟩ := reach2 r.1 (mem_map_of_mem _ hr)
      exact ⟨b, hb, Relation.TransGen.tail' h ⟨r, hr, rfl, har⟩⟩
    have hAf : A.Finite := (Multiset.finite_toSet (lh m2)).subset fun x hx => hx.2
    have hAn : A.Nonempty := by
      obtain ⟨r, hr⟩ := exists_mem_of_ne_zero h0
      obtain ⟨a, ha, _⟩ := reach2 r.1 (mem_map_of_mem _ hr)
      exact ⟨a, ha⟩
    obtain ⟨B, hBA, hBB⟩ : ∃ B ∈ A, Relation.TransGen (Re m2) B B := by
      by_contra hno
      push Not at hno
      haveI : Finite A := hAf
      let R : A → A → Prop := fun a b => Relation.TransGen (Re m2) a.1 b.1
      haveI : IsTrans A R := ⟨fun a b c h h' => Relation.TransGen.trans h h'⟩
      haveI : Std.Irrefl R := ⟨fun a h => hno a.1 a.2 h⟩
      have wf : WellFounded R := Finite.wellFounded_of_trans_of_irrefl R
      obtain ⟨a, _, ha⟩ := wf.has_min Set.univ ⟨⟨_, hAn.choose_spec⟩, trivial⟩
      obtain ⟨b, hb, h⟩ := pred a.1 a.2
      exact ha ⟨b, hb⟩ trivial h
    obtain ⟨y, ⟨r, hr, rfl, hy⟩, hyB⟩ := Relation.TransGen.head'_iff.mp hBB
    have hsw := lastVisit r.1 r.1 hyB
    have : ∃ s ∈ m2, s.1 = r.1 ∧ ∃ z ∈ s.2.1,
        Relation.ReflTransGen (fun a b => Re m2 a b ∧ a ≠ r.1) z r.1 := by
      rcases hsw with h | ⟨z, ⟨s, hs, h1, h2⟩, h3⟩
      · exact ⟨r, hr, rfl, y, hy, h⟩
      · exact ⟨s, hs, h1, z, h2, h3⟩
    obtain ⟨s, hsm, hs1, z, hz, hzr⟩ := this
    rw [← hs1] at hzr hBA
    obtain ⟨m', rfl⟩ := exists_cons_of_mem hsm
    have hR'' : Relation.ReflTransGen (Re m') z s.1 := by
      refine rtg_mono ?_ hzr
      rintro a b ⟨⟨t, ht, h1, h2⟩, hne⟩
      rcases mem_cons.mp ht with rfl | ht
      · exact absurd h1.symm hne
      · exact ⟨t, ht, h1, h2⟩
    have hsR : s ∈ RI := hs s (by simp)
    obtain ⟨k1, k2, rfl, hb2, hk⟩ := cyc (RI := RI) s.1 _ (s.2.1 : Multiset ν) m' z rfl
      (fun x hx => hs x (by simp [hx])) (by simpa using hz) hR''
      (by rw [← rh_cons, ← lh_cons]; exact hb)
    have hD' : De RI {X} ((s ::ₘ k1) + m1) := by
      refine ins hD s.1 hBA.1 _ fun N k h => ?_
      rw [cons_add]
      exact De.step s _ _ hsR (hk N k h)
    have e : m1 + s ::ₘ (k1 + k2) = ((s ::ₘ k1) + m1) + k2 := by
      rw [add_cons, cons_add, cons_add]; congr 1; abel
    rw [e] at hs hl1 hl2 ⊢
    refine ih (card k2) ?_ _ _ rfl hs hl1 hl2 hD' hb2
    rw [← hn]; simp

lemma De_iff (RI : List (Ru ν)) (X : ν) (m : Multiset (Ru ν)) :
    De RI {X} m ↔ {X} + rh m = lh m ∧ ∃ l : List (Ru ν), l.Nodup ∧ (∀ r ∈ l, r ∈ RI) ∧
      conn [X] l ∧ ∀ r, r ∈ l ↔ r ∈ m := by
  constructor
  · intro h
    obtain ⟨l, h1, h2, h3⟩ := De_conn h [X] (by simp)
    exact ⟨De_bal h, l, h2, fun r hr => De_sub h r ((h3 r).mp hr), h1, h3⟩
  · rintro ⟨hb, l, _, h2, h3, h4⟩
    have hs : ∀ r ∈ m, r ∈ RI := fun r hr => h2 r ((h4 r).mpr hr)
    obtain ⟨m1, m2, rfl, a, b⟩ := gre (RI := RI) _ {X} m rfl hs hb
    have := b 0 0 De.nil
    simp only [add_zero] at this
    exact complete_aux X l h3 _ m1 m2 rfl hs (fun r hr => (h4 r).mp hr) (fun r hr => (h4 r).mpr hr)
      this a
end Flow
section Rep
variable {ν : Type} [DecidableEq ν]
def cnt (V l : List ν) : List ℕ := V.map fun x => l.count x
def col (V : List ν) (r : Ru ν) : C := (0, cnt V r.2.1 ++ r.2.2, cnt V [r.1])
def bcol (V : List ν) (X : ν) (l : List (Ru ν)) : C :=
  l.foldr (fun r a => addC (col V r) a) (1, cnt V [X], [])
def VV (X : ν) (l : List (Ru ν)) : List ν := X :: l.flatMap fun r => r.1 :: r.2.1
def gens (X : ν) (l : List (Ru ν)) : List C :=
  solve (VV X l).length (bcol (VV X l) X l :: l.map (col (VV X l)))
def repl (X : ν) (l : List (Ru ν)) : List LA :=
  ((gens X l).filter fun g => decide (g.1 = 1)).map fun g => (g.2.1.drop (VV X l).length,
    ((gens X l).filter fun h => decide (h.1 = 0)).map fun h => h.2.1.drop (VV X l).length)
def lists (RI : List (Ru ν)) (n : ℕ) : List (List (Ru ν)) :=
  Nat.rec [[]] (fun _ S => [] :: S.flatMap fun l => RI.map fun r => r :: l) n
def connB (av : List ν) (l : List (Ru ν)) : Bool :=
  (l.foldl (fun (s : List ν × Bool) r => (r.2.1 ++ s.1, s.2 && s.1.any fun y => decide (y = r.1)))
    (av, true)).2
def rep (RI : List (Ru ν)) (X : ν) : List LA :=
  ((lists RI RI.length).filter fun l => connB [X] l).flatMap fun l => repl X l
def cost (d : ℕ) (m : Multiset (Ru ν)) : Fin d → ℕ := (m.map fun r => vd d r.2.2).sum

omit [DecidableEq ν] in
lemma lists_iff (RI : List (Ru ν)) (n : ℕ) : ∀ l, l ∈ lists RI n ↔ (∀ r ∈ l, r ∈ RI) ∧ l.length ≤ n := by
  induction n with
  | zero =>
    intro l
    change l ∈ [[]] ↔ _
    simp only [List.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
    constructor
    · rintro rfl; simp
    · exact fun h => h.2
  | succ n ih =>
    intro l
    change l ∈ [] :: (lists RI n).flatMap _ ↔ _
    simp only [List.mem_cons, List.mem_flatMap, List.mem_map, ih]
    constructor
    · rintro (rfl | ⟨k, ⟨h1, h2⟩, r, hr, rfl⟩)
      · simp
      · exact ⟨fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hr) (h1 x), by simpa using h2⟩
    · rintro ⟨h1, h2⟩
      cases l with
      | nil => exact Or.inl rfl
      | cons r l =>
        exact Or.inr ⟨l, ⟨fun x hx => h1 x (by simp [hx]), by simpa using h2⟩, r, h1 r (by simp), rfl⟩

lemma connB_aux (l : List (Ru ν)) : ∀ (av : List ν) (b : Bool),
    (l.foldl (fun (s : List ν × Bool) r => (r.2.1 ++ s.1, s.2 && s.1.any fun y => decide (y = r.1)))
    (av, b)).2 = true ↔ b = true ∧ conn av l := by
  induction l with
  | nil => intro av b; simp [conn]
  | cons r l ih =>
    intro av b
    rw [List.foldl_cons, ih]
    simp only [conn, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, exists_eq_right, and_assoc]
lemma connB_iff (av : List ν) (l : List (Ru ν)) : connB av l = true ↔ conn av l := by
  rw [connB, connB_aux]; simp

def sE (V : List ν) (m : Multiset (Ru ν)) : ℕ × (ℕ → ℕ) × (ℕ → ℕ) := (m.map fun r => ev (col V r)).sum
lemma sE_cons (V : List ν) (r m) : sE V (r ::ₘ m) = ev (col V r) + sE V m := by simp [sE]
lemma sE_add (V : List ν) (m m') : sE V (m + m') = sE V m + sE V m' := by simp [sE]

lemma cnt_get (V l : List ν) (c : List ℕ) (i : ℕ) (hi : i < V.length) :
    (cnt V l ++ c).getD i 0 = l.count V[i] := by
  have : i < (cnt V l).length := by simpa [cnt] using hi
  rw [List.getD_append _ _ _ _ this, List.getD_eq_getElem _ _ this]
  simp [cnt]
lemma cnt_get' (V l : List ν) (i : ℕ) (hi : i < V.length) :
    (cnt V l).getD i 0 = l.count V[i] := by
  have := cnt_get V l [] i hi
  rwa [List.append_nil] at this

lemma sE_1 (V : List ν) (m) : (sE V m).1 = 0 := by
  induction m using Multiset.induction_on with
  | empty => rfl
  | cons r m ih => rw [sE_cons, Prod.fst_add, ih]; rfl
lemma sE_2 (V : List ν) (m) (i : ℕ) (hi : i < V.length) : (sE V m).2.1 i = (rh m).count V[i] := by
  induction m using Multiset.induction_on with
  | empty => simp [sE, rh]
  | cons r m ih =>
    rw [sE_cons, Prod.snd_add, Prod.fst_add, Pi.add_apply, ih, rh_cons, Multiset.count_add]
    congr 1
    simp only [ev, col, gv]
    rw [cnt_get _ _ _ _ hi, Multiset.coe_count]
lemma sE_3 (V : List ν) (m) (i : ℕ) (hi : i < V.length) : (sE V m).2.2 i = (lh m).count V[i] := by
  induction m using Multiset.induction_on with
  | empty => simp [sE, lh]
  | cons r m ih =>
    rw [sE_cons, Prod.snd_add, Prod.snd_add, Pi.add_apply, ih, lh_cons,
      ← Multiset.singleton_add, Multiset.count_add]
    congr 1
    simp only [ev, col, gv]
    rw [cnt_get' _ _ _ hi, ← Multiset.coe_singleton, Multiset.coe_count]

def pc (d n : ℕ) : (ℕ × (ℕ → ℕ) × (ℕ → ℕ)) →+ (Fin d → ℕ) where
  toFun x := fun i => x.2.1 (n + i)
  map_zero' := by funext i; rfl
  map_add' x y := by funext i; rfl
lemma pc_ev (d n : ℕ) (g : C) : pc d n (ev g) = vd d (g.2.1.drop n) := by
  funext i
  simp [pc, ev, gv, vd, List.getD_eq_getElem?_getD]
lemma pc_sE (d : ℕ) (V : List ν) (m) : pc d V.length (sE V m) = cost d m := by
  induction m using Multiset.induction_on with
  | empty => simp [sE, cost]
  | cons r m ih =>
    rw [sE_cons, map_add, ih, pc_ev]
    simp only [cost, Multiset.map_cons, Multiset.sum_cons]
    congr 1
    have : (col V r).2.1.drop V.length = r.2.2 := by
      have : V.length = (cnt V r.2.1).length := by simp [cnt]
      simp only [col]; rw [this, List.drop_left]
    rw [this]

lemma ev_bcol (V : List ν) (X : ν) (l : List (Ru ν)) :
    ev (bcol V X l) = ev (1, cnt V [X], []) + sE V (l : Multiset (Ru ν)) := by
  induction l with
  | nil => simp [bcol, sE]
  | cons r l ih =>
    rw [← Multiset.cons_coe, sE_cons, bcol, List.foldr_cons, ev_add]
    change _ + ev (bcol V X l) = _
    rw [ih]; abel

lemma cl_W (V : List ν) (b : C) (l : List (Ru ν)) (x) : x ∈ cl (b :: l.map (col V)) ↔
    ∃ (k : ℕ) (m : Multiset (Ru ν)), (∀ r ∈ m, r ∈ l) ∧ x = k • ev b + sE V m := by
  constructor
  · intro h
    induction h using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨1, 0, by simp, by simp [sE]⟩
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
        exact ⟨0, {r}, by simpa using hr, by simp [sE]⟩
    | zero => exact ⟨0, 0, by simp, by simp [sE]⟩
    | add x y _ _ hx hy =>
      obtain ⟨k, m, h1, rfl⟩ := hx
      obtain ⟨k', m', h2, rfl⟩ := hy
      refine ⟨k + k', m + m', fun r hr => (Multiset.mem_add.mp hr).elim (h1 r) (h2 r), ?_⟩
      rw [sE_add, add_smul]; abel
  · rintro ⟨k, m, h, rfl⟩
    have hb : ev b ∈ cl (b :: l.map (col V)) := AddSubmonoid.subset_closure ⟨b, by simp, rfl⟩
    refine add_mem (nsmul_mem hb k) ?_
    refine AddSubmonoid.multiset_sum_mem _ _ ?_
    intro y hy
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
    exact AddSubmonoid.subset_closure ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, h r hr, rfl⟩), rfl⟩

lemma bal_iff (X : ν) (l : List (Ru ν)) (m : Multiset (Ru ν)) (hm : ∀ r ∈ m, r ∈ l) :
    (∀ e < (VV X l).length, (ev (1, cnt (VV X l) [X], []) + sE (VV X l) m).2.1 e =
      (ev (1, cnt (VV X l) [X], []) + sE (VV X l) m).2.2 e) ↔ {X} + rh m = lh m := by
  have key : ∀ e (he : e < (VV X l).length), ((ev (1, cnt (VV X l) [X], []) + sE (VV X l) m).2.1 e =
      (ev (1, cnt (VV X l) [X], []) + sE (VV X l) m).2.2 e ↔
      ({X} + rh m).count (VV X l)[e] = (lh m).count (VV X l)[e]) := by
    intro e he
    have g0 : gv [] = 0 := by funext i; simp [gv]
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply]
    rw [sE_2 _ _ _ he, sE_3 _ _ _ he, Multiset.count_add]
    simp only [ev, g0, Pi.zero_apply, zero_add]
    simp only [gv]
    rw [cnt_get' _ _ _ he, ← Multiset.coe_singleton, Multiset.coe_count]
  constructor
  · intro h
    ext a
    by_cases ha : a ∈ VV X l
    · obtain ⟨e, he, rfl⟩ := List.mem_iff_getElem.mp ha
      exact (key e he).mp (h e he)
    · have h1 : a ∉ {X} + rh m := by
        intro h
        rcases Multiset.mem_add.mp h with h | h
        · exact ha (by rw [Multiset.mem_singleton.mp h]; simp [VV])
        · obtain ⟨r, hr, h⟩ := mem_rh _ _ h
          exact ha (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r, hm r hr, by simp [h]⟩))
      have h2 : a ∉ lh m := by
        intro h
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp h
        exact ha (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r, hm r hr, by simp⟩))
      rw [Multiset.count_eq_zero_of_notMem h1, Multiset.count_eq_zero_of_notMem h2]
  · intro h e he
    rw [key e he, h]

lemma one_part (Z : List C) (x) (h : x ∈ cl Z) :
    (x.1 = 0 → x ∈ cl (Z.filter fun h => decide (h.1 = 0))) ∧
    (x.1 = 1 → ∃ g ∈ Z, g.1 = 1 ∧ ∃ y ∈ cl (Z.filter fun h => decide (h.1 = 0)), x = ev g + y) := by
  induction h using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨fun h => AddSubmonoid.subset_closure ⟨y, List.mem_filter.mpr ⟨hy, by
      change y.1 = 0 at h; simpa using h⟩, rfl⟩,
      fun h => ⟨y, hy, h, 0, zero_mem _, by simp⟩⟩
  | zero => exact ⟨fun _ => zero_mem _, fun h => by simp at h⟩
  | add x y _ _ hx hy =>
    constructor
    · intro h
      have h : x.1 + y.1 = 0 := h
      exact add_mem (hx.1 (by omega)) (hy.1 (by omega))
    · intro h
      have h : x.1 + y.1 = 1 := h
      by_cases h1 : x.1 = 1
      · obtain ⟨g, hg, h2, z, hz, rfl⟩ := hx.2 h1
        exact ⟨g, hg, h2, z + y, add_mem hz (hy.1 (by omega)), by rw [add_assoc]⟩
      · obtain ⟨g, hg, h2, z, hz, rfl⟩ := hy.2 (by omega)
        exact ⟨g, hg, h2, x + z, add_mem (hx.1 (by omega)) hz, by abel⟩

lemma pc_cl (d n : ℕ) (Z : List C) (y : Fin d → ℕ) :
    y ∈ Sp d (Z.map fun h => h.2.1.drop n) ↔ ∃ x ∈ cl Z, pc d n x = y := by
  constructor
  · intro h
    induction h using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨p, hp, rfl⟩ := hx
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hp
      exact ⟨ev g, AddSubmonoid.subset_closure ⟨g, hg, rfl⟩, pc_ev _ _ _⟩
    | zero => exact ⟨0, zero_mem _, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨w, hw, rfl⟩ := hy
      exact ⟨u + w, add_mem hu hw, map_add _ _ _⟩
  · rintro ⟨x, hx, rfl⟩
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      rw [pc_ev]
      exact AddSubmonoid.subset_closure ⟨_, List.mem_map.mpr ⟨g, hg, rfl⟩, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy

lemma repl_gen (d : ℕ) (X : ν) (l : List (Ru ν)) (c : Fin d → ℕ) :
    c ∈ TL d (repl X l) ↔ ∃ x ∈ cl (gens X l), x.1 = 1 ∧ pc d (VV X l).length x = c := by
  constructor
  · rintro ⟨a, ha, y, hy, rfl⟩
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hg, hg1⟩ := List.mem_filter.mp hg
    obtain ⟨x, hx, rfl⟩ := (pc_cl _ _ _ _).mp hy
    have h0 : x.1 = 0 ∧ x ∈ cl (gens X l) := by
      clear hy
      induction hx using AddSubmonoid.closure_induction with
      | mem x hx =>
        obtain ⟨h, hh, rfl⟩ := hx
        obtain ⟨hh, h1⟩ := List.mem_filter.mp hh
        exact ⟨by change h.1 = 0; simpa using h1, AddSubmonoid.subset_closure ⟨h, hh, rfl⟩⟩
      | zero => exact ⟨rfl, zero_mem _⟩
      | add x y _ _ hx hy => exact ⟨by simp [hx.1, hy.1], add_mem hx.2 hy.2⟩
    refine ⟨ev g + x, add_mem (AddSubmonoid.subset_closure ⟨g, hg, rfl⟩) h0.2, ?_, ?_⟩
    · have : g.1 = 1 := by simpa using hg1
      simp [ev, this, h0.1]
    · rw [map_add, pc_ev]
  · rintro ⟨x, hx, h1, rfl⟩
    obtain ⟨g, hg, h2, y, hy, rfl⟩ := (one_part _ _ hx).2 h1
    refine ⟨_, List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨hg, by simpa using h2⟩, rfl⟩,
      _, (pc_cl _ _ _ _).mpr ⟨y, hy, rfl⟩, ?_⟩
    rw [map_add, pc_ev]

lemma pc_X (d : ℕ) (V : List ν) (X : ν) : pc d V.length (ev (1, cnt V [X], [])) = 0 := by
  rw [pc_ev]
  have : (cnt V [X]).drop V.length = [] := by simp [cnt]
  simp only [this, vd_nil]

lemma repl_sound (d : ℕ) (X : ν) (l : List (Ru ν)) (c : Fin d → ℕ) (h : c ∈ TL d (repl X l)) :
    ∃ m : Multiset (Ru ν), (∀ r, r ∈ l ↔ r ∈ m) ∧ {X} + rh m = lh m ∧ cost d m = c := by
  obtain ⟨x, hx, h1, rfl⟩ := (repl_gen _ _ _ _).mp h
  obtain ⟨hx, h2⟩ := (solve_iff _ _ _).mp hx
  obtain ⟨k, m, hm, rfl⟩ := (cl_W _ _ _ _).mp hx
  have hk : k = 1 := by
    rw [ev_bcol] at h1
    simpa [sE_1, ev] using h1
  subst hk
  rw [one_smul, ev_bcol, add_assoc, ← sE_add] at h2 ⊢
  have hs : ∀ r ∈ (l : Multiset (Ru ν)) + m, r ∈ l := fun r hr =>
    (Multiset.mem_add.mp hr).elim (fun h => by simpa using h) (hm r)
  refine ⟨l + m, fun r => ⟨fun h => Multiset.mem_add.mpr (Or.inl (by simpa using h)), hs r⟩,
    (bal_iff X l _ hs).mp h2, ?_⟩
  rw [map_add, pc_X, zero_add, pc_sE]

lemma repl_complete (d : ℕ) (X : ν) (l : List (Ru ν)) (hl : l.Nodup) (m : Multiset (Ru ν))
    (h1 : ∀ r, r ∈ l ↔ r ∈ m) (h2 : {X} + rh m = lh m) : cost d m ∈ TL d (repl X l) := by
  rw [repl_gen]
  have hle : (l : Multiset (Ru ν)) ≤ m := by
    rw [Multiset.le_iff_subset (by simpa using hl)]
    intro r hr; exact (h1 r).mp (by simpa using hr)
  obtain ⟨m', rfl⟩ := Multiset.le_iff_exists_add.mp hle
  have hs := fun r hr => (h1 r).mpr hr
  refine ⟨ev (1, cnt (VV X l) [X], []) + sE (VV X l) (l + m'), (solve_iff _ _ _).mpr
    ⟨(cl_W _ _ _ _).mpr ⟨1, m', fun r hr => hs r (Multiset.mem_add.mpr (Or.inr hr)), ?_⟩,
    (bal_iff X l _ hs).mpr h2⟩, ?_, ?_⟩
  · rw [one_smul, ev_bcol, sE_add, add_assoc]
  · simp [sE_1, ev]
  · rw [map_add, pc_X, zero_add, pc_sE]

lemma rep_iff (d : ℕ) (RI : List (Ru ν)) (X : ν) (c : Fin d → ℕ) :
    c ∈ TL d (rep RI X) ↔ ∃ m, De RI {X} m ∧ cost d m = c := by
  constructor
  · rintro ⟨a, ha, y, hy, he⟩
    obtain ⟨l, hl, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨hl, hc⟩ := List.mem_filter.mp hl
    obtain ⟨m, h1, h2, h3⟩ := repl_sound d X l c ⟨a, ha, y, hy, he⟩
    have hc := (connB_iff _ _).mp hc
    have hl := (lists_iff _ _ _).mp hl
    refine ⟨m, ?_, h3⟩
    have hs : ∀ r ∈ m, r ∈ RI := fun r hr => hl.1 r ((h1 r).mpr hr)
    obtain ⟨m1, m2, rfl, a, b⟩ := gre (RI := RI) _ {X} m rfl hs h2
    have := b 0 0 De.nil
    simp only [add_zero] at this
    exact complete_aux X l hc _ m1 m2 rfl hs (fun r hr => (h1 r).mp hr) (fun r hr => (h1 r).mpr hr)
      this a
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨hb, l, h1, h2, h3, h4⟩ := (De_iff _ _ _).mp hm
    obtain ⟨a, ha, h⟩ := repl_complete d X l h1 m h4 hb
    refine ⟨a, List.mem_flatMap.mpr ⟨l, List.mem_filter.mpr ⟨(lists_iff _ _ _).mpr ⟨h2, ?_⟩,
      (connB_iff _ _).mpr h3⟩, ha⟩, h⟩
    exact (List.subperm_of_subset h1 h2).length_le
end Rep

section Trip
lemma De_zero {ν : Type} {RI : List (Ru ν)} {m} (h : De RI (([] : List ν) : Multiset ν) m) : m = 0 := by
  generalize hN : (([] : List ν) : Multiset ν) = N at h
  cases h with
  | nil => rfl
  | step r M m hr h => simp at hN
abbrev Sy := ℕ ⊕ ℕ
abbrev Rl := ℕ × List Sy
inductive Yi (R : List Rl) : List Sy → List ℕ → Prop
  | nil : Yi R [] []
  | tm (a : ℕ) (α : List Sy) (w : List ℕ) (h : Yi R α w) : Yi R (Sum.inl a :: α) (a :: w)
  | nt (A : ℕ) (β α : List Sy) (u w : List ℕ) (hr : (A, β) ∈ R) (h1 : Yi R β u) (h2 : Yi R α w) :
      Yi R (Sum.inr A :: α) (u ++ w)
abbrev St := List ℕ × ℕ
abbrev Ed := St × ℕ × St × List ℕ
abbrev NT := St × ℕ × St
abbrev Xi := St × St × List NT × List ℕ
inductive Pa (d : ℕ) (E : List Ed) : St → List ℕ → St → (Fin d → ℕ) → Prop
  | nil (p : St) : Pa d E p [] p 0
  | cons (e : Ed) (w : List ℕ) (q : St) (c : Fin d → ℕ) (he : e ∈ E) (h : Pa d E e.2.2.1 w q c) :
      Pa d E e.1 (e.2.1 :: w) q (vd d e.2.2.2 + c)

lemma Pa_app {d : ℕ} {E : List Ed} {p q r : St} {u w : List ℕ} {c c' : Fin d → ℕ}
    (h : Pa d E p u q c) (h' : Pa d E q w r c') : Pa d E p (u ++ w) r (c + c') := by
  induction h with
  | nil => simpa using h'
  | cons e w q c he _ ih => rw [add_assoc]; exact Pa.cons e _ _ _ he (ih h')
lemma Pa_split {d : ℕ} {E : List Ed} (u : List ℕ) : ∀ {p r : St} {w : List ℕ} {c : Fin d → ℕ},
    Pa d E p (u ++ w) r c → ∃ q c1 c2, Pa d E p u q c1 ∧ Pa d E q w r c2 ∧ c = c1 + c2 := by
  induction u with
  | nil => intro p r w c h; exact ⟨p, 0, c, Pa.nil p, h, by simp⟩
  | cons a u ih =>
    intro p r w c h
    cases h with
    | cons e _ _ c he h =>
      obtain ⟨q, c1, c2, h1, h2, rfl⟩ := ih h
      exact ⟨q, _, c2, Pa.cons e _ _ _ he h1, h2, by rw [add_assoc]⟩

def exs (Qs : List St) (E : List Ed) (s : Sy) (acc : List Xi) : List Xi :=
  Sum.casesOn s
    (fun a => E.flatMap fun e => (acc.filter fun x => decide (e.2.1 = a) && decide (x.1 = e.2.2.1)).map
      fun x => (e.1, x.2.1, x.2.2.1, addL e.2.2.2 x.2.2.2))
    (fun B => Qs.flatMap fun p => acc.map fun x => (p, x.2.1, (p, B, x.1) :: x.2.2.1, x.2.2.2))
def exl (Qs : List St) (E : List Ed) (α : List Sy) : List Xi :=
  α.foldr (exs Qs E) (Qs.map fun p => (p, p, [], []))
def RIs (Qs : List St) (E : List Ed) (R : List Rl) : List (Ru NT) :=
  R.flatMap fun r => (exl Qs E r.2).map fun x => ((x.1, r.1, x.2.1), x.2.2.1, x.2.2.2)

lemma vd_addL (d : ℕ) (x y : List ℕ) : vd d (addL x y) = vd d x + vd d y := by
  funext i; exact congrFun (gv_add x y) i
lemma cost_cons {ν : Type} (d : ℕ) (r : Ru ν) (m) : cost d (r ::ₘ m) = vd d r.2.2 + cost d m := by simp [cost]
lemma cost_add {ν : Type} (d : ℕ) (m m' : Multiset (Ru ν)) : cost d (m + m') = cost d m + cost d m' := by simp [cost]
lemma cost_zero {ν : Type} (d : ℕ) : cost d (0 : Multiset (Ru ν)) = 0 := by simp [cost]

lemma trip1 (d : ℕ) (Qs : List St) (E : List Ed) (R : List Rl)
    (hE : ∀ e ∈ E, e.1 ∈ Qs ∧ e.2.2.1 ∈ Qs) {α : List Sy} {w : List ℕ} (h : Yi R α w) :
    ∀ p q c, p ∈ Qs → Pa d E p w q c → ∃ x ∈ exl Qs E α, x.1 = p ∧ x.2.1 = q ∧
      ∃ m, De (RIs Qs E R) (x.2.2.1 : Multiset NT) m ∧ c = vd d x.2.2.2 + cost d m := by
  have hend : ∀ p w q (c : Fin d → ℕ), Pa d E p w q c → p ∈ Qs → q ∈ Qs := by
    intro p w q c h
    induction h with
    | nil => exact id
    | cons e w q c he _ ih => exact fun _ => ih (hE e he).2
  induction h with
  | nil =>
    intro p q c hp hP
    cases hP
    exact ⟨(p, p, [], []), List.mem_map.mpr ⟨p, hp, rfl⟩, rfl, rfl, 0, De.nil,
      by simp [vd_nil, cost_zero]⟩
  | tm a α w _ ih =>
    intro p q c hp hP
    cases hP with
    | cons e _ _ c he hP =>
      obtain ⟨x, hx, h1, h2, m, h3, rfl⟩ := ih _ _ _ (hE e he).2 hP
      refine ⟨(e.1, x.2.1, x.2.2.1, addL e.2.2.2 x.2.2.2), ?_, rfl, h2, m, h3, ?_⟩
      · change _ ∈ exs Qs E (Sum.inl e.2.1) (exl Qs E α)
        exact List.mem_flatMap.mpr ⟨e, he, List.mem_map.mpr ⟨x, List.mem_filter.mpr
          ⟨hx, by simp [h1]⟩, rfl⟩⟩
      · simp only [vd_addL, add_assoc]
  | nt A β α u w hr _ _ ih1 ih2 =>
    intro p q c hp hP
    obtain ⟨p', c1, c2, hP1, hP2, rfl⟩ := Pa_split u hP
    obtain ⟨x, hx, rfl, rfl, m, h3, rfl⟩ := ih1 _ _ _ hp hP1
    obtain ⟨y, hy, h1, rfl, m', h3', rfl⟩ := ih2 _ _ _ (hend _ _ _ _ hP1 hp) hP2
    refine ⟨(x.1, y.2.1, (x.1, A, y.1) :: y.2.2.1, y.2.2.2), ?_, rfl, rfl,
      ((x.1, A, x.2.1), x.2.2.1, x.2.2.2) ::ₘ (m + m'), ?_, ?_⟩
    · change _ ∈ exs Qs E (Sum.inr A) (exl Qs E α)
      exact List.mem_flatMap.mpr ⟨x.1, hp, List.mem_map.mpr ⟨y, hy, rfl⟩⟩
    · have := De.step (RI := RIs Qs E R) ((x.1, A, x.2.1), x.2.2.1, x.2.2.2) (y.2.2.1 : Multiset NT) (m + m')
        (List.mem_flatMap.mpr ⟨_, hr, List.mem_map.mpr ⟨x, hx, rfl⟩⟩) (De_add h3 h3')
      rw [← Multiset.cons_coe, h1]
      exact this
    · rw [cost_cons, cost_add]; simp only; abel

lemma trip2 (d : ℕ) (Qs : List St) (E : List Ed) (R : List Rl) (n : ℕ) :
    ∀ (α : List Sy) (x : Xi) (m : Multiset (Ru NT)), Multiset.card m ≤ n → x ∈ exl Qs E α →
      De (RIs Qs E R) (x.2.2.1 : Multiset NT) m →
      ∃ w, Yi R α w ∧ Pa d E x.1 w x.2.1 (vd d x.2.2.2 + cost d m) := by
  induction n with
  | zero =>
    intro α
    induction α with
    | nil =>
      intro x m _ hx hD
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      obtain rfl := De_zero hD
      exact ⟨[], Yi.nil, by simpa [vd_nil, cost_zero] using Pa.nil p⟩
    | cons s α ih =>
      intro x m hm hx hD
      change _ ∈ exs Qs E s (exl Qs E α) at hx
      cases s with
      | inl a =>
        obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        obtain ⟨hy, h1⟩ := List.mem_filter.mp hy
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        obtain ⟨w, h2, h3⟩ := ih y m hm hy hD
        refine ⟨a :: w, Yi.tm a α w h2, ?_⟩
        rw [h1.2] at h3
        have := Pa.cons e _ _ _ he h3
        rw [h1.1, ← add_assoc, ← vd_addL] at this
        exact this
      | inr B =>
        obtain ⟨p, hp, hx⟩ := List.mem_flatMap.mp hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        have : m = 0 := Multiset.card_eq_zero.mp (Nat.le_zero.mp hm)
        subst this
        have := De_bal hD
        simp [rh, lh] at this
  | succ n ihn =>
    intro α
    induction α with
    | nil =>
      intro x m _ hx hD
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      obtain rfl := De_zero hD
      exact ⟨[], Yi.nil, by simpa [vd_nil, cost_zero] using Pa.nil p⟩
    | cons s α ih =>
      intro x m hm hx hD
      change _ ∈ exs Qs E s (exl Qs E α) at hx
      cases s with
      | inl a =>
        obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        obtain ⟨hy, h1⟩ := List.mem_filter.mp hy
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        obtain ⟨w, h2, h3⟩ := ih y m hm hy hD
        refine ⟨a :: w, Yi.tm a α w h2, ?_⟩
        rw [h1.2] at h3
        have := Pa.cons e _ _ _ he h3
        rw [h1.1, ← add_assoc, ← vd_addL] at this
        exact this
      | inr B =>
        obtain ⟨p, hp, hx⟩ := List.mem_flatMap.mp hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        obtain ⟨m1, m2, rfl, a, b⟩ := De_split hD {(p, B, y.1)} (y.2.2.1 : Multiset NT)
          (by rw [← Multiset.cons_coe, Multiset.singleton_add])
        have : ∃ r ∈ RIs Qs E R, r.1 = (p, B, y.1) ∧ ∃ m', m1 = r ::ₘ m' ∧
            De (RIs Qs E R) (r.2.1 : Multiset NT) m' := by
          generalize hN : ({(p, B, y.1)} : Multiset NT) = N at a
          cases a with
          | nil => simp at hN
          | step r M m' hr h =>
            have h1 : r.1 ∈ ({(p, B, y.1)} : Multiset NT) := by rw [hN]; simp
            have h1 := Multiset.mem_singleton.mp h1
            have h2 : M = 0 := by
              have := congrArg Multiset.card hN
              simp at this
              exact this
            subst h2
            exact ⟨r, hr, h1, m', rfl, by simpa using h⟩
        obtain ⟨r, hr, h1, m', rfl, hD'⟩ := this
        obtain ⟨⟨A, β⟩, hrR, hr⟩ := List.mem_flatMap.mp hr
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr
        simp only [Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl, h1⟩ := h1
        simp only [Multiset.card_add, Multiset.card_cons] at hm
        obtain ⟨u, hu, hPu⟩ := ihn β z m' (by omega) hz hD'
        obtain ⟨w, hw, hPw⟩ := ih y m2 (by omega) hy b
        refine ⟨u ++ w, Yi.nt _ _ _ _ _ hrR hu hw, ?_⟩
        rw [h1] at hPu
        have := Pa_app hPu hPw
        rw [cost_add, cost_cons]
        convert this using 1
        abel

lemma trip (d : ℕ) (Qs : List St) (E : List Ed) (R : List Rl)
    (hE : ∀ e ∈ E, e.1 ∈ Qs ∧ e.2.2.1 ∈ Qs) (p q : St) (hp : p ∈ Qs) (A : ℕ) (c : Fin d → ℕ) :
    c ∈ TL d (rep (RIs Qs E R) (p, A, q)) ↔ ∃ w, Yi R [Sum.inr A] w ∧ Pa d E p w q c := by
  rw [rep_iff]
  constructor
  · rintro ⟨m, hm, rfl⟩
    by_cases hq : q ∈ Qs
    · obtain ⟨w, h1, h2⟩ := trip2 d Qs E R _ [Sum.inr A] (p, q, [(p, A, q)], []) m le_rfl (by
        change _ ∈ exs Qs E (Sum.inr A) (exl Qs E [])
        exact List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨(q, q, [], []),
          List.mem_map.mpr ⟨q, hq, rfl⟩, rfl⟩⟩) (by simpa using hm)
      exact ⟨w, h1, by simpa [vd_nil] using h2⟩
    · exfalso
      have hb := De_bal hm
      have : (p, A, q) ∈ lh m := by rw [← hb]; simp
      obtain ⟨r, hr, h1⟩ := Multiset.mem_map.mp this
      obtain ⟨r', _, hr'⟩ := List.mem_flatMap.mp (De_sub hm r hr)
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr'
      have hend : ∀ (α : List Sy) (x : Xi), x ∈ exl Qs E α → x.2.1 ∈ Qs := by
        intro α
        induction α with
        | nil => intro x hx; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact hp
        | cons s α ih =>
          intro x hx
          change _ ∈ exs Qs E s (exl Qs E α) at hx
          cases s with
          | inl a =>
            obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            exact ih y (List.mem_filter.mp hy).1
          | inr B =>
            obtain ⟨p, hp, hx⟩ := List.mem_flatMap.mp hx
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            exact ih y hy
      simp only [Prod.mk.injEq] at h1
      exact hq (h1.2.2 ▸ hend _ x hx)
  · rintro ⟨w, h1, h2⟩
    obtain ⟨x, hx, rfl, rfl, m, h3, rfl⟩ := trip1 d Qs E R hE h1 _ _ _ hp h2
    change _ ∈ exs Qs E (Sum.inr A) (exl Qs E []) at hx
    obtain ⟨p, hp, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
    exact ⟨m, by simpa using h3, by simp [vd_nil]⟩
end Trip
section Lang
lemma Yi_app {R : List Rl} {α β : List Sy} {u w : List ℕ} (h : Yi R α u) (h' : Yi R β w) :
    Yi R (α ++ β) (u ++ w) := by
  induction h with
  | nil => exact h'
  | tm a α w _ ih => exact Yi.tm a _ _ ih
  | nt A β' α u w hr h1 _ _ ih => rw [List.append_assoc]; exact Yi.nt A β' _ _ _ hr h1 ih
lemma Yi_split {R : List Rl} (α : List Sy) : ∀ {β : List Sy} {w : List ℕ}, Yi R (α ++ β) w →
    ∃ u v, w = u ++ v ∧ Yi R α u ∧ Yi R β v := by
  induction α with
  | nil => intro β w h; exact ⟨[], w, rfl, Yi.nil, h⟩
  | cons s α ih =>
    intro β w h
    cases h with
    | tm a _ w h => obtain ⟨u, v, rfl, h1, h2⟩ := ih h; exact ⟨a :: u, v, rfl, Yi.tm a _ _ h1, h2⟩
    | nt A β' _ u w hr h1 h =>
      obtain ⟨u', v, rfl, h2, h3⟩ := ih h
      exact ⟨u ++ u', v, by rw [List.append_assoc], Yi.nt A β' _ _ _ hr h1 h2, h3⟩
lemma Yi_term (R : List Rl) (w : List ℕ) : Yi R (w.map Sum.inl) w := by
  induction w with
  | nil => exact Yi.nil
  | cons a w ih => exact Yi.tm a _ _ ih
lemma Yi_mono {R R' : List Rl} (h : R ⊆ R') {α : List Sy} {w : List ℕ} (hY : Yi R α w) : Yi R' α w := by
  induction hY with
  | nil => exact Yi.nil
  | tm a α w _ ih => exact Yi.tm a _ _ ih
  | nt A β α u w hr _ _ ih1 ih2 => exact Yi.nt A β _ _ _ (h hr) ih1 ih2
lemma Yi_one {R : List Rl} {A : ℕ} {w : List ℕ} : Yi R [Sum.inr A] w ↔ ∃ β, (A, β) ∈ R ∧ Yi R β w := by
  constructor
  · intro h
    cases h with
    | nt _ β _ u w hr h1 h2 => cases h2; exact ⟨β, hr, by simpa using h1⟩
  · rintro ⟨β, hr, h⟩
    simpa using Yi.nt A β [] w [] hr h Yi.nil
lemma Yi_letters {R : List Rl} (p : ℕ → Prop) (hR : ∀ r ∈ R, ∀ t, Sum.inl t ∈ r.2 → p t)
    {α : List Sy} {w : List ℕ} (h : Yi R α w) : (∀ t, Sum.inl t ∈ α → p t) → ∀ a ∈ w, p a := by
  induction h with
  | nil => intro _ a ha; simp at ha
  | tm a α w _ ih =>
    intro hα b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hα _ (by simp)
    · exact ih (fun t ht => hα t (by simp [ht])) b hb
  | nt A β α u w hr _ _ ih1 ih2 =>
    intro hα b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact ih1 (hR _ hr) b hb
    · exact ih2 (fun t ht => hα t (by simp [ht])) b hb

def sub (T : ℕ) (y w : List ℕ) : List ℕ := w.flatMap fun a => if a = T then y else [a]
lemma sub_app (T : ℕ) (y u w : List ℕ) : sub T y (u ++ w) = sub T y u ++ sub T y w := by simp [sub]
lemma sub_id (T : ℕ) (y w : List ℕ) (h : ∀ a ∈ w, a ≠ T) : sub T y w = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have h1 := h a (by simp)
    have := ih fun b hb => h b (by simp [hb])
    simp only [sub] at this
    simp [sub, List.flatMap_cons, h1, this]
lemma sub_ctx (T : ℕ) (y u v : List ℕ) (hu : ∀ a ∈ u, a ≠ T) (hv : ∀ a ∈ v, a ≠ T) :
    sub T y (u ++ T :: v) = u ++ y ++ v := by
  rw [sub_app, sub_id _ _ _ hu]
  have : sub T y (T :: v) = y ++ sub T y v := by simp [sub, List.flatMap_cons]
  rw [this, sub_id _ _ _ hv, List.append_assoc]
lemma Yi_sub {R R' : List Rl} {A T : ℕ} {y : List ℕ} (hRR : R ⊆ R')
    (hR : ∀ r ∈ R, ∀ t, Sum.inl t ∈ r.2 → t ≠ T) (hy : Yi R' [Sum.inr A] y)
    {α : List Sy} {w : List ℕ} (h : Yi ((A, [Sum.inl T]) :: R) α w) :
    (∀ t, Sum.inl t ∈ α → t ≠ T) → Yi R' α (sub T y w) := by
  induction h with
  | nil => intro _; exact Yi.nil
  | tm a α w _ ih =>
    intro hα
    have h1 : a ≠ T := hα a (by simp)
    have : sub T y (a :: w) = a :: sub T y w := by simp [sub, List.flatMap_cons, h1]
    rw [this]
    exact Yi.tm a _ _ (ih fun t ht => hα t (by simp [ht]))
  | nt B β α u w hr h1 _ ih1 ih2 =>
    intro hα
    rw [sub_app]
    have h2 := ih2 fun t ht => hα t (by simp [ht])
    rcases List.mem_cons.mp hr with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have : u = [T] := by cases h1 with | tm _ _ w h => cases h; rfl
      subst this
      have : sub T y [T] = y := by simp [sub]
      rw [this]
      exact Yi_app hy h2
    · exact Yi.nt B β _ _ _ (hRR h) (ih1 (hR _ h)) h2

lemma decomp {R : List Rl} (A T : ℕ) {α : List Sy} {w : List ℕ} (h : Yi R α w) :
    Yi (R.filter fun r => decide (r.1 ≠ A)) α w ∨ ∃ β u v w', (A, β) ∈ R ∧
      Yi (R.filter fun r => decide (r.1 ≠ A)) β w' ∧ w = u ++ w' ++ v ∧
      Yi ((A, [Sum.inl T]) :: R) α (u ++ T :: v) := by
  have hm : R ⊆ (A, [Sum.inl T]) :: R := fun x hx => List.mem_cons_of_mem _ hx
  induction h with
  | nil => exact Or.inl Yi.nil
  | tm a α w _ ih =>
    rcases ih with ih | ⟨β, u, v, w', h1, h2, rfl, h3⟩
    · exact Or.inl (Yi.tm a _ _ ih)
    · exact Or.inr ⟨β, a :: u, v, w', h1, h2, by simp, Yi.tm a _ _ h3⟩
  | nt B γ α u w hr hY1 hY2 ih1 ih2 =>
    rcases ih2 with ih2 | ⟨β, u', v, w', h1, h2, rfl, h3⟩
    · rcases ih1 with ih1 | ⟨β, u', v, w', h1, h2, rfl, h3⟩
      · by_cases hB : B = A
        · subst hB
          refine Or.inr ⟨γ, [], w, u, hr, ih1, by simp, ?_⟩
          exact Yi.nt B [Sum.inl T] α [T] w (by simp) (Yi.tm T _ _ Yi.nil) (Yi_mono hm hY2)
        · exact Or.inl (Yi.nt B γ _ _ _ (List.mem_filter.mpr ⟨hr, by simpa using hB⟩) ih1 ih2)
      · refine Or.inr ⟨β, u', v ++ w, w', h1, h2, by simp, ?_⟩
        have := Yi.nt B γ α _ _ (hm hr) h3 (Yi_mono hm hY2)
        simpa using this
    · refine Or.inr ⟨β, u ++ u', v, w', h1, h2, by simp, ?_⟩
      have := Yi.nt B γ α _ _ (hm hr) (Yi_mono hm hY1) h3
      simpa using this
end Lang

section Words
def wdf : List (List ℕ) → (ℕ → ℕ) → List ℕ
  | [], _ => []
  | w :: ws, f => (List.replicate (f 0) w).flatten ++ wdf ws fun i => f (i + 1)
def Im (a : List (List ℕ)) (w : List ℕ) : Prop := ∃ f, w = wdf a f
lemma wdf_zero (a : List (List ℕ)) : wdf a (fun _ => 0) = [] := by
  induction a with
  | nil => rfl
  | cons w a ih => simp [wdf, ih]
lemma Im_nil (a : List (List ℕ)) : Im a [] := ⟨_, (wdf_zero a).symm⟩
lemma Im_app (a : List (List ℕ)) : ∀ {b : List (List ℕ)} {w w' : List ℕ}, Im a w → Im b w' →
    Im (a ++ b) (w ++ w') := by
  induction a with
  | nil => rintro b w w' ⟨f, rfl⟩ h; exact h
  | cons x a ih =>
    rintro b w w' ⟨f, rfl⟩ h
    obtain ⟨g, hg⟩ := ih ⟨fun i => f (i + 1), rfl⟩ h
    refine ⟨fun i => Nat.casesOn i (f 0) g, ?_⟩
    change _ = (List.replicate (f 0) x).flatten ++ wdf (a ++ b) g
    rw [← hg, wdf, List.append_assoc]
lemma Im_pow (a : List (List ℕ)) (r : List ℕ) (hr : r ∈ a) (i : ℕ) :
    Im a (List.replicate i r).flatten := by
  induction a with
  | nil => simp at hr
  | cons x a ih =>
    rcases List.mem_cons.mp hr with rfl | hr
    · refine ⟨fun k => Nat.casesOn k i fun _ => 0, ?_⟩
      change _ = (List.replicate i r).flatten ++ wdf a (fun _ => 0)
      rw [wdf_zero, List.append_nil]
    · obtain ⟨g, hg⟩ := ih hr
      refine ⟨fun k => Nat.casesOn k 0 g, ?_⟩
      change _ = (List.replicate 0 x).flatten ++ wdf a g
      simpa using hg
def Pw (W : List (List ℕ)) (k : ℕ) (w : List ℕ) : Prop := Im (List.replicate k W).flatten w
lemma Pw_app {W : List (List ℕ)} {k l : ℕ} {w w' : List ℕ} (h : Pw W k w) (h' : Pw W l w') :
    Pw W (k + l) (w ++ w') := by
  rw [Pw, List.replicate_add, List.flatten_append]; exact Im_app _ h h'
lemma Pw_mono {W : List (List ℕ)} {k l : ℕ} (hkl : k ≤ l) {w : List ℕ} (h : Pw W k w) : Pw W l w := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkl
  simpa using Pw_app h (Im_nil _ : Pw W m [])
lemma Pw_one {W : List (List ℕ)} {r : List ℕ} (hr : r ∈ W) (i : ℕ) : Pw W 1 (List.replicate i r).flatten := by
  simpa [Pw] using Im_pow W r hr i

lemma comm_pow (n : ℕ) : ∀ u z : List ℕ, u.length + z.length ≤ n → u ++ z = z ++ u →
    ∃ r i j, u = (List.replicate i r).flatten ∧ z = (List.replicate j r).flatten := by
  induction n with
  | zero =>
    intro u z h _
    have h1 : u = [] := List.length_eq_zero_iff.mp (by omega)
    have h2 : z = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨[], 0, 0, by simp [h1], by simp [h2]⟩
  | succ n ih =>
    intro u z h he
    by_cases h1 : u = []
    · exact ⟨z, 0, 1, by simp [h1], by simp⟩
    by_cases h2 : z = []
    · exact ⟨u, 1, 0, by simp, by simp [h2]⟩
    have l1 := List.length_pos_iff.mpr h1
    have l2 := List.length_pos_iff.mpr h2
    rcases le_total u.length z.length with hl | hl
    · obtain ⟨t, rfl⟩ : u <+: z :=
        List.prefix_of_prefix_length_le ⟨z, he⟩ ⟨u, rfl⟩ hl
      have he' : u ++ t = t ++ u := by
        have := he; rw [List.append_assoc] at this; exact List.append_cancel_left this
      obtain ⟨r, i, j, e1, e2⟩ := ih u t (by simp at h; omega) he'
      refine ⟨r, i, i + j, e1, ?_⟩
      rw [List.replicate_add, List.flatten_append, ← e1, ← e2]
    · obtain ⟨t, rfl⟩ : z <+: u :=
        List.prefix_of_prefix_length_le ⟨u, he.symm⟩ ⟨z, rfl⟩ hl
      have he' : t ++ z = z ++ t := by
        have := he; rw [List.append_assoc] at this; exact List.append_cancel_left this
      obtain ⟨r, i, j, e1, e2⟩ := ih t z (by simp at h; omega) he'
      refine ⟨r, j + i, j, ?_, e2⟩
      rw [List.replicate_add, List.flatten_append, ← e1, ← e2]

/-- blocks of equal length are determined by their concatenation -/
lemma block_inj (f : Bool → List ℕ) (p : ℕ) (hp : ∀ b, (f b).length = p) (hf : f true ≠ f false) :
    ∀ s s' : List Bool, s.length = s'.length → (s.map f).flatten = (s'.map f).flatten → s = s' := by
  intro s
  induction s with
  | nil => intro s' h _; exact (List.length_eq_zero_iff.mp h.symm).symm
  | cons b s ih =>
    intro s' h he
    cases s' with
    | nil => simp at h
    | cons b' s' =>
      simp only [List.map_cons, List.flatten_cons] at he
      obtain ⟨h1, h2⟩ := List.append_inj he (by rw [hp, hp])
      have : b = b' := by
        cases b <;> cases b' <;> first | rfl | exact absurd h1 hf | exact absurd h1.symm hf
      rw [this, ih s' (by simpa using h) h2]

lemma small_exp (ws : List (List ℕ)) : ∀ es : List ℕ, es.length = ws.length →
    ∃ g : Fin ws.length → ℕ,
      (∀ i, g i ≤ (List.zipWith (fun u k => (List.replicate k u).flatten) ws es).flatten.length) ∧
      (List.zipWith (fun u k => (List.replicate k u).flatten) ws es).flatten =
      (List.zipWith (fun u k => (List.replicate k u).flatten) ws (List.ofFn g)).flatten := by
  induction ws with
  | nil => intro es _; exact ⟨fun i => i.elim0, fun i => i.elim0, by simp⟩
  | cons w ws ih =>
    intro es h
    cases es with
    | nil => simp at h
    | cons e es =>
      obtain ⟨g, h1, h2⟩ := ih es (by simpa using h)
      refine ⟨Fin.cons (if w = [] then 0 else e) g, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · simp only [Fin.cons_zero, List.zipWith_cons_cons, List.flatten_cons, List.length_append]
          by_cases hw : w = []
          · simp [hw]
          · have := List.length_pos_iff.mpr hw
            simp only [hw, if_false, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
            have := Nat.le_mul_of_pos_right e this
            omega
        · simp only [Fin.cons_succ, List.zipWith_cons_cons, List.flatten_cons, List.length_append]
          exact le_trans (h1 i) (by omega)
      · rw [List.ofFn_cons]
        simp only [List.zipWith_cons_cons, List.flatten_cons]
        rw [← h2]
        congr 1
        by_cases hw : w = [] <;> simp [hw]

lemma exp_beats (c D k : ℕ) : ∃ n : ℕ, (c + n * D + 1) ^ k < 2 ^ n := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt k (r := (2:ℝ)) (by norm_num)
  have hK : (0:ℝ) < 1 / ((c + D + 1 : ℕ) : ℝ) ^ k := by positivity
  obtain ⟨n, hn, h1⟩ := ((h.eventually (gt_mem_nhds hK)).and (Filter.eventually_ge_atTop 1)).exists
  refine ⟨n, ?_⟩
  have h2 : c + n * D + 1 ≤ n * (c + D + 1) := by nlinarith
  refine lt_of_le_of_lt (Nat.pow_le_pow_left h2 k) ?_
  rw [mul_pow]
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hn
  exact_mod_cast hn

lemma growth (L : List ℕ → Prop) (ws : List (List ℕ))
    (hb : ∀ w, L w → ∃ es : List ℕ, es.length = ws.length ∧
      w = (List.zipWith (fun u k => (List.replicate k u).flatten) ws es).flatten)
    (x y w0 : List ℕ) (P Q : Bool → List ℕ) (p q : ℕ) (hP : ∀ b, (P b).length = p)
    (hQ : ∀ b, (Q b).length = q)
    (h : ∀ s : List Bool, L (x ++ ((s.map P).flatten ++ w0 ++ (s.reverse.map Q).flatten) ++ y)) :
    P true = P false ∧ Q true = Q false := by
  by_contra hno
  obtain ⟨n, hn⟩ := exp_beats (x.length + w0.length + y.length) (p + q) ws.length
  have lenP : ∀ s : List Bool, ((s.map P).flatten).length = s.length * p := by
    intro s; induction s with
    | nil => simp
    | cons b s ih => simp only [List.map_cons, List.flatten_cons, List.length_append, hP, ih,
        List.length_cons]; ring
  have lenQ : ∀ s : List Bool, ((s.map Q).flatten).length = s.length * q := by
    intro s; induction s with
    | nil => simp
    | cons b s ih => simp only [List.map_cons, List.flatten_cons, List.length_append, hQ, ih,
        List.length_cons]; ring
  have ex : ∀ s : Fin n → Bool, ∃ g : Fin ws.length → Fin (x.length + w0.length + y.length + n * (p + q) + 1),
      x ++ (((List.ofFn s).map P).flatten ++ w0 ++ ((List.ofFn s).reverse.map Q).flatten) ++ y =
      (List.zipWith (fun u k => (List.replicate k u).flatten) ws (List.ofFn fun i => (g i).val)).flatten := by
    intro s
    obtain ⟨es, h1, h2⟩ := hb _ (h (List.ofFn s))
    obtain ⟨g, h3, h4⟩ := small_exp ws es h1
    rw [← h2] at h3 h4
    refine ⟨fun i => ⟨g i, ?_⟩, h4⟩
    have := h3 i
    simp only [List.length_append, lenP, lenQ, List.length_reverse, List.length_ofFn] at this
    rw [mul_add]; omega
  choose g hg using ex
  have inj : Function.Injective g := by
    intro s s' he
    have h1 := hg s
    rw [he, ← hg s'] at h1
    have h1 := List.append_cancel_right h1
    have h1 := List.append_cancel_left h1
    obtain ⟨h1, h2⟩ := List.append_inj h1 (by
      rw [List.length_append, List.length_append, lenP, lenP]; simp)
    have h1 := List.append_cancel_right h1
    apply List.ofFn_injective
    by_cases hp : P true = P false
    · have hq : Q true ≠ Q false := fun hq => hno ⟨hp, hq⟩
      have := block_inj Q q hQ hq _ _ (by simp) h2
      exact List.reverse_injective this
    · exact block_inj P p hP hp _ _ (by simp) h1
  have := Fintype.card_le_of_injective g inj
  simp at this
  omega
end Words
section Bound
def qa : St := ([], 0)
def qb : St := ([], 1)
def EH (T x y : ℕ) : List Ed :=
  ((List.range T).flatMap fun t => [(qa, t, qa, [x]), (qb, t, qb, [y])]) ++ [(qa, T, qb, [])]
def QH : List St := [qa, qb]
lemma EH_mem (T x y : ℕ) (e : Ed) : e ∈ EH T x y ↔
    (∃ t < T, e = (qa, t, qa, [x]) ∨ e = (qb, t, qb, [y])) ∨ e = (qa, T, qb, []) := by
  simp [EH]
lemma qab : qa ≠ qb := by decide
lemma EH_cl (T x y : ℕ) : ∀ e ∈ EH T x y, e.1 ∈ QH ∧ e.2.2.1 ∈ QH := by
  intro e he
  rcases (EH_mem _ _ _ _).mp he with ⟨t, _, rfl | rfl⟩ | rfl <;> simp [QH]
lemma EH_b {T x y : ℕ} {p q : St} {w : List ℕ} {c : Fin 1 → ℕ} (h : Pa 1 (EH T x y) p w q c) :
    p = qb → (∀ a ∈ w, a < T) ∧ c 0 = y * w.length := by
  induction h with
  | nil => intro _; simp
  | cons e w q c he _ ih =>
    intro hp
    rcases (EH_mem _ _ _ _).mp he with ⟨t, ht, rfl | rfl⟩ | rfl
    · exact absurd hp qab
    · obtain ⟨h1, h2⟩ := ih rfl
      refine ⟨fun a ha => ?_, ?_⟩
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact ht
        · exact h1 a ha
      · simp only [Pi.add_apply, h2, List.length_cons]
        have : vd 1 [y] 0 = y := rfl
        rw [this]; ring
    · exact absurd hp qab
lemma EH_a {T x y : ℕ} {p q : St} {w : List ℕ} {c : Fin 1 → ℕ} (h : Pa 1 (EH T x y) p w q c) :
    p = qa → q = qb → ∃ u v, w = u ++ T :: v ∧ (∀ a ∈ u, a < T) ∧ (∀ a ∈ v, a < T) ∧
      c 0 = x * u.length + y * v.length := by
  induction h with
  | nil => intro h1 h2; exact absurd (h1.symm.trans h2) qab
  | cons e w q c he hP ih =>
    intro hp hq
    rcases (EH_mem _ _ _ _).mp he with ⟨t, ht, rfl | rfl⟩ | rfl
    · obtain ⟨u, v, rfl, h1, h2, h3⟩ := ih rfl hq
      refine ⟨t :: u, v, rfl, fun a ha => ?_, h2, ?_⟩
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact ht
        · exact h1 a ha
      · simp only [Pi.add_apply, h3, List.length_cons]
        have : vd 1 [x] 0 = x := rfl
        rw [this]; ring
    · exact absurd hp.symm qab
    · obtain ⟨h1, h2⟩ := EH_b hP rfl
      exact ⟨[], w, rfl, by simp, h1, by simp [h2, vd_nil]⟩
lemma EH_mk (T x y : ℕ) (u v : List ℕ) (hu : ∀ a ∈ u, a < T) (hv : ∀ a ∈ v, a < T) :
    ∃ c : Fin 1 → ℕ, Pa 1 (EH T x y) qa (u ++ T :: v) qb c := by
  have h2 : ∀ v : List ℕ, (∀ a ∈ v, a < T) → ∃ c : Fin 1 → ℕ, Pa 1 (EH T x y) qb v qb c := by
    intro v
    induction v with
    | nil => intro _; exact ⟨0, Pa.nil _⟩
    | cons a v ih =>
      intro hv
      obtain ⟨c, hc⟩ := ih fun b hb => hv b (by simp [hb])
      exact ⟨_, Pa.cons (qb, a, qb, [y]) v qb c ((EH_mem _ _ _ _).mpr (Or.inl ⟨a, hv a (by simp),
        Or.inr rfl⟩)) hc⟩
  induction u with
  | nil =>
    obtain ⟨c, hc⟩ := h2 v hv
    exact ⟨_, Pa.cons (qa, T, qb, []) v qb c ((EH_mem _ _ _ _).mpr (Or.inr rfl)) hc⟩
  | cons a u ih =>
    obtain ⟨c, hc⟩ := ih fun b hb => hu b (by simp [hb])
    exact ⟨_, Pa.cons (qa, a, qa, [x]) (u ++ T :: v) qb c ((EH_mem _ _ _ _).mpr (Or.inl
      ⟨a, hu a (by simp), Or.inl rfl⟩)) hc⟩

def bnd (L : List LA) : ℕ := (L.map beta).sum
lemma bnd_spec (L : List LA) (c : Fin 1 → ℕ) (hc : c ∈ TL 1 L) (h0 : c 0 ≠ 0) :
    ∃ c' ∈ TL 1 L, c' 0 ≠ 0 ∧ c' 0 ≤ bnd L := by
  obtain ⟨a, ha, y, hy, rfl⟩ := hc
  have hB : beta a ≤ bnd L := mem_le_sum _ _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
  have h1 : vd 1 a.1 0 ≤ a.1.sum := getD_le_sum _ _
  by_cases hb : vd 1 a.1 0 = 0
  · have hy0 : y 0 ≠ 0 := by
      intro h; exact h0 (by simp [hb, h])
    have : ∃ p ∈ a.2, vd 1 p 0 ≠ 0 := by
      by_contra hno
      push Not at hno
      apply hy0
      clear h0 hy0
      induction hy using AddSubmonoid.closure_induction with
      | mem x hx => obtain ⟨p, hp, rfl⟩ := hx; exact hno p hp
      | zero => rfl
      | add x y _ _ hx hy => rw [Pi.add_apply, hx, hy]
    obtain ⟨p, hp, hp0⟩ := this
    refine ⟨_, ⟨a, ha, vd 1 p, AddSubmonoid.subset_closure ⟨p, hp, rfl⟩, rfl⟩, ?_, ?_⟩
    · simp only [Pi.add_apply]; omega
    · have h2 : vd 1 p 0 ≤ p.sum := getD_le_sum _ _
      have h3 : p.sum ≤ (a.2.map List.sum).sum := mem_le_sum _ _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
      simp only [Pi.add_apply]
      unfold beta at hB
      omega
  · refine ⟨_, ⟨a, ha, 0, zero_mem _, rfl⟩, by simpa using hb, ?_⟩
    unfold beta at hB
    simp only [add_zero]; omega

def ctxR (R : List Rl) (T x y A : ℕ) : List LA :=
  rep (RIs QH (EH T x y) ((A, [Sum.inl T]) :: R)) (qa, A, qb)
def NN (R : List Rl) (T : ℕ) : ℕ :=
  (R.map fun r => bnd (ctxR R T 1 0 r.1) + bnd (ctxR R T 0 1 r.1)).sum
def Cx (R : List Rl) (T A : ℕ) (u v : List ℕ) : Prop :=
  Yi ((A, [Sum.inl T]) :: R) [Sum.inr A] (u ++ T :: v) ∧ (∀ a ∈ u, a < T) ∧ ∀ a ∈ v, a < T

lemma ctx_short (R : List Rl) (T x y A : ℕ) (u v : List ℕ) (h : Cx R T A u v)
    (h0 : x * u.length + y * v.length ≠ 0) : ∃ u' v', Cx R T A u' v' ∧
      x * u'.length + y * v'.length ≠ 0 ∧ x * u'.length + y * v'.length ≤ bnd (ctxR R T x y A) := by
  obtain ⟨c, hc⟩ := EH_mk T x y u v h.2.1 h.2.2
  have hin : c ∈ TL 1 (ctxR R T x y A) :=
    (trip 1 QH _ _ (EH_cl T x y) qa qb (by simp [QH]) A c).mpr ⟨_, h.1, hc⟩
  have hTn : ∀ {u u' v v' : List ℕ}, (∀ a ∈ u, a < T) → (∀ a ∈ u', a < T) →
      u ++ T :: v = u' ++ T :: v' → u = u' ∧ v = v' := by
    intro u
    induction u with
    | nil =>
      intro u' v v' _ hu' he
      cases u' with
      | nil => simpa using he
      | cons a u' =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at he
        exact absurd (hu' a (by simp)) (by omega)
    | cons b u ih =>
      intro u' v v' hu hu' he
      cases u' with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at he
        exact absurd (hu b (by simp)) (by omega)
      | cons a u' =>
        simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨h1, h2⟩ := ih (fun a ha => hu a (by simp [ha])) (fun a ha => hu' a (by simp [ha])) he.2
        exact ⟨by rw [he.1, h1], h2⟩
  have hc0 : c 0 ≠ 0 := by
    obtain ⟨u', v', e, h1, h2, h3⟩ := EH_a hc rfl rfl
    obtain ⟨rfl, rfl⟩ := hTn h.2.1 h1 e
    rw [h3]; exact h0
  obtain ⟨c', h1, h2, h3⟩ := bnd_spec _ _ hin hc0
  obtain ⟨w, hw, hP⟩ := (trip 1 QH _ _ (EH_cl T x y) qa qb (by simp [QH]) A c').mp h1
  obtain ⟨u', v', rfl, h4, h5, h6⟩ := EH_a hP rfl rfl
  rw [h6] at h2 h3
  exact ⟨u', v', ⟨hw, h4, h5⟩, h2, h3⟩

lemma NN_ge (R : List Rl) (T : ℕ) (r : Rl) (hr : r ∈ R) :
    bnd (ctxR R T 1 0 r.1) + bnd (ctxR R T 0 1 r.1) ≤ NN R T :=
  mem_le_sum _ _ (List.mem_map.mpr ⟨r, hr, rfl⟩)

def Wl (T N : ℕ) : List (List ℕ) := (List.range N).flatMap fun n => box (n + 1) T
lemma Wl_mem (T N : ℕ) (r : List ℕ) : r ∈ Wl T N ↔ r ≠ [] ∧ r.length ≤ N ∧ ∀ a ∈ r, a < T := by
  simp only [Wl, List.mem_flatMap, List.mem_range, mem_box]
  constructor
  · rintro ⟨n, h1, h2, h3⟩
    exact ⟨by rintro rfl; simp at h2, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have := List.length_pos_iff.mpr h1
    exact ⟨r.length - 1, by omega, by omega, h3⟩

lemma pow_in (T N : ℕ) (u z : List ℕ) (hz : z ≠ []) (hN : z.length ≤ N) (hT : ∀ a ∈ z, a < T)
    (h : u ++ z = z ++ u) : Pw (Wl T N) 1 u := by
  obtain ⟨r, i, j, rfl, e⟩ := comm_pow _ u z le_rfl h
  have hj : j ≠ 0 := by rintro rfl; exact hz (by simp [e])
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  rw [List.replicate_succ, List.flatten_cons] at e
  have hr : r ≠ [] := by
    rintro rfl
    exact hz (by simp [e])
  refine Pw_one ((Wl_mem _ _ _).mpr ⟨hr, ?_, fun a ha => hT a (by rw [e]; simp [ha])⟩) i
  have := congrArg List.length e
  simp only [List.length_append] at this
  omega

lemma plug {R : List Rl} {T A : ℕ} (hT : ∀ r ∈ R, ∀ t, Sum.inl t ∈ r.2 → t < T) {B : ℕ} {u v t : List ℕ}
    (h : Yi ((A, [Sum.inl T]) :: R) [Sum.inr B] (u ++ T :: v)) (hu : ∀ a ∈ u, a < T)
    (hv : ∀ a ∈ v, a < T) (ht : Yi R [Sum.inr A] t) : Yi R [Sum.inr B] (u ++ t ++ v) := by
  have := Yi_sub (List.Subset.refl R) (fun r hr t ht => (hT r hr t ht).ne) ht h (by simp)
  rwa [sub_ctx _ _ _ _ (fun a ha => (hu a ha).ne) (fun a ha => (hv a ha).ne)] at this

lemma commute {R : List Rl} {T S A : ℕ} (hT : ∀ r ∈ R, ∀ t, Sum.inl t ∈ r.2 → t < T)
    (ws : List (List ℕ))
    (hb : ∀ w, Yi R [Sum.inr S] w → ∃ es : List ℕ, es.length = ws.length ∧
      w = (List.zipWith (fun u k => (List.replicate k u).flatten) ws es).flatten)
    {x y w0 : List ℕ} (hS : ∀ t, Yi R [Sum.inr A] t → Yi R [Sum.inr S] (x ++ t ++ y))
    (h0 : Yi R [Sum.inr A] w0) {u v u' v' : List ℕ} (h : Cx R T A u v) (h' : Cx R T A u' v') :
    u ++ u' = u' ++ u ∧ v' ++ v = v ++ v' := by
  refine growth (fun w => Yi R [Sum.inr S] w) ws hb x y w0
    (fun b => cond b (u ++ u') (u' ++ u)) (fun b => cond b (v' ++ v) (v ++ v'))
    (u.length + u'.length) (v.length + v'.length)
    (by intro b; cases b <;> simp [add_comm]) (by intro b; cases b <;> simp [add_comm]) ?_
  intro s
  apply hS
  induction s with
  | nil => simpa using h0
  | cons b s ih =>
    cases b
    · have := plug hT h'.1 h'.2.1 h'.2.2 (plug hT h.1 h.2.1 h.2.2 ih)
      simpa using this
    · have := plug hT h.1 h.2.1 h.2.2 (plug hT h'.1 h'.2.1 h'.2.2 ih)
      simpa using this

def KK (m n : ℕ) : ℕ := Nat.rec 1 (fun _ k => m * k + 2) n
def Rm (R : List Rl) : ℕ := (R.map fun r => r.2.length).sum

lemma listPw {R R1 : List Rl} {S : ℕ} {W : List (List ℕ)} {K : ℕ} (hs : R1 ⊆ R)
    (H : ∀ (s : Sy) (x y w : List ℕ), (∀ t, s = Sum.inl t → [t] ∈ W) →
      (∀ t, Yi R [s] t → Yi R [Sum.inr S] (x ++ t ++ y)) → Yi R1 [s] w → Pw W K w) :
    ∀ (β : List Sy) (x y w : List ℕ), (∀ t, Sum.inl t ∈ β → [t] ∈ W) →
      (∀ t, Yi R β t → Yi R [Sum.inr S] (x ++ t ++ y)) → Yi R1 β w → Pw W (β.length * K) w := by
  intro β
  induction β with
  | nil => intro x y w _ _ h; cases h; exact Im_nil _
  | cons s β ih =>
    intro x y w hl hS h
    obtain ⟨a, b, rfl, ha, hb⟩ := Yi_split [s] (β := β) h
    have h1 := H s x (b ++ y) a (fun t ht => hl t (by simp [ht])) (fun t ht => by
      have := hS _ (Yi_app ht (Yi_mono hs hb))
      simpa using this) ha
    have h2 := ih (x ++ a) y b (fun t ht => hl t (by simp [ht])) (fun t ht => by
      have := hS _ (Yi_app (Yi_mono hs ha) ht)
      simpa using this) hb
    have := Pw_app h1 h2
    refine Pw_mono (le_of_eq ?_) this
    simp only [List.length_cons]; ring

lemma core {R : List Rl} {T S : ℕ} (hT : ∀ r ∈ R, ∀ t, Sum.inl t ∈ r.2 → t < T)
    (ws : List (List ℕ))
    (hb : ∀ w, Yi R [Sum.inr S] w → ∃ es : List ℕ, es.length = ws.length ∧
      w = (List.zipWith (fun u k => (List.replicate k u).flatten) ws es).flatten) (n : ℕ) :
    ∀ R1 : List Rl, R1 ⊆ R → R1.length ≤ n → ∀ (s : Sy) (x y w : List ℕ),
      (∀ t, s = Sum.inl t → [t] ∈ Wl T (NN R T + 1)) →
      (∀ t, Yi R [s] t → Yi R [Sum.inr S] (x ++ t ++ y)) → Yi R1 [s] w →
      Pw (Wl T (NN R T + 1)) (KK (Rm R) n) w := by
  have hone : ∀ n, 1 ≤ KK (Rm R) n := by
    intro n; cases n with
    | zero => exact le_rfl
    | succ n => change 1 ≤ Rm R * _ + 2; omega
  have term : ∀ (n : ℕ) (R1 : List Rl) (t : ℕ) (w : List ℕ), [t] ∈ Wl T (NN R T + 1) →
      Yi R1 [Sum.inl t] w → Pw (Wl T (NN R T + 1)) (KK (Rm R) n) w := by
    intro n R1 t w ht h
    have : w = [t] := by cases h with | tm _ _ w h => cases h; rfl
    subst this
    exact Pw_mono (hone n) (by simpa using Pw_one ht 1)
  induction n with
  | zero =>
    intro R1 _ hl s x y w ht _ h
    have : R1 = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
    subst this
    cases s with
    | inl t => exact term 0 _ t w (ht t rfl) h
    | inr A => obtain ⟨β, hr, _⟩ := Yi_one.mp h; simp at hr
  | succ n ih =>
    intro R1 hs hl s x y w ht hS h
    cases s with
    | inl t => exact term _ _ t w (ht t rfl) h
    | inr A =>
      rcases decomp A T h with h1 | ⟨β, u, v, w', hr, h1, rfl, h2⟩
      · obtain ⟨β, hr, _⟩ := Yi_one.mp h1
        have := (List.mem_filter.mp hr).2
        simp at this
      · have hlet := Yi_letters (· < T) (fun r hr => hT r (hs hr)) h (by simp)
        have hcx : Cx R T A u v := ⟨Yi_mono (fun r hr => by
          rcases List.mem_cons.mp hr with rfl | hr
          · simp
          · exact List.mem_cons_of_mem _ (hs hr)) h2, fun a ha => hlet a (by simp [ha]),
          fun a ha => hlet a (by simp [ha])⟩
        have h0 := Yi_mono hs h
        have hNN := NN_ge R T _ (hs hr)
        have hu : Pw (Wl T (NN R T + 1)) 1 u := by
          by_cases hu : u = []
          · subst hu; exact Im_nil _
          · have := List.length_pos_iff.mpr hu
            obtain ⟨z, v', hz, h3, h4⟩ := ctx_short R T 1 0 A u v hcx (by simp [hu])
            simp only [one_mul, zero_mul, add_zero] at h3 h4
            exact pow_in _ _ u z (by rintro rfl; simp at h3) (by simp only at hNN; omega) hz.2.1
              (commute hT ws hb hS h0 hcx hz).1
        have hv : Pw (Wl T (NN R T + 1)) 1 v := by
          by_cases hv : v = []
          · subst hv; exact Im_nil _
          · have := List.length_pos_iff.mpr hv
            obtain ⟨u', z, hz, h3, h4⟩ := ctx_short R T 0 1 A u v hcx (by simp [hv])
            simp only [one_mul, zero_mul, zero_add] at h3 h4
            exact pow_in _ _ v z (by rintro rfl; simp at h3) (by simp only at hNN; omega) hz.2.2
              (commute hT ws hb hS h0 hcx hz).2.symm
        have hlen : (R1.filter fun r => decide (r.1 ≠ A)).length ≤ n := by
          have : (R1.filter fun r => decide (r.1 ≠ A)).length < R1.length :=
            List.length_filter_lt_length_iff_exists.mpr ⟨_, hr, by simp⟩
          omega
        have hsub : (R1.filter fun r => decide (r.1 ≠ A)) ⊆ R := fun r hr =>
          hs (List.mem_filter.mp hr).1
        have hw := listPw (S := S) hsub (ih _ hsub hlen) β x y w' (fun t ht' => by
            refine (Wl_mem _ _ _).mpr ⟨by simp, by simp, ?_⟩
            intro a ha
            rw [List.mem_singleton.mp ha]
            exact hT _ (hs hr) t ht')
          (fun t ht => hS t (Yi_one.mpr ⟨β, hs hr, ht⟩)) h1
        have hβ : β.length ≤ Rm R := mem_le_sum _ _ (List.mem_map.mpr ⟨(A, β), hs hr, rfl⟩)
        have := Pw_app (Pw_app hu hw) hv
        refine Pw_mono ?_ this
        change _ ≤ Rm R * KK (Rm R) n + 2
        have := Nat.mul_le_mul_right (KK (Rm R) n) hβ
        omega
end Bound

section Aut
def ext {d : ℕ} (c : Fin d → ℕ) (k : ℕ) : ℕ := if h : k < d then c ⟨k, h⟩ else 0
def unitL (j : ℕ) : List ℕ := (List.range j).map (fun _ => 0) ++ [1]
def wj (ws : List (List ℕ)) (j : ℕ) : List ℕ := ws.getD j []
def QW (ws : List (List ℕ)) : List St := qa :: (List.range ws.length).flatMap fun j =>
  (List.range ((wj ws j).length + 1)).map fun k => ((wj ws j).drop k, j)
def EW (ws : List (List ℕ)) : List Ed := (List.range ws.length).flatMap fun j =>
  ((List.range (wj ws j).length).map fun k =>
    (((wj ws j).drop k, j), (wj ws j).getD k 0, ((wj ws j).drop (k + 1), j), [])) ++
  ((wj ws j).take 1).flatMap fun a => (List.range (j + 1)).map fun i =>
    (([], i), a, ((wj ws j).drop 1, j), unitL j)
lemma EW_mem (ws : List (List ℕ)) (e : Ed) : e ∈ EW ws ↔ ∃ j < ws.length,
    (∃ k < (wj ws j).length, e = (((wj ws j).drop k, j), (wj ws j).getD k 0,
      ((wj ws j).drop (k + 1), j), [])) ∨
    ∃ a t i, wj ws j = a :: t ∧ i ≤ j ∧ e = (([], i), a, (t, j), unitL j) := by
  simp only [EW, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_map]
  refine exists_congr fun j => and_congr_right fun _ => or_congr ?_ ?_
  · exact exists_congr fun k => and_congr_right fun _ => eq_comm
  · constructor
    · rintro ⟨a, ha, i, hi, rfl⟩
      cases h : wj ws j with
      | nil => rw [h] at ha; simp at ha
      | cons b t =>
        rw [h] at ha
        simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at ha
        subst ha
        exact ⟨a, t, i, rfl, by omega, rfl⟩
    · rintro ⟨a, t, i, h, hi, rfl⟩
      exact ⟨a, by simp [h], i, by omega, by simp [h]⟩
lemma QW_nil (ws : List (List ℕ)) (i : ℕ) (hi : i < ws.length) : (([], i) : St) ∈ QW ws :=
  List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i, by simpa using hi, List.mem_map.mpr
    ⟨(wj ws i).length, by simp, by simp⟩⟩)
lemma EW_cl (ws : List (List ℕ)) : ∀ e ∈ EW ws, e.1 ∈ QW ws ∧ e.2.2.1 ∈ QW ws := by
  intro e he
  obtain ⟨j, hj, ⟨k, hk, rfl⟩ | ⟨a, t, i, h, hi, rfl⟩⟩ := (EW_mem _ _).mp he
  · exact ⟨List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j, by simpa using hj, List.mem_map.mpr
      ⟨k, by simp; omega, rfl⟩⟩), List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j, by simpa using hj,
      List.mem_map.mpr ⟨k + 1, by simp; omega, rfl⟩⟩)⟩
  · exact ⟨QW_nil _ _ (by omega), List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j, by simpa using hj,
      List.mem_map.mpr ⟨1, by simp [h], by simp [h]⟩⟩)⟩

lemma wdf_congr (ws : List (List ℕ)) : ∀ f g : ℕ → ℕ, (∀ k < ws.length, f k = g k) →
    wdf ws f = wdf ws g := by
  induction ws with
  | nil => intros; rfl
  | cons w ws ih =>
    intro f g h
    rw [wdf, wdf, h 0 (by simp), ih _ _ fun k hk => h (k + 1) (by simpa using hk)]
lemma wdf_unit (ws : List (List ℕ)) : ∀ (j : ℕ) (f : ℕ → ℕ), j < ws.length → (∀ k < j, f k = 0) →
    wdf ws (fun k => (if k = j then 1 else 0) + f k) = wj ws j ++ wdf ws f := by
  induction ws with
  | nil => intro j f h; simp at h
  | cons w ws ih =>
    intro j f hj h0
    cases j with
    | zero =>
      simp only [wdf, wj, if_true]
      rw [List.replicate_add]
      simp
    | succ j =>
      have h1 := ih j (fun k => f (k + 1)) (by simpa using hj) fun k hk => h0 (k + 1) (by omega)
      have h2 := h0 0 (by omega)
      simp only [wdf, h2]
      simp only [Nat.add_right_cancel_iff, wj] at h1 ⊢
      rw [h1]; simp
lemma ext_unit {d : ℕ} (j : ℕ) (hj : j < d) (c : Fin d → ℕ) (k : ℕ) :
    ext (vd d (unitL j) + c) k = (if k = j then 1 else 0) + ext c k := by
  by_cases hk : k < d
  · simp only [ext, hk, dif_pos, Pi.add_apply]
    congr 1
    simp only [vd, unitL, List.getD_eq_getElem?_getD]
    rcases lt_trichotomy k j with h | h | h
    · rw [List.getElem?_append_left (by simpa using h)]
      simp [h, h.ne]
    · subst h
      rw [List.getElem?_append_right (by simp)]; simp
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp; omega
  · simp only [ext, hk, dif_neg, not_false_eq_true]
    have : k ≠ j := by omega
    simp [this]

lemma sem1 (ws : List (List ℕ)) {p q : St} {w : List ℕ} {c : Fin ws.length → ℕ}
    (h : Pa ws.length (EW ws) p w q c) : q.1 = [] →
    w = p.1 ++ wdf ws (ext c) ∧ ∀ k < p.2, ext c k = 0 := by
  have e0 : ∀ k, ext (0 : Fin ws.length → ℕ) k = 0 := by intro k; simp [ext]
  induction h with
  | nil p =>
    intro hq
    refine ⟨?_, fun k _ => e0 k⟩
    rw [hq, List.nil_append, wdf_congr ws _ (fun _ => 0) fun k _ => e0 k, wdf_zero]
  | cons e w q c he _ ih =>
    intro hq
    obtain ⟨h1, h2⟩ := ih hq
    obtain ⟨j, hj, ⟨k, hk, rfl⟩ | ⟨a, t, i, h, hi, rfl⟩⟩ := (EW_mem _ _).mp he
    · simp only [vd_nil, zero_add] at h1 h2 ⊢
      refine ⟨?_, h2⟩
      rw [List.drop_eq_getElem_cons hk, List.getD_eq_getElem _ _ hk, h1]
      rfl
    · simp only at h1 h2 ⊢
      refine ⟨?_, fun k hk => ?_⟩
      · rw [wdf_congr ws _ _ fun k _ => ext_unit j hj c k, wdf_unit ws j _ hj h2, h, h1]; rfl
      · rw [ext_unit j hj, h2 k (by omega), if_neg (by omega)]

lemma rd (ws : List (List ℕ)) (j : ℕ) (hj : j < ws.length) (n : ℕ) : ∀ k, k + n = (wj ws j).length →
    Pa ws.length (EW ws) ((wj ws j).drop k, j) ((wj ws j).drop k) ([], j) 0 := by
  induction n with
  | zero =>
    intro k hk
    have : (wj ws j).drop k = [] := List.drop_eq_nil_of_le (by omega)
    rw [this]; exact Pa.nil _
  | succ n ih =>
    intro k hk
    have hk' : k < (wj ws j).length := by omega
    have := Pa.cons (((wj ws j).drop k, j), (wj ws j).getD k 0, ((wj ws j).drop (k + 1), j), [])
      _ _ _ ((EW_mem _ _).mpr ⟨j, hj, Or.inl ⟨k, hk', rfl⟩⟩) (ih (k + 1) (by omega))
    simp only [vd_nil, add_zero] at this
    have e : (wj ws j).getD k 0 :: (wj ws j).drop (k + 1) = (wj ws j).drop k := by
      rw [List.drop_eq_getElem_cons hk', List.getD_eq_getElem _ _ hk']
    rw [e] at this
    exact this

lemma sem2 (ws : List (List ℕ)) (hne : ∀ w ∈ ws, w ≠ []) (n : ℕ) : ∀ (c : Fin ws.length → ℕ) (i : ℕ),
    ∑ k, c k = n → (∀ k < i, ext c k = 0) → ∃ q : St, (q = ([], i) ∨ ∃ j < ws.length, q = ([], j)) ∧
      Pa ws.length (EW ws) ([], i) (wdf ws (ext c)) q c := by
  have e0 : ∀ k, ext (0 : Fin ws.length → ℕ) k = 0 := by intro k; simp [ext]
  induction n with
  | zero =>
    intro c i hc _
    have : c = 0 := by
      funext k
      exact (Finset.sum_eq_zero_iff.mp hc) k (Finset.mem_univ _)
    subst this
    refine ⟨_, Or.inl rfl, ?_⟩
    rw [wdf_congr ws _ (fun _ => 0) fun k _ => e0 k, wdf_zero]
    exact Pa.nil _
  | succ n ih =>
    intro c i hc h0
    have hex : ∃ j, ext c j ≠ 0 := by
      by_contra hno
      push Not at hno
      have : c = 0 := by
        funext k
        have := hno k
        simpa [ext] using this
      subst this
      simp at hc
    classical
    obtain ⟨j, hj, hmin⟩ : ∃ j, ext c j ≠ 0 ∧ ∀ k < j, ext c k = 0 :=
      ⟨Nat.find hex, Nat.find_spec hex, fun k hk => not_not.mp (Nat.find_min hex hk)⟩
    have hjd : j < ws.length := by
      by_contra h; exact hj (by simp [ext, h])
    have hij : i ≤ j := by
      by_contra h; exact hj (h0 j (by omega))
    let c' : Fin ws.length → ℕ := fun k => c k - if k.val = j then 1 else 0
    have hcj : c ⟨j, hjd⟩ ≠ 0 := by simpa [ext, hjd] using hj
    have hcc : c = vd ws.length (unitL j) + c' := by
      funext k
      have h1 := ext_unit j hjd (0 : Fin ws.length → ℕ) k
      have h2 : vd ws.length (unitL j) k = if k.val = j then 1 else 0 := by
        simpa [ext] using h1
      simp only [Pi.add_apply, h2, c']
      split_ifs with h
      · have : k = ⟨j, hjd⟩ := Fin.ext h
        subst this; omega
      · omega
    have hsum : ∑ k, c' k = n := by
      have h1 : ∑ k, c k = ∑ k, vd ws.length (unitL j) k + ∑ k, c' k := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => congrFun hcc k
      have h2 : ∑ k, vd ws.length (unitL j) k = 1 := by
        have : ∀ k : Fin ws.length, vd ws.length (unitL j) k = if k = ⟨j, hjd⟩ then 1 else 0 := by
          intro k
          have h1 := ext_unit j hjd (0 : Fin ws.length → ℕ) k
          have h2 : vd ws.length (unitL j) k = if k.val = j then 1 else 0 := by
            simpa [ext] using h1
          rw [h2]
          simp [Fin.ext_iff]
        rw [Finset.sum_congr rfl fun k _ => this k]
        simp
      omega
    have hc'0 : ∀ k < j, ext c' k = 0 := by
      intro k hk
      have := hmin k hk
      by_cases hkd : k < ws.length
      · simp only [ext, hkd, dif_pos, c'] at this ⊢; omega
      · simp [ext, hkd]
    obtain ⟨q, hq, hP⟩ := ih c' j hsum hc'0
    refine ⟨q, Or.inr ?_, ?_⟩
    · rcases hq with rfl | hq
      · exact ⟨j, hjd, rfl⟩
      · exact hq
    · have hw : wdf ws (ext c) = wj ws j ++ wdf ws (ext c') := by
        rw [← wdf_unit ws j _ hjd hc'0]
        refine wdf_congr _ _ _ fun k _ => ?_
        rw [← ext_unit j hjd, ← hcc]
      have hwne : wj ws j ≠ [] := by
        rw [wj, List.getD_eq_getElem _ _ hjd]; exact hne _ (List.getElem_mem hjd)
      obtain ⟨a, t, hat⟩ := List.exists_cons_of_ne_nil hwne
      have h1 := rd ws j hjd _ 1 (Nat.add_sub_cancel' (List.length_pos_iff.mpr hwne))
      have h2 : (wj ws j).drop 1 = t := by simp [hat]
      rw [h2] at h1
      have h3 := Pa.cons (([], i), a, (t, j), unitL j) _ _ _ ((EW_mem _ _).mpr
        ⟨j, hjd, Or.inr ⟨a, t, i, hat, hij, rfl⟩⟩) (Pa_app h1 hP)
      rw [zero_add, ← hcc] at h3
      rw [hw, hat]
      exact h3

lemma wdf_ofFn (ws : List (List ℕ)) : ∀ (d : ℕ) (x : Fin d → ℕ), ws.length = d →
    (List.zipWith (fun u k => (List.replicate k u).flatten) ws (List.ofFn x)).flatten = wdf ws (ext x) := by
  induction ws with
  | nil => intro d x h; simp [wdf]
  | cons w ws ih =>
    intro d x h
    subst h
    have := ih ws.length (fun i => x i.succ) rfl
    have e : List.ofFn x = x ⟨0, by simp⟩ :: List.ofFn (fun i : Fin ws.length => x i.succ) :=
      List.ofFn_succ (n := ws.length) (f := x)
    rw [e]
    simp only [List.zipWith_cons_cons, List.flatten_cons, wdf]
    rw [this]
    congr 1
    refine wdf_congr _ _ _ fun k hk => ?_
    simp [ext, hk]
end Aut

section Final
def wsOf (R : List Rl) (T : ℕ) : List (List ℕ) :=
  (List.range (KK (Rm R) R.length)).flatMap fun _ => Wl T (NN R T + 1)
def K1F (T S : ℕ) (R : List Rl) : ℕ × List LA :=
  ((wsOf R T).length, (qa :: (List.range (wsOf R T).length).map fun j => ([], j)).flatMap fun q =>
    rep (RIs (QW (wsOf R T)) (EW (wsOf R T)) R) (qa, S, q))

lemma wsOf_ne (R : List Rl) (T : ℕ) : ∀ w ∈ wsOf R T, w ≠ [] := by
  intro w hw
  obtain ⟨_, _, h⟩ := List.mem_flatMap.mp hw
  exact ((Wl_mem _ _ _).mp h).1

lemma K1F_sem (T S : ℕ) (R : List Rl) (x : Fin (wsOf R T).length → ℕ) :
    x ∈ TL (wsOf R T).length (K1F T S R).2 ↔ Yi R [Sum.inr S] (wdf (wsOf R T) (ext x)) := by
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨q, hq, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨w, h1, h2⟩ := (trip _ _ _ R (EW_cl _) qa q (by simp [QW]) S x).mp ⟨a, ha, h⟩
    have hq1 : q.1 = [] := by
      rcases List.mem_cons.mp hq with rfl | hq
      · rfl
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq; rfl
    have := (sem1 _ h2 hq1).1
    simp only [qa, List.nil_append] at this
    rwa [this] at h1
  · intro h
    obtain ⟨q, hq, hP⟩ := sem2 _ (wsOf_ne R T) _ x 0 rfl (by simp)
    obtain ⟨a, ha, h⟩ := (trip _ _ _ R (EW_cl _) qa q (by simp [QW]) S x).mpr ⟨_, h, hP⟩
    refine ⟨a, List.mem_flatMap.mpr ⟨q, ?_, ha⟩, h⟩
    rcases hq with rfl | ⟨j, hj, rfl⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, by simpa using hj, rfl⟩)

lemma flatMap_const {α : Type} (W : List α) (k : ℕ) :
    ((List.range k).flatMap fun _ => W) = (List.replicate k W).flatten := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.flatMap_append, ih, List.replicate_add]; simp

lemma K1F_cover {R : List Rl} {T S : ℕ} (hT : ∀ r ∈ R, ∀ t, Sum.inl t ∈ r.2 → t < T)
    (ws : List (List ℕ))
    (hb : ∀ w, Yi R [Sum.inr S] w → ∃ es : List ℕ, es.length = ws.length ∧
      w = (List.zipWith (fun u k => (List.replicate k u).flatten) ws es).flatten)
    (w : List ℕ) (hw : Yi R [Sum.inr S] w) :
    ∃ x : Fin (wsOf R T).length → ℕ, w = wdf (wsOf R T) (ext x) := by
  obtain ⟨f, hf⟩ := core hT ws hb R.length R (List.Subset.refl _) le_rfl (Sum.inr S) [] [] w
    (by simp) (fun t ht => by simpa using ht) hw
  rw [← flatMap_const] at hf
  refine ⟨fun i => f i, hf.trans (wdf_congr _ _ _ fun k hk => ?_)⟩
  have hk : k < (wsOf R T).length := hk
  simp [ext, hk]
end Final
section Comp2
variable {α ν : Type} [Primcodable α] [Primcodable ν] [DecidableEq ν]
lemma pCount {l : α → List ν} {x : α → ν} (hl : Primrec l) (hx : Primrec x) :
    Primrec fun a => (l a).count (x a) := by
  refine (Primrec.list_length.comp (pFilter hl (p := fun a y => y == x a)
    (pEq Primrec.snd (hx.comp Primrec.fst)))).of_eq fun a => ?_
  rw [List.count, List.countP_eq_length_filter]
lemma pCnt {V l : α → List ν} (hV : Primrec V) (hl : Primrec l) :
    Primrec fun a => cnt (V a) (l a) :=
  Primrec.list_map hV (pCount (hl.comp Primrec.fst) Primrec.snd)
lemma pSing {β : Type} [Primcodable β] {x : α → β} (hx : Primrec x) : Primrec fun a => [x a] :=
  Primrec.list_cons.comp hx (Primrec.const [])
lemma pCol {V : α → List ν} {r : α → Ru ν} (hV : Primrec V) (hr : Primrec r) :
    Primrec fun a => col (V a) (r a) :=
  (Primrec.const 0).pair ((Primrec.list_append.comp (pCnt hV (Primrec.fst.comp (Primrec.snd.comp hr)))
    (Primrec.snd.comp (Primrec.snd.comp hr))).pair (pCnt hV (pSing (Primrec.fst.comp hr))))
lemma pBcol {V : α → List ν} {X : α → ν} {l : α → List (Ru ν)} (hV : Primrec V) (hX : Primrec X)
    (hl : Primrec l) : Primrec fun a => bcol (V a) (X a) (l a) :=
  Primrec.list_foldr (h := fun a (x : Ru ν × C) => addC (col (V a) x.1) x.2) hl
    ((Primrec.const 1).pair ((pCnt hV (pSing hX)).pair (Primrec.const [])))
    (pAddC.comp (pCol (hV.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))
lemma pVV {X : α → ν} {l : α → List (Ru ν)} (hX : Primrec X) (hl : Primrec l) :
    Primrec fun a => VV (X a) (l a) :=
  Primrec.list_cons.comp hX (Primrec.list_flatMap hl (Primrec.list_cons.comp
    (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
lemma pGens {X : α → ν} {l : α → List (Ru ν)} (hX : Primrec X) (hl : Primrec l) :
    Primrec fun a => gens (X a) (l a) :=
  pSolve.comp (Primrec.list_cons.comp (pBcol (pVV hX hl) hX hl)
    (Primrec.list_map hl (pCol ((pVV hX hl).comp Primrec.fst) Primrec.snd)))
    (Primrec.list_length.comp (pVV hX hl))
lemma pRepl {X : α → ν} {l : α → List (Ru ν)} (hX : Primrec X) (hl : Primrec l) :
    Primrec fun a => repl (X a) (l a) := by
  have hg := pGens hX hl
  have hn := Primrec.list_length.comp (pVV hX hl)
  refine Primrec.list_map (pFilter hg (pEq (Primrec.fst.comp Primrec.snd) (Primrec.const 1))) ?_
  refine Primrec.pair (Primrec.list_drop.comp (hn.comp Primrec.fst)
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))) ?_
  refine Primrec.list_map (pFilter (hg.comp Primrec.fst)
    (pEq (Primrec.fst.comp Primrec.snd) (Primrec.const 0))) ?_
  exact Primrec.list_drop.comp (hn.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
omit [DecidableEq ν] in
lemma pLists : Primrec₂ (lists : List (Ru ν) → ℕ → List (List (Ru ν))) := by
  refine Primrec.nat_rec (f := fun _ : List (Ru ν) => ([[]] : List (List (Ru ν))))
    (g := fun RI (p : ℕ × List (List (Ru ν))) => [] :: p.2.flatMap fun l => RI.map fun r => r :: l)
    (Primrec.const _) ?_
  refine Primrec.list_cons.comp (Primrec.const []) ?_
  refine Primrec.list_flatMap (Primrec.snd.comp Primrec.snd) ?_
  refine Primrec.list_map (Primrec.fst.comp Primrec.fst) ?_
  exact Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)
lemma pConnB {av : α → List ν} {l : α → List (Ru ν)} (hv : Primrec av) (hl : Primrec l) :
    Primrec fun a => connB (av a) (l a) := by
  refine Primrec.snd.comp (Primrec.list_foldl
    (h := fun _ (x : (List ν × Bool) × Ru ν) =>
      (x.2.2.1 ++ x.1.1, x.1.2 && x.1.1.any fun y => decide (y = x.2.1))) hl
    (hv.pair (Primrec.const true)) ?_)
  have h1 := Primrec.fst.comp (Primrec.fst.comp (Primrec.snd (α := α) (β := (List ν × Bool) × Ru ν)))
  have h2 := Primrec.snd.comp (Primrec.fst.comp (Primrec.snd (α := α) (β := (List ν × Bool) × Ru ν)))
  have h3 := Primrec.snd.comp (Primrec.snd (α := α) (β := (List ν × Bool) × Ru ν))
  exact (Primrec.list_append.comp (Primrec.fst.comp (Primrec.snd.comp h3)) h1).pair
    (Primrec.and.comp h2 (pAny h1 (pEq Primrec.snd (Primrec.fst.comp (h3.comp Primrec.fst)))))
lemma pRep {RI : α → List (Ru ν)} {X : α → ν} (hR : Primrec RI) (hX : Primrec X) :
    Primrec fun a => rep (RI a) (X a) :=
  Primrec.list_flatMap (pFilter (pLists.comp hR (Primrec.list_length.comp hR))
    (pConnB (pSing (hX.comp Primrec.fst)) Primrec.snd)) (pRepl (hX.comp Primrec.fst) Primrec.snd)

lemma pExs {Qs : α → List St} {E : α → List Ed} {s : α → Sy} {acc : α → List Xi} (hQ : Primrec Qs)
    (hE : Primrec E) (hs : Primrec s) (ha : Primrec acc) :
    Primrec fun a => exs (Qs a) (E a) (s a) (acc a) := by
  refine Primrec.sumCasesOn (g := fun a t => (E a).flatMap fun e =>
      ((acc a).filter fun x => decide (e.2.1 = t) && decide (x.1 = e.2.2.1)).map
      fun x => (e.1, x.2.1, x.2.2.1, addL e.2.2.2 x.2.2.2))
    (h := fun a B => (Qs a).flatMap fun p => (acc a).map fun x =>
      (p, x.2.1, (p, B, x.1) :: x.2.2.1, x.2.2.2)) hs ?_ ?_
  · refine Primrec.list_flatMap (hE.comp Primrec.fst) ?_
    refine Primrec.list_map (pFilter (ha.comp (Primrec.fst.comp Primrec.fst)) ?_) ?_
    · have he := Primrec.snd.comp (Primrec.fst (α := (α × ℕ) × Ed) (β := Xi))
      exact Primrec.and.comp (pEq (Primrec.fst.comp (Primrec.snd.comp he))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        (pEq (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp he))))
    · have he := Primrec.snd.comp (Primrec.fst (α := (α × ℕ) × Ed) (β := Xi))
      have hx := Primrec.snd.comp (Primrec.snd (α := (α × ℕ) × Ed) (β := Xi))
      exact (Primrec.fst.comp he).pair ((Primrec.fst.comp hx).pair
        ((Primrec.fst.comp (Primrec.snd.comp hx)).pair
          (pAddL (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp he)))
            (Primrec.snd.comp (Primrec.snd.comp hx)))))
  · refine Primrec.list_flatMap (hQ.comp Primrec.fst) ?_
    refine Primrec.list_map (ha.comp (Primrec.fst.comp Primrec.fst)) ?_
    have hp := Primrec.snd.comp (Primrec.fst (α := (α × ℕ) × St) (β := Xi))
    have hB := Primrec.snd.comp (Primrec.fst.comp (Primrec.fst (α := (α × ℕ) × St) (β := Xi)))
    have hx0 := Primrec.fst.comp (Primrec.snd (α := (α × ℕ) × St) (β := Xi))
    have hx := Primrec.snd.comp (Primrec.snd (α := (α × ℕ) × St) (β := Xi))
    exact hp.pair ((Primrec.fst.comp hx).pair ((Primrec.list_cons.comp (hp.pair (hB.pair hx0))
      (Primrec.fst.comp (Primrec.snd.comp hx))).pair (Primrec.snd.comp (Primrec.snd.comp hx))))
lemma pExl {Qs : α → List St} {E : α → List Ed} {s : α → List Sy} (hQ : Primrec Qs)
    (hE : Primrec E) (hs : Primrec s) : Primrec fun a => exl (Qs a) (E a) (s a) :=
  Primrec.list_foldr (h := fun a (x : Sy × List Xi) => exs (Qs a) (E a) x.1 x.2) hs
    (Primrec.list_map hQ (Primrec.snd.pair (Primrec.snd.pair (Primrec.const ([], [])))))
    (pExs (hQ.comp Primrec.fst) (hE.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd))
lemma pRIs {Qs : α → List St} {E : α → List Ed} {R : α → List Rl} (hQ : Primrec Qs)
    (hE : Primrec E) (hR : Primrec R) : Primrec fun a => RIs (Qs a) (E a) (R a) := by
  refine Primrec.list_flatMap hR (Primrec.list_map (pExl (hQ.comp Primrec.fst) (hE.comp Primrec.fst)
    (Primrec.snd.comp Primrec.snd)) ?_)
  have hr := Primrec.snd.comp (Primrec.fst (α := α × Rl) (β := Xi))
  have hx0 := Primrec.fst.comp (Primrec.snd (α := α × Rl) (β := Xi))
  have hx := Primrec.snd.comp (Primrec.snd (α := α × Rl) (β := Xi))
  exact (hx0.pair ((Primrec.fst.comp hr).pair (Primrec.fst.comp hx))).pair (Primrec.snd.comp hx)

lemma pEH {T : α → ℕ} (x y : ℕ) (hT : Primrec T) : Primrec fun a => EH (T a) x y := by
  refine Primrec.list_append.comp (Primrec.list_flatMap (Primrec.list_range.comp hT) ?_) ?_
  · exact Primrec.list_cons.comp ((Primrec.const qa).pair (Primrec.snd.pair (Primrec.const (qa, [x]))))
      (pSing ((Primrec.const qb).pair (Primrec.snd.pair (Primrec.const (qb, [y])))))
  · exact pSing ((Primrec.const qa).pair (hT.pair (Primrec.const (qb, []))))
lemma pCtxR {R : α → List Rl} {T A : α → ℕ} (x y : ℕ) (hR : Primrec R) (hT : Primrec T)
    (hA : Primrec A) : Primrec fun a => ctxR (R a) (T a) x y (A a) :=
  pRep (pRIs (Primrec.const QH) (pEH x y hT) (Primrec.list_cons.comp
    (hA.pair (pSing (Primrec.sumInl.comp hT))) hR))
    ((Primrec.const qa).pair (hA.pair (Primrec.const qb)))
lemma pBnd : Primrec bnd := pSum.comp (Primrec.list_map Primrec.id (pBeta.comp Primrec.snd))
lemma pNN {R : α → List Rl} {T : α → ℕ} (hR : Primrec R) (hT : Primrec T) :
    Primrec fun a => NN (R a) (T a) := by
  refine pSum.comp (Primrec.list_map hR ?_)
  have hA := Primrec.fst.comp (Primrec.snd (α := α) (β := Rl))
  exact Primrec.nat_add.comp
    (pBnd.comp (pCtxR 1 0 (hR.comp Primrec.fst) (hT.comp Primrec.fst) hA))
    (pBnd.comp (pCtxR 0 1 (hR.comp Primrec.fst) (hT.comp Primrec.fst) hA))
lemma pWl {T N : α → ℕ} (hT : Primrec T) (hN : Primrec N) : Primrec fun a => Wl (T a) (N a) :=
  Primrec.list_flatMap (Primrec.list_range.comp hN)
    (pBox (Primrec.succ.comp Primrec.snd) (hT.comp Primrec.fst))
lemma pKK {m n : α → ℕ} (hm : Primrec m) (hn : Primrec n) : Primrec fun a => KK (m a) (n a) := by
  have h : Primrec₂ KK := by
    refine Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun m (p : ℕ × ℕ) => m * p.2 + 2)
      (Primrec.const _) ?_
    exact Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
      (Primrec.const 2)
  exact h.comp hm hn
lemma pRm {R : α → List Rl} (hR : Primrec R) : Primrec fun a => Rm (R a) :=
  pSum.comp (Primrec.list_map hR (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)))
lemma pWs {R : α → List Rl} {T : α → ℕ} (hR : Primrec R) (hT : Primrec T) :
    Primrec fun a => wsOf (R a) (T a) :=
  Primrec.list_flatMap (Primrec.list_range.comp (pKK (pRm hR) (Primrec.list_length.comp hR)))
    ((pWl hT (Primrec.succ.comp (pNN hR hT))).comp Primrec.fst)
lemma pWj {ws : α → List (List ℕ)} {j : α → ℕ} (hw : Primrec ws) (hj : Primrec j) :
    Primrec fun a => wj (ws a) (j a) := (Primrec.list_getD []).comp hw hj
lemma pQW {ws : α → List (List ℕ)} (hw : Primrec ws) : Primrec fun a => QW (ws a) := by
  refine Primrec.list_cons.comp (Primrec.const qa) (Primrec.list_flatMap (Primrec.list_range.comp
    (Primrec.list_length.comp hw)) ?_)
  have h1 := pWj (hw.comp Primrec.fst) (Primrec.snd (α := α) (β := ℕ))
  refine Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp h1))) ?_
  exact (Primrec.list_drop.comp Primrec.snd (h1.comp Primrec.fst)).pair
    (Primrec.snd.comp Primrec.fst)
lemma pUnitL : Primrec unitL :=
  Primrec.list_append.comp (Primrec.list_map Primrec.list_range (Primrec.const 0)) (Primrec.const [1])
lemma pEW {ws : α → List (List ℕ)} (hw : Primrec ws) : Primrec fun a => EW (ws a) := by
  refine Primrec.list_flatMap (Primrec.list_range.comp (Primrec.list_length.comp hw)) ?_
  have h1 := pWj (hw.comp Primrec.fst) (Primrec.snd (α := α) (β := ℕ))
  refine Primrec.list_append.comp ?_ ?_
  · refine Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp h1)) ?_
    have h2 := h1.comp (Primrec.fst (α := α × ℕ) (β := ℕ))
    have hj := Primrec.snd.comp (Primrec.fst (α := α × ℕ) (β := ℕ))
    exact ((Primrec.list_drop.comp Primrec.snd h2).pair hj).pair ((pGet h2 Primrec.snd).pair
      (((Primrec.list_drop.comp (Primrec.succ.comp Primrec.snd) h2).pair hj).pair (Primrec.const [])))
  · refine Primrec.list_flatMap (Primrec.list_take.comp (Primrec.const 1) h1) ?_
    have hj := Primrec.snd.comp (Primrec.fst (α := α × ℕ) (β := ℕ))
    refine Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp hj)) ?_
    have h2 := h1.comp (Primrec.fst.comp (Primrec.fst (α := (α × ℕ) × ℕ) (β := ℕ)))
    have hj2 := hj.comp (Primrec.fst (α := (α × ℕ) × ℕ) (β := ℕ))
    exact ((Primrec.const []).pair Primrec.snd).pair ((Primrec.snd.comp Primrec.fst).pair
      (((Primrec.list_drop.comp (Primrec.const 1) h2).pair hj2).pair (pUnitL.comp hj2)))
lemma pK1F {T S : α → ℕ} {R : α → List Rl} (hT : Primrec T) (hS : Primrec S) (hR : Primrec R) :
    Primrec fun a => K1F (T a) (S a) (R a) := by
  have hw := pWs hR hT
  have hl := Primrec.list_length.comp hw
  refine hl.pair (Primrec.list_flatMap (Primrec.list_cons.comp (Primrec.const qa)
    (Primrec.list_map (Primrec.list_range.comp hl) ((Primrec.const []).pair Primrec.snd))) ?_)
  exact pRep ((pRIs (pQW hw) (pEW hw) hR).comp Primrec.fst)
    ((Primrec.const qa).pair ((hS.comp Primrec.fst).pair Primrec.snd))
end Comp2
section Assemble
open OMA.S_bounded_cfl_inherent_ambiguity_decidable
lemma ld_ctx {R : List Rl} {ds : List ℕ} {a b : List Sy} (h : IsLeftmostDeriv R ds a b) :
    ∀ (pre : List ℕ) (post : List Sy), IsLeftmostDeriv R ds (pre.map Sum.inl ++ a ++ post)
      (pre.map Sum.inl ++ b ++ post) := by
  induction h with
  | nil u => intro pre post; exact IsLeftmostDeriv.nil _
  | cons i ds u v z hs _ ih =>
    intro pre post
    refine IsLeftmostDeriv.cons i ds _ _ _ ?_ (ih pre post)
    cases hs with
    | apply p _ hr rest =>
      have := LeftmostStep.apply (rules := R) (pre ++ p) i hr (rest ++ post)
      simpa using this
lemma ld_trans {R : List Rl} {ds ds' : List ℕ} {a b c : List Sy} (h : IsLeftmostDeriv R ds a b)
    (h' : IsLeftmostDeriv R ds' b c) : IsLeftmostDeriv R (ds ++ ds') a c := by
  induction h with
  | nil => exact h'
  | cons i ds u v z hs _ ih => exact IsLeftmostDeriv.cons i _ _ _ _ hs (ih h')
lemma Yi_ld {R : List Rl} {α : List Sy} {w : List ℕ} (h : Yi R α w) :
    ∃ ds, IsLeftmostDeriv R ds α (w.map Sum.inl) := by
  induction h with
  | nil => exact ⟨[], IsLeftmostDeriv.nil _⟩
  | tm a α w _ ih =>
    obtain ⟨ds, h⟩ := ih
    exact ⟨ds, by simpa using ld_ctx h [a] []⟩
  | nt A β α u w hr _ _ ih1 ih2 =>
    obtain ⟨ds, h1⟩ := ih1
    obtain ⟨ds', h2⟩ := ih2
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hr
    have hs := LeftmostStep.apply (rules := R) [] i hi α
    rw [he] at hs
    refine ⟨i :: (ds ++ ds'), IsLeftmostDeriv.cons i _ _ _ _ hs (ld_trans (ld_ctx h1 [] α) ?_)⟩
    simpa using ld_ctx h2 u []
lemma ld_Yi {R : List Rl} {ds : List ℕ} {a b : List Sy} (h : IsLeftmostDeriv R ds a b) :
    ∀ w : List ℕ, b = w.map Sum.inl → Yi R a w := by
  induction h with
  | nil u => rintro w rfl; exact Yi_term R w
  | cons i ds u v z hs _ ih =>
    intro w hw
    have := ih w hw
    cases hs with
    | apply p _ hr rest =>
      rw [List.append_assoc] at this
      obtain ⟨u1, u2, rfl, h1, h2⟩ := Yi_split _ this
      obtain ⟨u3, u4, rfl, h3, h4⟩ := Yi_split _ h2
      exact Yi_app h1 (Yi.nt _ _ _ _ _ (List.getElem_mem hr) h3 h4)
lemma lang_iff (G : EncCFG) (w : List ℕ) :
    w ∈ language G ↔ Yi G.2.2.2 [Sum.inr G.2.2.1] w :=
  ⟨fun ⟨_, h⟩ => ld_Yi h w rfl, fun h => Yi_ld h⟩

lemma sections' : ∃ E : (ℕ × List LA) → List (ℕ × List ℕ × List LA), Computable E ∧
    ∀ q, ∀ S : Set (Fin q.1 → ℕ), S = TL q.1 q.2 →
    (∃ m : ℕ, 0 < m ∧ ∀ r : Fin q.1 → ℕ, (∀ j, r j < m) →
      ∃ R ∈ E q, {x : Fin q.1 → ℕ | m • x + r ∈ S} = TL q.1 R.2.2) ∧
    (∀ R ∈ E q, 0 < R.1 ∧ (∀ j, vd q.1 R.2.1 j ≤ R.1) ∧
      ∃ w z : Fin q.1 → ℕ, ∀ D : ℕ, 0 < D → ∃ n : ℕ, 0 < n ∧ D ∣ n ∧
        ∀ x : Fin q.1 → ℕ, x ∈ TL q.1 R.2.2 ↔
          ∃ y ∈ S, n • (R.1 • x + vd q.1 R.2.1) + w = y + z) := by
  obtain ⟨f, hf, h⟩ := search chk pChk complete
  refine ⟨fun q => out q (f q), pOut.to_comp.comp Computable.id hf, ?_⟩
  rintro q S rfl
  exact sound q (f q) (h q)
end Assemble
end OMA.P_bounded_cfl_inherent_ambiguity_decidable_R1_H2

open OMA.S_bounded_cfl_inherent_ambiguity_decidable OMA.P_bounded_cfl_inherent_ambiguity_decidable_R1_H2 in
theorem OMA.solution : OMA.R_bounded_cfl_inherent_ambiguity_decidable_R1.H2 := by
  obtain ⟨E, hE, hs⟩ := sections'
  have hp : Primrec fun G : EncCFG => K1F G.1 G.2.2.1 G.2.2.2 :=
    pK1F Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  refine ⟨fun G => ((K1F G.1 G.2.2.1 G.2.2.2).1, E (K1F G.1 G.2.2.1 G.2.2.2)),
    (Computable.fst.comp hp.to_comp).pair (hE.comp hp.to_comp), ?_⟩
  intro G hG hL
  have hT : ∀ r ∈ G.2.2.2, ∀ t, Sum.inl t ∈ r.2 → t < G.1 := by
    intro r hr t ht
    exact (hG.2.2 r hr).2 _ ht
  obtain ⟨ws0, hb⟩ := hL
  have hb' : ∀ w, Yi G.2.2.2 [Sum.inr G.2.2.1] w → ∃ es : List ℕ, es.length = ws0.length ∧
      w = (List.zipWith (fun u k => (List.replicate k u).flatten) ws0 es).flatten :=
    fun w hw => hb w ((lang_iff G w).mpr hw)
  have hw : ∀ x : Fin (wsOf G.2.2.2 G.1).length → ℕ,
      (List.zipWith (fun u k => (List.replicate k u).flatten) (wsOf G.2.2.2 G.1) (List.ofFn x)).flatten =
      wdf (wsOf G.2.2.2 G.1) (ext x) := fun x => wdf_ofFn _ _ x rfl
  refine ⟨wsOf G.2.2.2 G.1, rfl, ?_, ?_⟩
  · intro w hw'
    obtain ⟨x, hx⟩ := K1F_cover hT ws0 hb' w ((lang_iff G w).mp hw')
    exact ⟨x, hx.trans (hw x).symm⟩
  · have h := hs (K1F G.1 G.2.2.1 G.2.2.2) {x | (List.zipWith (fun u k => (List.replicate k u).flatten)
      (wsOf G.2.2.2 G.1) (List.ofFn x)).flatten ∈ language G} (by
        ext x
        rw [Set.mem_ofPred_eq, lang_iff]
        have h1 := hw x
        refine Iff.trans ?_ (K1F_sem _ _ _ x).symm
        exact iff_of_eq (congrArg _ h1))
    simp only [TL_eq]
    exact h
