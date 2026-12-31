import OMAReductions.R_arxiv_2509_02841_c2_R2_H2_R1

-- Credit: @Aranduil
-- Source: https://arxiv.org/abs/2509.02841v3
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/420737
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/420773 (via LTS Wiki)

/-!
A contraction test for the first obstruction inequality.

Keep the original ordering e. A monotone map g assigns vertices to
sites, each of which is a clique of true twins. Within a site only
increasing colours are counted. The initial map has singleton sites.

H1 is local and independent of the change of basis. Two consecutive
occupied sites with at most one distinguishing vertex can be merged
at either endpoint. The old histogram is a sum of new histograms,
and the same sum majorizes the matched subhistogram. The copies
encode inversion shifts. A merge of equal neighbourhoods just
records a shuffle.

H2 is needed only for configurations in which every pair of consecutive
sites has at least two distinguishing vertices. It counts only the
increasing order in every true twin class.

The proof below works simultaneously on all profiles. It adds
nonnegative coordinates along the contractions, then identifies the
larger coordinates with the given f by triangularity. It needs no
prior sign information for the given f beyond its natural codomain.
-/

namespace OMA.R_arxiv_2509_02841_c2_R2_H2_R1_H2_R1
open OMA.S_arxiv_2509_02841_c2 Finset
open scoped Classical
def H1 : Prop :=
  ∀ (n : ℕ) (I : Finset (Fin n)), Set.OrdConnected (I : Set (Fin n)) →
  ∀ (V : Type) [Fintype V] (e : V ↪ Fin n) (a : Fin n → ℝ), Monotone a →
  let G := V → Fin n
  let N := fun (g : G) x y => ¬ a (g x) + 1 < a (g y) ∧ ¬ a (g y) + 1 < a (g x)
  let A := fun (g : G) => ∀ x y, e x < e y → g x ≤ g y
  let L := fun (g : G) x y => g x < g y ∧
    (∀ v, g v ≤ g x ∨ g y ≤ g v) ∧ (univ.filter fun v => N g x v ≠ N g y v).card ≤ 1
  let S := fun (g : G) (k : ℕ) => univ.filter fun c : V → Fin n =>
    (∀ x, c x ∈ I) ∧ (∀ x y, x ≠ y ∧ N g x y → c x ≠ c y) ∧
    (∀ x y, e x < e y → g x = g y → c x < c y) ∧
    (∑ x, ∑ y, if e x < e y ∧ (x ≠ y ∧ N g x y) ∧ c y < c x then 1 else 0) = k
  let M := fun (g : G) (c : V → Fin n) => ∀ i ∈ I, ∀ j ∈ I, i.val + 1 = j.val →
    ∃ f : {x // c x = j} ↪ {x // c x = i}, ∀ x, x.val ≠ (f x).val ∧ N g x.val (f x).val
  let P := Fin n →₀ ℕ
  let C := fun c : V → Fin n => ∑ x, Finsupp.single (c x) (1 : ℕ)
  ∀ g : G, A g → ∀ x y, L g x y → ∀ k : ℕ,
  ∃ (m : ℕ) (b : Fin m → Fin n) (t : Fin m → ℕ),
  (∀ j, b j = g x ∨ b j = g y) ∧
  let u := fun j v => if g v = g x ∨ g v = g y then b j else g v
  ∀ d : P,
  ((S g k).filter fun c => C c = d).card =
    ∑ j, ((S (u j) (t j)).filter fun c => C c = d).card ∧
  ((S g k).filter fun c => C c = d ∧ M g c).card ≤
    ∑ j, ((S (u j) (t j)).filter fun c => C c = d ∧ M (u j) c).card

def H2 : Prop :=
  ∀ (n : ℕ) (I : Finset (Fin n)), Set.OrdConnected (I : Set (Fin n)) →
  ∀ (V : Type) [Fintype V] (e : V ↪ Fin n) (a : Fin n → ℝ), Monotone a →
  let G := V → Fin n
  let N := fun (g : G) x y => ¬ a (g x) + 1 < a (g y) ∧ ¬ a (g y) + 1 < a (g x)
  let A := fun (g : G) => ∀ x y, e x < e y → g x ≤ g y
  let L := fun (g : G) x y => g x < g y ∧
    (∀ v, g v ≤ g x ∨ g y ≤ g v) ∧ (univ.filter fun v => N g x v ≠ N g y v).card ≤ 1
  let S := fun (g : G) (k : ℕ) => univ.filter fun c : V → Fin n =>
    (∀ x, c x ∈ I) ∧ (∀ x y, x ≠ y ∧ N g x y → c x ≠ c y) ∧
    (∀ x y, e x < e y → g x = g y → c x < c y) ∧
    (∑ x, ∑ y, if e x < e y ∧ (x ≠ y ∧ N g x y) ∧ c y < c x then 1 else 0) = k
  let M := fun (g : G) (c : V → Fin n) => ∀ i ∈ I, ∀ j ∈ I, i.val + 1 = j.val →
    ∃ f : {x // c x = j} ↪ {x // c x = i}, ∀ x, x.val ≠ (f x).val ∧ N g x.val (f x).val
  let P := Fin n →₀ ℕ
  let C := fun c : V → Fin n => ∑ x, Finsupp.single (c x) (1 : ℕ)
  let D := fun z : P =>
    (∀ i ∉ I, z i = 0) ∧ AntitoneOn z (I : Set (Fin n)) ∧ (∑ i ∈ I, z i) = Fintype.card V
  let R := fun z : P => univ.filter fun f : Fin n → Finset (Fin n) =>
    ∀ r, f r ⊆ I ∧ (f r).card = (I.filter fun i => r.val < z i).card
  let B := fun y z => ((R z).filter fun f =>
    (∑ r, ∑ i ∈ f r, Finsupp.single i (1 : ℕ)) = y).card
  ∀ g : G, A g → (∀ x y, ¬ L g x y) → ∀ k : ℕ,
  ∀ F : Finset P, (∀ z, z ∈ F ↔ D z) →
  ∃ h : P → ℕ, ∀ d ∈ F,
  ((S g k).filter fun c => C c = d).card = ∑ z ∈ F, B d z * h z ∧
  ((S g k).filter fun c => C c = d ∧ M g c).card ≤ h d

-- Triangularity is proved on the indicated finite set, without symmetry
-- assumptions on the comparison histograms.
lemma triangular {n : ℕ} (I : Finset (Fin n)) (s : ℕ) (hs : s ≤ n)
    (y z : Fin n →₀ ℕ) (hz : (∀ i ∉ I, z i = 0) ∧ AntitoneOn z (I : Set (Fin n)) ∧
      (∑ i ∈ I, z i) = s) :
    let R := fun r : Fin n => I.filter fun i => r.val < z i
    let T := fun f : Fin n → Finset (Fin n) => ∑ r, ∑ i ∈ f r, Finsupp.single i (1 : ℕ)
    let L := fun j : Fin n => I.filter (· ≤ j)
    let score := fun d : Fin n →₀ ℕ => ∑ j ∈ I, ∑ i ∈ L j, d i
    score z ≤ score y →
    ((univ.filter fun f : Fin n → Finset (Fin n) =>
      ∀ r, f r ⊆ I ∧ (f r).card = (R r).card).filter fun f => T f = y).card =
      if z = y then 1 else 0 := by
  intro R T L score hle
  have ht : T R = z := by
    ext i
    change (∑ r, ∑ j ∈ R r, Finsupp.single j (1 : ℕ)) i = z i
    simp only [Finsupp.finsetSum_apply,Finsupp.single_apply,sum_ite_eq',← card_filter]
    by_cases hi : i ∈ I
    · have hzi : z i ≤ n := by
        apply le_trans _ hs
        rw [← hz.2.2]
        exact single_le_sum (f := fun j => z j) (fun _ _ => Nat.zero_le _) hi
      simpa only [R,mem_filter,hi,true_and] using
        OMA.R_arxiv_2509_02841_c2_R2.initial_card n (z i) hzi
    simp [R,hi,hz.1 i hi]
  have pre (f : Fin n → Finset (Fin n)) (j : Fin n) :
      (∑ i ∈ L j, T f i) = ∑ r, (f r ∩ L j).card := by
    simp only [T,Finsupp.finsetSum_apply]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_comm]
    simp only [Finsupp.single_apply,sum_ite_eq]
    rw [← card_filter]
    congr 1
  have ini (j : Fin n) (r : Fin n) (hj : j ∈ R r) : L j ⊆ R r := by
    intro i hi
    obtain ⟨ji,hj⟩ := mem_filter.mp hj
    obtain ⟨ii,hi⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨ii,hj.trans_le (hz.2.1 ii ji hi)⟩
  have uniq (f : Fin n → Finset (Fin n))
      (hf : ∀ r, f r ⊆ I ∧ (f r).card = (R r).card) (fy : T f = y) : f = R := by
    have le (j) (hj : j ∈ I) (r) : (f r ∩ L j).card ≤ (R r ∩ L j).card := by
      by_cases h : j ∈ R r
      · rw [inter_eq_right.mpr (ini j r h)]
        exact card_le_card inter_subset_right
      have sub : R r ⊆ L j := by
        intro i hi
        obtain ⟨ii,hi⟩ := mem_filter.mp hi
        refine mem_filter.mpr ⟨ii,le_of_not_gt fun hji => h ?_⟩
        exact mem_filter.mpr ⟨hj,hi.trans_le (hz.2.1 hj ii hji.le)⟩
      rw [inter_eq_left.mpr sub,← (hf r).2]
      exact card_le_card inter_subset_left
    by_contra hn
    obtain ⟨r,hr⟩ := Function.ne_iff.mp hn
    have nsub : ¬ R r ⊆ f r := fun h =>
      hr (eq_of_subset_of_card_le h (hf r).2.le).symm
    obtain ⟨j,hj,hjf⟩ := not_subset.mp nsub
    have lt : score (T f) < score (T R) := by
      unfold score
      simp only [pre]
      refine sum_lt_sum (fun i hi => sum_le_sum fun u _ => le i hi u)
        ⟨j,(mem_filter.mp hj).1,sum_lt_sum (fun u _ => le j (mem_filter.mp hj).1 u)
        ⟨r,mem_univ _,?_⟩⟩
      rw [inter_eq_right.mpr (ini j r hj)]
      exact card_lt_card ((ssubset_iff_of_subset inter_subset_right).mpr
        ⟨j,mem_filter.mpr ⟨(mem_filter.mp hj).1,le_rfl⟩,fun h => hjf (mem_inter.mp h).1⟩)
    rw [fy,ht] at lt
    exact hle.not_gt lt
  have he : ((univ.filter fun f : Fin n → Finset (Fin n) =>
      ∀ r, f r ⊆ I ∧ (f r).card = (R r).card).filter fun f => T f = y) =
      ({R} : Finset _).filter fun f => T f = y := by
    ext f
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨fun h => ⟨uniq f h.1 h.2,h.2⟩,
      fun h => ⟨h.1.symm ▸ (show ∀ r, R r ⊆ I ∧ (R r).card = (R r).card from
        fun r => ⟨filter_subset _ _,rfl⟩),h.2⟩⟩
  rw [he,filter_singleton,ht]
  split <;> simp

-- Compare the coordinates on an upper segment. A disagreement of largest
-- score cannot be cancelled by any other summand in its own row.
lemma obstruction {P : Type} [DecidableEq P] (F D : Finset P) (r : P → ℕ)
    (B : P → P → ℕ) (H : P → ℕ) (d : P) (hd : d ∈ F)
    (up : ∀ z, z ∈ D ↔ z ∈ F ∧ r d < r z)
    (tri : ∀ i, ∀ j ∈ F, r j ≤ r i → B i j = if j = i then 1 else 0)
    (u f : P → ℕ)
    (hu : ∀ i ∈ F, H i = ∑ j ∈ F, B i j * u j)
    (hf : ∀ i ∈ D, H i = ∑ j ∈ D, B i j * f j) :
    (∑ j ∈ D, B d j * f j) + u d = H d := by
  have sub : D ⊆ F := fun _ h => ((up _).mp h).1
  have nd : d ∉ D := fun h => (lt_irrefl _) ((up _).mp h).2
  have he : ∀ i ∈ D, f i = u i := by
    by_contra! h
    obtain ⟨i,hi,ne⟩ := h
    let E := D.filter (fun j => f j ≠ u j)
    obtain ⟨z,hz,hmax⟩ := exists_max_image E r ⟨i,mem_filter.mpr ⟨hi,ne⟩⟩
    obtain ⟨zd,zu⟩ := mem_filter.mp hz
    have eq : (∑ j ∈ D, B z j * f j) = ∑ j ∈ D, B z j * u j := by
      rw [← hf z zd,hu z (sub zd)]
      refine (sum_subset sub ?_).symm
      intro j hj nj
      have hlt : r j ≤ r d := le_of_not_gt fun gt => nj ((up j).mpr ⟨hj,gt⟩)
      have neq : j ≠ z := fun e => nj (e.symm ▸ zd)
      simp [tri z j hj (hlt.trans ((up z).mp zd).2.le),neq]
    have off : (∑ j ∈ D.erase z, B z j * f j) = ∑ j ∈ D.erase z, B z j * u j := by
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨neq,hj⟩ := mem_erase.mp hj
      by_cases h : f j = u j
      · rw [h]
      simp [tri z j (sub hj) (hmax j (mem_filter.mpr ⟨hj,h⟩)),neq]
    rw [← add_sum_erase D _ zd,← add_sum_erase D (fun j => B z j * u j) zd,
      off,tri z z (sub zd) le_rfl,if_pos rfl,one_mul,one_mul] at eq
    exact zu (Nat.add_right_cancel eq)
  have tail : (∑ j ∈ D, B d j * f j) = ∑ j ∈ F.erase d, B d j * u j := by
    have sub' : D ⊆ F.erase d := fun j h =>
      mem_erase.mpr ⟨fun e => nd (e ▸ h),sub h⟩
    refine (sum_congr rfl (fun j hj => congrArg (B d j * ·) (he j hj))).trans ?_
    refine sum_subset sub' fun j hj nj => ?_
    obtain ⟨neq,hj⟩ := mem_erase.mp hj
    have hlt : r j ≤ r d := le_of_not_gt fun gt => nj ((up j).mpr ⟨hj,gt⟩)
    simp [tri d j hj hlt,neq]
  rw [hu d hd,← sum_erase_add _ _ hd,tri d d hd le_rfl,if_pos rfl,one_mul,tail]

lemma finite_profiles {n : ℕ} (I : Finset (Fin n)) (s : ℕ) :
    ∃ F : Finset (Fin n →₀ ℕ), ∀ z, z ∈ F ↔ (∀ i ∉ I, z i = 0) ∧
      AntitoneOn z (I : Set (Fin n)) ∧ (∑ i ∈ I, z i) = s := by
  let code : (Fin n → Fin (s+1)) → Fin n →₀ ℕ := fun f =>
    Finsupp.equivFunOnFinite.symm (fun i => (f i).val)
  let valid := fun z : Fin n →₀ ℕ => (∀ i ∉ I, z i = 0) ∧
      AntitoneOn z (I : Set (Fin n)) ∧ (∑ i ∈ I, z i) = s
  refine ⟨(univ.image code).filter valid,fun z => ?_⟩
  rw [mem_filter]
  refine and_iff_right_of_imp fun h => ?_
  have hle (i : Fin n) : z i ≤ s := by
    by_cases hi : i ∈ I
    · rw [← h.2.2]
      exact single_le_sum (f := fun j => z j) (fun _ _ => Nat.zero_le _) hi
    rw [h.1 i hi]
    exact Nat.zero_le _
  exact mem_image.mpr ⟨fun i => ⟨z i,Nat.lt_succ_of_le (hle i)⟩,
    mem_univ _, Finsupp.ext (fun _ => rfl)⟩

-- Both contractions decrease the number of occupied sites. No assumption
-- that the sites are consecutive in the ambient Fin n is needed.
lemma move {V : Type} [Fintype V] {n : ℕ} (e : V ↪ Fin n)
    (g : V → Fin n) (hg : ∀ i j, e i < e j → g i ≤ g j)
    (x y : V) (lt : g x < g y) (gap : ∀ v, g v ≤ g x ∨ g y ≤ g v)
    (b : Fin n) (hb : b = g x ∨ b = g y) :
    let u := fun v => if g v = g x ∨ g v = g y then b else g v
    (∀ i j, e i < e j → u i ≤ u j) ∧ (univ.image u).card < (univ.image g).card := by
  intro u
  have between : g x ≤ b ∧ b ≤ g y := by
    rcases hb with rfl|rfl <;> exact ⟨by order,by order⟩
  constructor
  · intro i j ij
    have := hg i j ij
    have h := gap i
    have h' := gap j
    unfold u
    split_ifs <;> omega
  apply card_lt_card
  have sub : univ.image u ⊆ univ.image g := by
    intro z hz
    obtain ⟨v,_,rfl⟩ := mem_image.mp hz
    unfold u
    split
    · rcases hb with rfl|rfl <;> exact mem_image_of_mem _ (mem_univ _)
    exact mem_image_of_mem _ (mem_univ _)
  apply (ssubset_iff_of_subset sub).mpr
  obtain ⟨v,hv,ne⟩ : ∃ v, (v = x ∨ v = y) ∧ g v ≠ b := by
    rcases hb with rfl|rfl
    · exact ⟨y,.inr rfl,lt.ne'⟩
    exact ⟨x,.inl rfl,lt.ne⟩
  refine ⟨g v,mem_image_of_mem _ (mem_univ _),?_⟩
  intro hin
  obtain ⟨i,_,hi⟩ := mem_image.mp hin
  unfold u at hi
  split at hi
  · exact ne hi.symm
  next h => rcases hv with rfl|rfl
            · exact h (.inl hi)
            · exact h (.inr hi)

-- This induction concerns histograms only. In particular it works for
-- arbitrary prescribed row matrix B and arbitrary finite profile domain F.
lemma contract {V P : Type} [Fintype V] {n : ℕ} (e : V ↪ Fin n)
    (L : (V → Fin n) → V → V → Prop)
    (size : ∀ g x y, L g x y → g x < g y ∧ (∀ v, g v ≤ g x ∨ g y ≤ g v))
    (H M : (V → Fin n) → ℕ → P → ℕ) (B : P → P → ℕ) (F : Finset P)
    (localLaw : ∀ g : V → Fin n, (∀ i j, e i < e j → g i ≤ g j) →
      ∀ x y, L g x y → ∀ k : ℕ,
      ∃ (m : ℕ) (b : Fin m → Fin n) (t : Fin m → ℕ),
      (∀ j, b j = g x ∨ b j = g y) ∧
      let u := fun j v => if g v = g x ∨ g v = g y then b j else g v
      ∀ d : P, H g k d = ∑ j, H (u j) (t j) d ∧ M g k d ≤ ∑ j, M (u j) (t j) d)
    (base : ∀ g : V → Fin n, (∀ i j, e i < e j → g i ≤ g j) →
      (∀ x y, ¬ L g x y) → ∀ k : ℕ,
      ∃ h : P → ℕ, ∀ d ∈ F, H g k d = ∑ z ∈ F, B d z * h z ∧ M g k d ≤ h d)
    (g : V → Fin n) (hg : ∀ i j, e i < e j → g i ≤ g j) (k : ℕ) :
    ∃ h : P → ℕ, ∀ d ∈ F, H g k d = ∑ z ∈ F, B d z * h z ∧ M g k d ≤ h d := by
  induction hr : (univ.image g).card using Nat.strong_induction_on generalizing g k with
  | h r ih =>
    by_cases h : ∀ x y, ¬ L g x y
    · exact base g hg h k
    push Not at h
    obtain ⟨x,y,h⟩ := h
    obtain ⟨lt,gap⟩ := size g x y h
    obtain ⟨m,b,t,hb,he⟩ := localLaw g hg x y h k
    let u := fun j v => if g v = g x ∨ g v = g y then b j else g v
    have hchild (j : Fin m) : ∃ f : P → ℕ, ∀ d ∈ F,
        H (u j) (t j) d = ∑ z ∈ F, B d z * f z ∧ M (u j) (t j) d ≤ f d := by
      have hh := move e g hg x y lt gap (b j) (hb j)
      exact ih _ (hh.2.trans_eq hr) (u j) hh.1 (t j) rfl
    choose f hf using hchild
    refine ⟨fun z => ∑ j, f j z,fun d hd => ⟨?_,?_⟩⟩
    · rw [(he d).1]
      simp only [mul_sum]
      rw [sum_comm (s := F)]
      exact sum_congr rfl fun j _ => (hf j d hd).1
    exact (he d).2.trans (sum_le_sum fun j _ => (hf j d hd).2)

lemma counted {Y : Type} [Fintype Y] (p : Y → Prop) [DecidablePred p]
    (s : Finset Y) (hs : ∀ y, y ∈ s ↔ p y)
    (a : {y // p y} → Prop) [DecidablePred a] (b : Y → Prop) [DecidablePred b]
    (eq : ∀ y : {y // p y}, a y ↔ b y.val) :
    (univ.filter a).card = (s.filter b).card := by
  apply card_bij (fun y _ => y.val)
  · intro y hy
    exact mem_filter.mpr ⟨(hs _).mpr y.property,(eq y).mp (mem_filter.mp hy).2⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  intro y hy
  obtain ⟨ys,yb⟩ := mem_filter.mp hy
  let z : {y // p y} := ⟨y,(hs y).mp ys⟩
  exact ⟨z,mem_filter.mpr ⟨mem_univ _,(eq z).mpr yb⟩,rfl⟩

lemma split_card {X : Type} [Fintype X] (p q : X → Prop)
    [DecidablePred p] [DecidablePred q] :
    (univ.filter p).card = (univ.filter fun c => p c ∧ q c).card +
      (univ.filter fun c => p c ∧ ¬ q c).card := by
  simpa only [filter_filter] using (card_filter_add_card_filter_not (s := univ.filter p) q).symm

theorem main : H1 → H2 → OMA.R_arxiv_2509_02841_c2_R2_H2_R1.H2 := by
  intro law core n I hI V _ _ e he k X C M prof Rows total score B d hd _ D hD _ f hf
  obtain ⟨a,ha,he⟩ := he
  let N := fun (g : V → Fin n) x y => ¬ a (g x) + 1 < a (g y) ∧ ¬ a (g y) + 1 < a (g x)
  let L := fun (g : V → Fin n) x y => g x < g y ∧
    (∀ v, g v ≤ g x ∨ g y ≤ g v) ∧ (univ.filter fun v => N g x v ≠ N g y v).card ≤ 1
  let S := fun (g : V → Fin n) (l : ℕ) => univ.filter fun c : V → Fin n =>
    (∀ x, c x ∈ I) ∧ (∀ x y, x ≠ y ∧ N g x y → c x ≠ c y) ∧
    (∀ x y, e x < e y → g x = g y → c x < c y) ∧
    (∑ x, ∑ y, if e x < e y ∧ (x ≠ y ∧ N g x y) ∧ c y < c x then 1 else 0) = l
  let Q := fun (g : V → Fin n) (c : V → Fin n) => ∀ i ∈ I, ∀ j ∈ I, i.val + 1 = j.val →
    ∃ b : {x // c x = j} ↪ {x // c x = i}, ∀ x, x.val ≠ (b x).val ∧ N g x.val (b x).val
  let W := fun c : V → Fin n => ∑ x, Finsupp.single (c x) (1 : ℕ)
  let H := fun g l z => ((S g l).filter fun c => W c = z).card
  let R := fun g l z => ((S g l).filter fun c => W c = z ∧ Q g c).card
  obtain ⟨F,hF⟩ := finite_profiles I (Fintype.card V)
  obtain ⟨u,hu⟩ := contract e L (fun _ _ _ h => ⟨h.1,h.2.1⟩) H R B F
    (law n I hI V e a ha) (fun g hg h l => core n I hI V e a ha g hg h l F hF)
    e (fun _ _ h => h.le) k
  have adj (x y : V) : (x ≠ y ∧ N e x y) ↔ Incomparable x y := by
    unfold N Incomparable
    rw [← he,← he]
    constructor
    · rintro ⟨ne,hx,hy⟩
      exact ⟨fun h => hx (lt_of_le_of_ne h ne),fun h => hy (lt_of_le_of_ne h ne.symm)⟩
    exact fun h => ⟨fun eq => h.1 eq.le,fun h' => h.1 h'.le,fun h' => h.2 h'.le⟩
  let p := fun c : V → Fin n => (∀ x, c x ∈ I) ∧
    (∀ x y, Incomparable x y → c x ≠ c y) ∧
    (∑ x, ∑ y, if e x < e y ∧ Incomparable x y ∧ c y < c x then 1 else 0) = k
  have mem (c) : c ∈ S e k ↔ p c := by
    have h : ∀ x y, e x < e y → e x = e y → c x < c y :=
      fun _ _ h eq => (h.ne eq).elim
    simp only [S,mem_filter,mem_univ,true_and,p,adj]
    exact ⟨fun z => ⟨z.1,z.2.1,z.2.2.2⟩,fun z => ⟨z.1,z.2.1,h,z.2.2⟩⟩
  have hw (z) : (univ.filter fun c : X => C c = z).card = H e k z := by
    exact counted p _ mem _ (fun c => W c = z) (fun _ => Iff.rfl)
  have hm : (univ.filter fun c : X => C c = d ∧ M c).card = R e k d := by
    apply counted p _ mem _ (fun c => W c = d ∧ Q e c)
    intro c
    simp only [Q,M,adj]
    exact Iff.rfl
  have hs : Fintype.card V ≤ n := (Fintype.card_le_of_injective e e.injective).trans_eq
    (Fintype.card_fin n)
  have fd := (hF d).mpr hd
  have eq := obstruction F D score B (H e k) d fd (fun z => by rw [hD,hF])
    (fun i j hj => triangular I _ hs i j ((hF j).mp hj)) u f
    (fun i hi => (hu i hi).1) (fun z hz => (hw z).symm.trans (hf z hz).1)
  have le := (hu d fd).2
  rw [← hw,split_card (fun c : X => C c = d) M,hm] at eq
  omega

end OMA.R_arxiv_2509_02841_c2_R2_H2_R1_H2_R1
