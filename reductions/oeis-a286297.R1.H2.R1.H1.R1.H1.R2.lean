import OMAReductions.R_oeis_a286297_R1_H2_R1_H1_R1

-- Reduction oeis-a286297.R1.H2.R1.H1.R1.H1.R2 of the zero-label step
-- Credit: @Magicalliuning
-- Liuning Peng with OpenAI Codex (GPT-6)

/-!
# A one-sided test via two kinds of earlier attacks

Read the zeros in increasing order of x = row + column.
For each new record positive column p, put y = row - column.
Test every still unused positive column d < p at row y+d.
H1 bounds the number of such tests with a row attack from a
nonpositive column. H2 bounds those with an earlier positive-column
attack via the row or the x diagonal. Both bounds remain OPEN.

The greedy rule and uniqueness on y exhaust the possibilities.
Thus only the advance p-R(x) must be bounded, where R(x) counts
positive marks on earlier rays. We dispense with the lag hypothesis
in PR 400542. A weighted packing of distinct row, column and opposite
labels rules out long intervals of right density above 8/17 up to a
bounded boundary loss. This yields the low-label barrier and hence
the stronger zero estimate with a constant error.

The division of attacks is related to vavo's root notes 3141070
and 3141239 on paths. Here we use record columns and charge tests
on a single opposite label. Related sorting argument on a different
board: Boon Suan Ho, Greedy queens and the golden ratio, Section 3,
arXiv:2609.31336v2. The parent argument for the zero order is due to
LRC07. No pending file is imported.
-/
namespace OMA.R_oeis_a286297_R1_H2_R1_H1_R1_H1_R2
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag
open scoped Classical

lemma between (r : ℕ → ℕ) (x z : ℕ) (h : x ≤ z) :
    ((range x).filter (fun i => r i < i)).card ≤ ((range z).filter (fun i => r i < i)).card ∧
    ((range z).filter (fun i => r i < i)).card+x ≤ ((range x).filter (fun i => r i < i)).card+z := by
  have sub : ((range x).filter (fun i => r i < i)) ⊆ ((range z).filter (fun i => r i < i)) := filter_subset_filter _ (range_mono h)
  have h' : ((range z).filter (fun i => r i < i)) \ ((range x).filter (fun i => r i < i)) ⊆ Ico x z := by
    intro i hi
    simp at hi
    rw [mem_Ico]
    by_cases e : i < x
    · have := hi.2 e
      omega
    omega
  have b := card_le_card h'
  rw [card_sdiff_of_subset sub,Nat.card_Ico] at b
  exact ⟨card_le_card sub,by omega⟩

lemma opposite_rows {v : ℕ} (r : ℕ → ℕ) (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) :
    Function.Surjective (fun i => 2*r i-i) := by
  intro y
  obtain ⟨t,ht,e⟩ := right_ray_surjective (fun t q => a (t*t+(2*t-q)))
    right_unique right_previous blank_rows y v
  have he := actual_left_injective (hr (2*t-y)).1 (by omega : 2*t-y ≤ 2*t)
    ((hr (2*t-y)).2.trans e.symm)
  exact ⟨2*t-y,by dsimp; omega⟩

lemma zero_lists (r : ℕ → ℕ) (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=0)
    (u : ℕ → ℕ) (hu : StrictMono u) (he : ∀ i, r (u i)=u i+i) :
    (∀ i, i ≤ r i → ∃ j, u j=i) ∧ ∀ j, (((range (u j)).filter (fun i => r i < i))).card+j = u j := by
  have all (i : ℕ) (hi : i ≤ r i) : ∃ j, u j=i := by
    have := he (r i-i)
    exact ⟨r i-i,projection_inj_Y r hr _ _ (Or.inl (by omega))⟩
  refine ⟨all,fun j => ?_⟩
  have eq : range (u j) \ ((range (u j)).filter (fun i => r i < i)) = (range j).image u := by
    ext i
    constructor
    · intro hi
      have him := (mem_sdiff.mp hi).1
      have hp : i ≤ r i := le_of_not_gt fun h =>
        (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨him,h⟩)
      obtain ⟨k,rfl⟩ := all i hp
      exact mem_image.mpr ⟨k,mem_range.mpr (hu.lt_iff_lt.mp (mem_range.mp him)),rfl⟩
    intro hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    exact mem_sdiff.mpr ⟨mem_range.mpr (hu (mem_range.mp hk)), fun h => by
      have := (mem_filter.mp h).2
      have := he k
      omega⟩
  have h := card_sdiff_add_card_eq_card (show ((range (u j)).filter (fun i => r i < i)) ⊆ range (u j) from filter_subset _ _)
  rw [eq,card_image_of_injective _ hu.injective,card_range,card_range] at h
  omega

lemma contract (x j y m t R K : ℕ) (hr : R+j=x) (ht : t+(2*R+4*K+1)=x)
    (hm : R+m+1=t) (hy : y+2*m<t)
    (ih : Real.sqrt 2*m ≤ (y:ℝ)+2*K+1) :
    Real.sqrt 2*j ≤ (x:ℝ)+2*K+1 := by
  let s := Real.sqrt 2
  have hs : s^2=2 := Real.sq_sqrt (by norm_num)
  have hs' : (0:ℝ) < s := Real.sqrt_pos.2 (by norm_num)
  have e : (m:ℝ)+2*x+4*K+2 = 3*j := by
    exact_mod_cast (by omega : m+2*x+4*K+2=3*j)
  have f : (y:ℝ)+2*m+x+4*K+2 ≤ 2*j := by
    exact_mod_cast (by omega : y+2*m+x+4*K+2 ≤ 2*j)
  change s*m ≤ (y:ℝ)+2*K+1 at ih
  apply (mul_le_mul_iff_right₀ (show 0<2*s+3 by positivity)).mp
  change (2*s+3)*(s*j) ≤ _
  linarith only [ih,f,congrArg (fun a => (s+2)*a) e,congrArg (fun a => a*(j:ℝ)) hs]

lemma stock (S T : Finset ℕ) (f : ℕ → ℕ) (K : ℕ)
    (inj : Set.InjOn f ↑(S ∪ T)) (apart : Disjoint S T)
    (low : ∀ i ∈ S, f i < S.card+K)
    (late : ∀ i ∈ T, f i < S.card+K) :
    T.card ≤ K := by
  have sub : (S ∪ T).image f ⊆ range (S.card+K) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr ((mem_union.mp hi).elim (low i) (late i))
  have h := card_le_card sub
  rw [card_image_of_injOn inj,card_union_of_disjoint apart,card_range] at h
  omega

lemma before {r : ℕ → ℕ} {x y : ℕ} (hx : r x < x) (h : x < y) :
    (((range x).filter (fun t => r t < t))).card < (((range y).filter (fun t => r t < t))).card := by
  apply card_lt_card
  refine ⟨filter_subset_filter _ (range_mono h.le),fun sub => ?_⟩
  have h₀ : x ∈ ((range y).filter (fun t => r t < t)) := mem_filter.mpr ⟨mem_range.mpr h,hx⟩
  exact Nat.lt_irrefl _ (mem_range.mp (mem_filter.mp (sub h₀)).1)

variable {v : ℕ} {r : ℕ → ℕ} {K : ℕ}

lemma old_right (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (h : (∀ i, r i < i → i ≤ r i+((range i).filter (fun t => r t < t)).card+K)) (hk : 0 < K) (x : ℕ) (S : Finset ℕ)
    (hs : ∀ i ∈ S, x ≤ i ∧ r i < i ∧ i-r i ≤ (((range x).filter (fun t => r t < t))).card) :
    S.card ≤ K := by
  apply stock (((range x).filter (fun t => r t < t))) S (fun i => i-r i)
  · have pos (i : ℕ) (hi : i ∈ ((range x).filter (fun t => r t < t)) ∪ S) : r i < i :=
      (mem_union.mp hi).elim (fun b => (mem_filter.mp b).2) (fun b => (hs i b).2.1)
    intro i hi j hj e
    have := pos i hi
    have := pos j hj
    exact projection_inj_Y r hr i j (Or.inl (by dsimp at e;omega))
  · exact disjoint_left.mpr (fun i hi h' => (mem_range.mp (mem_filter.mp hi).1).not_ge (hs i h').1)
  · intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    have := before b (mem_range.mp a)
    have := h i b
    omega
  intro i hi
  have := hs i hi
  have := h i this.2.1
  omega

lemma encode_inj (u w u' w' : ℕ) (e : (if w ≤ u then 2*(u-w) else 2*(w-u)-1)=
    (if w' ≤ u' then 2*(u'-w') else 2*(w'-u')-1)) :
    u+w'=u'+w := by split_ifs at e <;> omega

lemma pack_cost (S : Finset ℕ) (A B t : ℕ → ℕ) (m K : ℕ)
    (lost : m ≤ S.card+K) (atMost : S.card ≤ m)
    (ia : Set.InjOn A ↑S) (ib : Set.InjOn B ↑S) (it : Set.InjOn t ↑S)
    (idiff : ∀ i ∈ S, ∀ j ∈ S, A i+B j=A j+B i → i=j)
    (loc : ∀ i ∈ S, t i < m ∧ 8*(A i+B i) ≤ 17*t i+8*K ∧ B i ≤ t i+K) :
    m ≤ 68*K+1 := by
  let f (i : ℕ) := if B i ≤ A i then 2*(A i-B i) else 2*(B i-A i)-1
  have fi : Set.InjOn f ↑S :=
    fun i hi j hj e => idiff i hi j hj (encode_inj _ _ _ _ e)
  have low (g : ℕ → ℕ) (gi : Set.InjOn g ↑S) :
      (∑ j ∈ range S.card, j) ≤ ∑ i ∈ S, g i := by
    have e := set_low_Q (S.image g) S.card (card_image_of_injOn gi)
    rwa [sum_image gi] at e
  have up : (∑ i ∈ S, t i) ≤ ∑ j ∈ range m, j := by
    rw [← sum_image (f:=fun i : ℕ => i) it]
    apply sum_le_sum_of_subset
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact mem_range.mpr (loc i hi).1
  have b : (∑ i ∈ S, (4*f i+8*A i+24*B i)) ≤ ∑ i ∈ S, (34*t i+32*K) := by
    apply sum_le_sum
    intro i hi
    have := loc i hi
    dsimp [f]
    split <;> omega
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at b
  have e : m*m ≤ S.card*S.card+2*K*m := by
    nlinarith [Nat.mul_le_mul_right (m+S.card) lost,Nat.mul_le_mul_left K atMost]
  by_cases hz : m=0
  · omega
  have bd : m*m ≤ (68*K+1)*m := by
    nlinarith only [e,low _ ia,low _ ib,low _ fi,up,b,twice_tri_Q m,twice_tri_Q S.card,
      Nat.mul_le_mul_right (32*K) atMost,atMost]
  exact Nat.le_of_mul_le_mul_right bd (by omega)

lemma excursion_length (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (h : (∀ i, r i < i → i ≤ r i+((range i).filter (fun t => r t < t)).card+K)) (hk : 0 < K) (x z : ℕ) (le : x ≤ z)
    (dense : ∀ i, x ≤ i → i < z → 8*i+17*(((range x).filter (fun t => r t < t))).card ≤ 8*x+17*(((range i).filter (fun t => r t < t))).card) :
    (((range z).filter (fun t => r t < t))).card ≤ (((range x).filter (fun t => r t < t))).card+68*K+1 := by
  let b := (((range x).filter (fun t => r t < t))).card
  let m := (((range z).filter (fun t => r t < t))).card-b
  let F := ((range z).filter (fun t => r t < t)) \ ((range x).filter (fun t => r t < t))
  let S := F.filter fun i => b < i-r i
  have sub : ((range x).filter (fun t => r t < t)) ⊆ ((range z).filter (fun t => r t < t)) := filter_subset_filter _ (range_mono le)
  have c : F.card=m := card_sdiff_of_subset sub
  have mem (i : ℕ) (hi : i ∈ F) : x ≤ i ∧ i < z ∧ r i < i := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
    obtain ⟨h₃,h₄⟩ := mem_filter.mp h₁
    exact ⟨le_of_not_gt (fun e => h₂ (mem_filter.mpr ⟨mem_range.mpr e,h₄⟩)),mem_range.mp h₃,h₄⟩
  have cut : S ⊆ F := filter_subset _ _
  have loss := old_right hr h hk x (F \ S) (by
    intro i hi
    obtain ⟨u,w⟩ := mem_sdiff.mp hi
    exact ⟨(mem i u).1,(mem i u).2.2,le_of_not_gt (fun e => w (mem_filter.mpr ⟨u,e⟩))⟩)
  rw [card_sdiff_of_subset cut,c] at loss
  let t (i : ℕ) := (((range i).filter (fun t => r t < t))).card-b
  let A (i : ℕ) := r i+b+K-x
  let B (i : ℕ) := i-r i-b
  have eq (i : ℕ) (hi : i ∈ S) : t i+b=(((range i).filter (fun t => r t < t))).card ∧
      A i+x=r i+b+K ∧ B i+r i+b=i ∧ r i < i := by
    obtain ⟨l,_,u⟩ := mem i (cut hi)
    have := (mem_filter.mp hi).2
    have br := between r x i l
    have := h i u
    dsimp [t,A,B,b] at *
    omega
  have bound : m ≤ 68*K+1 := by
    apply pack_cost S A B t m K (by omega) (c ▸ card_le_card cut)
    · intro i hi j hj e
      have := eq i hi
      have := eq j hj
      exact row_inj_Y r hr (by omega)
    · intro i hi j hj e
      have := eq i hi
      have := eq j hj
      exact projection_inj_Y r hr i j (Or.inl (by omega))
    · intro i hi j hj e
      have p := eq i hi
      have q := eq j hj
      rcases lt_trichotomy i j with lt|same|lt
      · have := before p.2.2.2 lt;omega
      · exact same
      have := before q.2.2.2 lt;omega
    · intro i hi j hj e
      have := eq i hi
      have := eq j hj
      exact projection_inj_Y r hr i j (Or.inr (by omega))
    intro i hi
    obtain ⟨l,u,w⟩ := mem i (cut hi)
    have e := eq i hi
    have q := dense i l u
    have := before w u
    have := h i w
    dsimp only [m,b] at *
    omega
  dsimp only [m,b] at bound
  omega

/-- Every input interval has positive-side density strictly below one half
up to a boundary term controlled only by the advance. -/
theorem right_window (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (h : (∀ i, r i < i → i ≤ r i+((range i).filter (fun t => r t < t)).card+K)) (hk : 0 < K) (x z : ℕ) (le : x ≤ z) :
    17*(((range z).filter (fun t => r t < t))).card+8*x ≤ 17*(((range x).filter (fun t => r t < t))).card+8*z+17*(68*K+1) := by
  let p (i : ℕ) := 17*(((range i).filter (fun t => r t < t))).card+(8*z-8*i)
  obtain ⟨u,hu,b⟩ := exists_min_image (Icc x z) p ⟨x,mem_Icc.mpr ⟨le_rfl,le⟩⟩
  obtain ⟨l,m⟩ := mem_Icc.mp hu
  have a := b x (mem_Icc.mpr ⟨le_rfl,le⟩)
  have bound := excursion_length hr h hk u z m (by
    intro i hi lt
    have e := b i (mem_Icc.mpr ⟨by omega,lt.le⟩)
    dsimp [p] at e
    omega)
  dsimp [p] at a
  omega

lemma barrier (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (h : (∀ i, r i < i → i ≤ r i+((range i).filter (fun t => r t < t)).card+K)) (hk : 0 < K) (x i : ℕ) (le : x ≤ i) (hi : r i < i) :
    x ≤ 2*(((range x).filter (fun t => r t < t))).card+(2*r i-i)+4*(35*K)+1 := by
  have := right_window hr h hk x i le
  have := h i hi
  have := (hr i).1
  omega

lemma one_count {r : ℕ → ℕ} (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=0)
    {u : ℕ → ℕ} (hu : StrictMono u) (he : ∀ i, r (u i)=u i+i)
    {K : ℕ} (advance : (∀ i, r i < i → i ≤ r i+((range i).filter (fun t => r t < t)).card+K)) (hk : 0 < K) (x m t : ℕ)
    (ht : t+(2*(((range x).filter (fun t => r t < t))).card+4*(35*K)+1) ≤ x)
    (hm : (((range x).filter (fun t => r t < t))).card + m < t) : u m+2*m < t := by
  by_contra! h
  let g (i : ℕ) := 2*r i-i
  let b (i : ℕ) := u i+2*i
  have sub : range t ⊆ (((range x).filter (fun t => r t < t))).image g ∪ (range m).image b := by
    intro y hy
    obtain ⟨i,hiy⟩ := opposite_rows r hr y
    change g i=y at hiy
    subst y
    have hy' := mem_range.mp hy
    dsimp [g] at hy'
    rcases lt_or_ge (r i) i with hi|hi
    · have hix : i < x := by
        by_contra! hx
        have := barrier hr advance hk x i hx hi
        omega
      exact mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hix,hi⟩,rfl⟩)
    obtain ⟨p,rfl⟩ := (zero_lists r hr u hu he).1 i hi
    have hp : p < m := by
      by_contra! hp'
      have := hu.monotone hp'
      have := he p
      omega
    exact mem_union_right _ (mem_image.mpr ⟨p,mem_range.mpr hp,by dsimp [b,g]; rw [he]; omega⟩)
  have hcard := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))
  rw [card_range,card_range] at hcard
  omega

theorem one_lower {r : ℕ → ℕ} (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=0)
    {u : ℕ → ℕ} (hu : StrictMono u) (he : ∀ i, r (u i)=u i+i)
    {K : ℕ} (advance : (∀ i, r i < i → i ≤ r i+((range i).filter (fun t => r t < t)).card+K)) (hk : 0 < K) (j : ℕ) :
    Real.sqrt 2*j ≤ (u j:ℝ)+2*(35*K)+1 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    let x := u j
    let R := (((range x).filter (fun t => r t < t))).card
    have hrj : R+j=x := (zero_lists r hr u hu he).2 j
    by_cases hx : x ≤ 3*R+4*(35*K)+1
    · have hk : 3*(j:ℝ) ≤ 2*x+4*(35*K)+1 := by exact_mod_cast (by omega : 3*j ≤ 2*x+4*(35*K)+1)
      change _ ≤ (x:ℝ)+2*(35*K)+1
      linarith [mul_le_mul_of_nonneg_right sqrt_bounds_Q.2.le (Nat.cast_nonneg (α:=ℝ) j)]
    let t := x-(2*R+4*(35*K)+1)
    let m := t-R-1
    have ht : t+(2*R+4*(35*K)+1)=x := by dsimp [t]; omega
    have hm : R+m+1=t := by dsimp [m]; omega
    have hy := one_count hr hu he advance hk x m t ht.le (show R+m<t by omega)
    have prev : Real.sqrt 2*m ≤ (u m:ℝ)+2*((35*K:ℕ):ℝ)+1 := by
      push_cast
      exact ih m (by omega)
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using contract x j (u m) m t R (35*K) hrj ht hm hy prev

theorem one_floor {r : ℕ → ℕ} (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=0)
    {K : ℕ} (advance : (∀ i, r i < i → i ≤ r i+((range i).filter (fun t => r t < t)).card+K)) (hk : 0 < K) (j s : ℕ) (h : V (s+j) (-(j:ℤ))=0) :
    Real.sqrt 2*j ≤ (s:ℝ)+2*(35*K)+1 := by
  obtain ⟨u,hu,he⟩ := nonpositive_Q r hr
  rw [OMA.R_oeis_a286297_R1_H2_R1_H1_R1.label_cell] at h
  have hn := actual_left_injective (hr s).1 (by omega : s≤2*(s+j)) ((hr s).2.trans h.symm)
  have heq : u j=s := projection_inj_Y r hr _ _ (Or.inl (by have := he j; omega))
  rw [← heq]
  exact one_lower hr hu he advance hk j

theorem one_zero (bound : ∀ r : ℕ → ℕ, (∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=0) →
    ∃ K, (∀ i, r i < i → i ≤ r i+((range i).filter (fun t => r t < t)).card+K)) : OMA.R_oeis_a286297_R1_H2_R1_H1_R1.H1 := by
  choose r hr using fun i => actual_left_rays i 0
  obtain ⟨K,hK⟩ := bound r hr
  have ha : (∀ i, r i < i → i ≤ r i+((range i).filter (fun t => r t < t)).card+(K+1)) := fun i hi => (hK i hi).trans (by omega)
  refine ⟨2*((35*(K+1):ℕ):ℝ)+1,by positivity,fun j s h => ?_⟩
  have b := one_floor hr ha (by omega) j s h
  push_cast at b ⊢
  linarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 4 j)]


/-- Count the pending tests with a nonpositive row blocker. -/
def H1 : Prop := ∀ r : ℕ → ℕ, (∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=0) →
  ∃ K : ℕ, ∀ x, r x < x → (∀ i < x, i+r x < x+r i) →
    let y := 2*r x-x
    ((range (x-r x)).filter (fun d => 0 < d ∧ (∀ j < x, r j+d ≠ j) ∧
      ∃ i < x, i ≤ r i ∧ r i=y+d)).card ≤ K

/-- Count the pending tests with a positive row or diagonal blocker. -/
def H2 : Prop := ∀ r : ℕ → ℕ, (∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=0) →
  ∃ K : ℕ, ∀ x, r x < x → (∀ i < x, i+r x < x+r i) →
    let y := 2*r x-x
    ((range (x-r x)).filter (fun d => 0 < d ∧ (∀ j < x, r j+d ≠ j) ∧
      ∃ i < x, r i < i ∧ ((r i=y+d ∧ i < y+2*d) ∨ (i=y+2*d ∧ r i < y+d)))).card ≤ K

theorem main : H1 → H2 → OMA.R_oeis_a286297_R1_H2_R1_H1_R1.H1 := by
  intro h₁ h₂
  apply one_zero
  intro r hr
  obtain ⟨A,ha⟩ := h₁ r hr
  obtain ⟨B,hb⟩ := h₂ r hr
  refine ⟨A+B+1,fun x => ?_⟩
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    by_cases record : ∀ i < x, i+r x < x+r i
    swap
    · push Not at record
      obtain ⟨i,hi,he⟩ := record
      have b := ih i hi (by omega)
      have := between r i x hi.le
      omega
    let y := 2*r x-x
    let R := (range x).filter (fun i => r i < i)
    let L := ((range (x-r x)).filter (fun d => 0 < d ∧ (∀ j < x, r j+d ≠ j) ∧
      ∃ i < x, i ≤ r i ∧ r i=y+d))
    let P := ((range (x-r x)).filter (fun d => 0 < d ∧ (∀ j < x, r j+d ≠ j) ∧
      ∃ i < x, r i < i ∧ ((r i=y+d ∧ i < y+2*d) ∨ (i=y+2*d ∧ r i < y+d))))
    let used := R.image (fun i => i-r i)
    have cl : L.card ≤ A := ha x hx record
    have cp : P.card ≤ B := hb x hx record
    have cy : y+x=2*r x := by have := (hr x).1;dsimp [y];omega
    have sub : range (x-r x) ⊆ insert 0 (used ∪ (L ∪ P)) := by
      intro d hd
      have lt := mem_range.mp hd
      by_cases e : d=0
      · exact mem_insert.mpr (Or.inl e)
      refine mem_insert.mpr (Or.inr (mem_union.mpr ?_))
      by_cases seen : ∃ i < x, r i+d=i
      · obtain ⟨i,hi,eq⟩ := seen
        exact Or.inl (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,by omega⟩,by omega⟩)
      push Not at seen
      have eq : r (y+2*d) ≠ y+d := by
        intro he
        exact seen (y+2*d) (by omega) (by omega)
      refine Or.inr (mem_union.mpr ?_)
      rcases lt_or_gt_of_ne eq with low|high
      · exact Or.inr (mem_filter.mpr ⟨hd,by omega,seen,y+2*d,by omega,by omega,Or.inr ⟨rfl,low⟩⟩)
      obtain ⟨i,hi,attack⟩ := earlier_zero_Q r hr (y+d) (y+2*d) (by omega) high
      have near : i < y+2*d := by omega
      have past : i < x := by omega
      rcases attack with row|column|diagonal
      · rcases le_or_gt i (r i) with sign|sign
        · exact Or.inl (mem_filter.mpr ⟨hd,by omega,seen,i,past,sign,row⟩)
        exact Or.inr (mem_filter.mpr ⟨hd,by omega,seen,i,past,sign,Or.inl ⟨row,near⟩⟩)
      · exact (seen i past (by omega)).elim
      exact (past.ne (projection_inj_Y r hr i x (Or.inr (by omega)))).elim
    have t := (card_le_card sub).trans (card_insert_le _ _)
    rw [card_range] at t
    have a₁ := card_union_le used (L ∪ P)
    have a₂ := card_union_le L P
    have u : used.card ≤ R.card := card_image_le
    change x ≤ r x+R.card+(A+B+1)
    omega

end OMA.R_oeis_a286297_R1_H2_R1_H1_R1_H1_R2
