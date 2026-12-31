import OMAReductions.R_arxiv_2509_02841_c2_R2_H2_R1_H2_R1

-- Reduction arxiv-2509.02841-c2.R2.H2.R1.H2.R1.H2.R1 of step arxiv-2509.02841-c2.R2.H2.R1.H2.R1.H2
-- Credit: @Aranduil

namespace OMA.R_arxiv_2509_02841_c2_R2_H2_R1_H2_R1_H2_R1

/-!
Separate the ordinary expansion, the hook projection and the remaining
overlap. The first step has no matching conditions. Its identity is for
all contents, including permutations of the decreasing ones.

The second step is about the ordinary expansion of a much more general
graph. Orient the edges by increasing colour. Count orientations with
a specified number of sources and exactly one sink that is not also a
source. This is bounded by the hook coefficient. One way to recover the
bound is to mark the two extreme colours and evaluate the strict order
polynomials on the remaining vertices at minus one.

The last step needs at least two repeated colours and an actual contribution
from a different shape. The argument below proves that on the other
profiles there is no further matching obstruction. In particular every
matched colouring can be recovered from its orientation. On a hook, the
colours after the first form a directed path ending at the only
non-isolated sink. Isolated vertices may be present.
-/

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ) (I : Finset (Fin n)), Set.OrdConnected (I : Set (Fin n)) →
  ∀ (V : Type) [Fintype V] (e : V ↪ Fin n) (a : Fin n → ℝ), Monotone a →
  ∀ g : V → Fin n, (∀ x y, e x < e y → g x ≤ g y) →
  let N := fun x y => ¬ a (g x) + 1 < a (g y) ∧ ¬ a (g y) + 1 < a (g x)
  (∀ x y, ¬ (g x < g y ∧ (∀ v, g v ≤ g x ∨ g y ≤ g v) ∧
    (univ.filter fun v => N x v ≠ N y v).card ≤ 1)) →
  ∀ k : ℕ,
  let S := univ.filter fun c : V → Fin n =>
    (∀ x, c x ∈ I) ∧ (∀ x y, x ≠ y ∧ N x y → c x ≠ c y) ∧
    (∀ x y, e x < e y → g x = g y → c x < c y) ∧
    (∑ x, ∑ y, if e x < e y ∧ (x ≠ y ∧ N x y) ∧ c y < c x then 1 else 0) = k
  let P := Fin n →₀ ℕ
  let C := fun c : V → Fin n => ∑ x, Finsupp.single (c x) (1 : ℕ)
  ∀ F : Finset P, (∀ z, z ∈ F ↔ (∀ i ∉ I, z i = 0) ∧
    AntitoneOn z (I : Set (Fin n)) ∧ (∑ i ∈ I, z i) = Fintype.card V) →
  let B := fun d z : P => ((univ.filter fun f : Fin n → Finset (Fin n) =>
    ∀ r, f r ⊆ I ∧ (f r).card = (I.filter fun i => r.val < z i).card).filter fun f =>
    (∑ r, ∑ i ∈ f r, Finsupp.single i (1 : ℕ)) = d).card
  ∃ h : P → ℕ, ∀ d : P,
    ((S.filter fun c => C c = d).card = ∑ z ∈ F, B d z * h z)

def H2 : Prop :=
  ∀ (n : ℕ) (I : Finset (Fin n)) (V : Type) [Fintype V] (e : V ↪ Fin n)
    (g : V → Fin n) (N : V → V → Prop), (∀ x y, N x y → N y x) →
    (∀ x y, g x = g y → N x y) →
  ∀ k : ℕ,
  let S := univ.filter fun c : V → Fin n =>
    (∀ x, c x ∈ I) ∧ (∀ x y, x ≠ y ∧ N x y → c x ≠ c y) ∧
    (∀ x y, e x < e y → g x = g y → c x < c y) ∧
    (∑ x, ∑ y, if e x < e y ∧ (x ≠ y ∧ N x y) ∧ c y < c x then 1 else 0) = k
  let P := Fin n →₀ ℕ
  let C := fun c : V → Fin n => ∑ x, Finsupp.single (c x) (1 : ℕ)
  ∀ F : Finset P, (∀ z, z ∈ F ↔ (∀ i ∉ I, z i = 0) ∧
    AntitoneOn z (I : Set (Fin n)) ∧ (∑ i ∈ I, z i) = Fintype.card V) →
  let B := fun d z : P => ((univ.filter fun f : Fin n → Finset (Fin n) =>
    ∀ r, f r ⊆ I ∧ (f r).card = (I.filter fun i => r.val < z i).card).filter fun f =>
    (∑ r, ∑ i ∈ f r, Finsupp.single i (1 : ℕ)) = d).card
  ∀ h : P → ℕ, (∀ d : P,
    ((S.filter fun c => C c = d).card = ∑ z ∈ F, B d z * h z)) →
  (∃ x y, x ≠ y ∧ N x y) →
  ∀ u ∈ I, (∀ i ∈ I, u ≤ i) →
  ∀ d ∈ F, (∀ i, i ≠ u → d i ≤ 1) → 0 < d u → d u < Fintype.card V →
  let low := fun R : V → V → Prop => univ.filter fun x => ∀ y, ¬ R y x
  let high := fun R : V → V → Prop => univ.filter fun x => ∀ y, ¬ R x y
  ((S.image fun c x y => N x y ∧ c x < c y).filter fun R =>
    (low R).card = d u ∧ (high R \ low R).card = 1).card ≤ h d

def H3 : Prop :=
  ∀ (n : ℕ) (I : Finset (Fin n)), Set.OrdConnected (I : Set (Fin n)) →
  ∀ (V : Type) [Fintype V] (e : V ↪ Fin n) (a : Fin n → ℝ), Monotone a →
  ∀ g : V → Fin n, (∀ x y, e x < e y → g x ≤ g y) →
  let N := fun x y => ¬ a (g x) + 1 < a (g y) ∧ ¬ a (g y) + 1 < a (g x)
  (∀ x y, ¬ (g x < g y ∧ (∀ v, g v ≤ g x ∨ g y ≤ g v) ∧
    (univ.filter fun v => N x v ≠ N y v).card ≤ 1)) →
  ∀ k : ℕ,
  let S := univ.filter fun c : V → Fin n =>
    (∀ x, c x ∈ I) ∧ (∀ x y, x ≠ y ∧ N x y → c x ≠ c y) ∧
    (∀ x y, e x < e y → g x = g y → c x < c y) ∧
    (∑ x, ∑ y, if e x < e y ∧ (x ≠ y ∧ N x y) ∧ c y < c x then 1 else 0) = k
  let P := Fin n →₀ ℕ
  let C := fun c : V → Fin n => ∑ x, Finsupp.single (c x) (1 : ℕ)
  ∀ F : Finset P, (∀ z, z ∈ F ↔ (∀ i ∉ I, z i = 0) ∧
    AntitoneOn z (I : Set (Fin n)) ∧ (∑ i ∈ I, z i) = Fintype.card V) →
  let B := fun d z : P => ((univ.filter fun f : Fin n → Finset (Fin n) =>
    ∀ r, f r ⊆ I ∧ (f r).card = (I.filter fun i => r.val < z i).card).filter fun f =>
    (∑ r, ∑ i ∈ f r, Finsupp.single i (1 : ℕ)) = d).card
  ∀ h : P → ℕ, (∀ d : P,
    ((S.filter fun c => C c = d).card = ∑ z ∈ F, B d z * h z)) →
  ∀ d ∈ F, (∃ i ∈ I, ∃ j ∈ I, i < j ∧ 1 < d j) →
  (∃ z ∈ F, z ≠ d ∧ 0 < B d z ∧ 0 < h z) →
  (S.filter fun c => C c = d ∧ ∀ i ∈ I, ∀ j ∈ I, i.val + 1 = j.val →
    ∃ f : {x // c x = j} ↪ {x // c x = i}, ∀ x, x.val ≠ (f x).val ∧ N x.val (f x).val).card ≤ h d

-- No counting of choices of matching witnesses.
set_option maxHeartbeats 1400000 in
lemma hook_injection {n : ℕ} (I : Finset (Fin n)) (hI : Set.OrdConnected (I : Set (Fin n)))
    {V : Type} [Fintype V] (N : V → V → Prop) (sym : ∀ x y, N x y → N y x)
    (S : Finset (V → Fin n)) (pal : ∀ c ∈ S, ∀ x, c x ∈ I)
    (u : Fin n) (hu : u ∈ I) (least : ∀ i ∈ I, u ≤ i)
    (d : Fin n →₀ ℕ) (thin : ∀ i, i ≠ u → d i ≤ 1) (lt : d u < Fintype.card V) :
    let C := fun c : V → Fin n => ∑ x, Finsupp.single (c x) (1 : ℕ)
    let M := fun c : V → Fin n => ∀ i ∈ I, ∀ j ∈ I, i.val + 1 = j.val →
      ∃ f : {x // c x = j} ↪ {x // c x = i}, ∀ x, x.val ≠ (f x).val ∧ N x.val (f x).val
    let low := fun R : V → V → Prop => univ.filter fun x => ∀ y, ¬ R y x
    let high := fun R : V → V → Prop => univ.filter fun x => ∀ y, ¬ R x y
    ∀ T : Finset (V → Fin n), (∀ c ∈ T, c ∈ S ∧ C c = d ∧ M c) →
    T.Nonempty → (∃ x y, x ≠ y ∧ N x y) ∧ 0 < d u ∧
      T.card ≤ ((S.image fun c x y => N x y ∧ c x < c y).filter fun R =>
        (low R).card = d u ∧ (high R \ low R).card = 1).card := by
  intro C M low high T cond pos
  let R := fun (c : V → Fin n) x y => N x y ∧ c x < c y
  have src (r : V → V → Prop) (x) : x ∈ low r ↔ ∀ y, ¬ r y x := by simp [low]
  have snk (r : V → V → Prop) (x) : x ∈ high r ↔ ∀ y, ¬ r x y := by simp [high]
  have P {c} (h : c ∈ T) := pal c (cond c h).1
  have E {c} (h : c ∈ T) (i) : #(univ.filter fun x => c x = i) = d i := by
    rw [← (cond c h).2.1]
    simp only [C,Finsupp.finsetSum_apply,Finsupp.single_apply,card_filter]
  have next {c} (h : c ∈ T) (x) (ne : c x ≠ u) :
      ∃ y, R c y x ∧ (c y).val+1 = (c x).val := by
    have lu : u.val < (c x).val := (show u < c x from lt_of_le_of_ne (least _ (P h x)) ne.symm)
    let i : Fin n := ⟨(c x).val-1,by omega⟩
    have hi : i ∈ I := hI.out hu (P h x)
      ⟨show u.val ≤ (c x).val-1 by omega,show (c x).val - 1 ≤ (c x).val by omega⟩
    have e : i.val + 1 = (c x).val := by change (c x).val-1+1 = _; omega
    obtain ⟨f,hf⟩ := (cond c h).2.2 _ hi _ (P h x) e
    let a : {z // c z = c x} := ⟨x,rfl⟩
    have eq : c (f a).val = i := (f a).2
    exact ⟨(f a).val,⟨sym x _ (hf a).2,by rw [eq]; exact (show i.val < (c x).val by omega)⟩,
      by rw [eq,e]⟩
  have other {c} (h : c ∈ T) : ∃ x, c x ≠ u := by
    by_contra! hh
    have e := E h u
    simp [hh] at e
    omega
  have sources {c} (h : c ∈ T) : low (R c) = univ.filter (fun x => c x = u) := by
    ext x
    simp only [low,mem_filter,mem_univ,true_and]
    refine ⟨fun h0 => ?_,fun e y hy => (least _ (P h y)).not_gt (hy.2.trans_eq e)⟩
    by_contra ne
    obtain ⟨y,hy,_⟩ := next h x ne
    exact h0 y hy
  have arc_pos {c} (h : c ∈ T) : (∃ x y, x ≠ y ∧ N x y) ∧ 0 < d u := by
    obtain ⟨x,hx⟩ := other h
    obtain ⟨y,hy,_⟩ := next h x hx
    refine ⟨⟨y,x,fun he => hy.2.ne (congrArg c he),hy.1⟩,?_⟩
    obtain ⟨z,_,hz⟩ := exists_min_image univ c ⟨x,mem_univ _⟩
    rw [← E h u,← sources h]
    exact card_pos.mpr ⟨z,(src _ _).mpr (fun w hw =>
      (hz w (mem_univ _)).not_gt hw.2)⟩
  obtain ⟨c,hc⟩ := pos
  refine ⟨(arc_pos hc).1,(arc_pos hc).2,?_⟩
  have le {c b} (pc : c ∈ T) (pb : b ∈ T) (e : R c = R b) (x : V) : c x ≤ b x := by
    induction x using WellFounded.induction (measure (fun v => (c v).val)).wf with
    | h x ih =>
      by_cases he : c x = u
      · exact he.symm ▸ (least _ (P pb x))
      obtain ⟨y,hy,eq⟩ := next pc x he
      have prior : (c y).val ≤ (b y).val := ih y (show (c y).val < (c x).val from hy.2)
      rw [e] at hy
      have l : (b y).val < (b x).val := hy.2
      exact show (c x).val ≤ (b x).val by omega
  have inj : Set.InjOn R (T : Set (V → Fin n)) := by
    intro b hb a ha e
    funext x
    exact le_antisymm (le hb ha e x) (le ha hb e.symm x)
  rw [← card_image_iff.mpr inj]
  apply card_le_card
  intro r hr
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hr
  refine mem_filter.mpr ⟨mem_image_of_mem R (cond b hb).1,
    by rw [sources hb,E hb],?_⟩
  have one (x y : V) (ne : b x ≠ u) (e : b x = b y) : x = y := by
    have bound := thin (b x) ne
    rw [← E hb] at bound
    exact card_le_one.mp bound x (mem_filter.mpr ⟨mem_univ _,rfl⟩)
      y (mem_filter.mpr ⟨mem_univ _,e.symm⟩)
  have extend (x y : V) (ne : b x ≠ u) (l : b x < b y) : x ∉ high (R b) := by
    induction y using WellFounded.induction (measure (fun v => (b v).val)).wf with
    | h y ih =>
      obtain ⟨z,hz,eq⟩ := next hb y (lt_of_le_of_lt (least _ (P hb x)) l).ne'
      have lt' : (b x).val < (b y).val := l
      rcases (show b x ≤ b z from (show (b x).val ≤ (b z).val by omega)).eq_or_lt with he|hl
      · exact fun h => (snk _ _).mp h y ((one x z ne he).symm ▸ hz)
      exact ih z (show (b z).val < (b y).val from hz.2) hl
  obtain ⟨x,hx⟩ := other hb
  obtain ⟨v,_,hv⟩ := exists_max_image univ b ⟨x,mem_univ _⟩
  have ne := ((lt_of_le_of_ne (least _ (P hb x)) hx.symm).trans_le (hv x (mem_univ _))).ne'
  rw [sources hb]
  apply Nat.le_antisymm
  · apply card_le_one.mpr
    intro a ha w hw
    obtain ⟨ta,na⟩ := mem_sdiff.mp ha
    obtain ⟨tw,nw⟩ := mem_sdiff.mp hw
    have la : b a ≠ u := fun h => na (mem_filter.mpr ⟨mem_univ _,h⟩)
    have lw : b w ≠ u := fun h => nw (mem_filter.mpr ⟨mem_univ _,h⟩)
    rcases lt_trichotomy (b a) (b w) with h|h|h
    · exact (extend a w la h ta).elim
    · exact one a w la h
    exact (extend w a lw h tw).elim
  · exact card_pos.mpr ⟨v,mem_sdiff.mpr ⟨(snk _ _).mpr (
      fun y h => (hv y (mem_univ _)).not_gt h.2),fun h => ne (mem_filter.mp h).2⟩⟩

-- A nonzero off-diagonal term costs some room beyond the first colour.
lemma room {n : ℕ} (I : Finset (Fin n)) {t : ℕ} (ht : t ≤ n)
    (u : Fin n) (hu : u ∈ I) (least : ∀ i ∈ I, u ≤ i)
    (d z : Fin n →₀ ℕ) (hz : (∀ i ∉ I, z i = 0) ∧ AntitoneOn z (I : Set (Fin n)) ∧
        (∑ i ∈ I, z i) = t) (ne : z ≠ d)
    (he : 0 < ((univ.filter fun f : Fin n → Finset (Fin n) =>
      ∀ r, f r ⊆ I ∧ (f r).card = (I.filter fun i => r.val < z i).card).filter fun f =>
      (∑ r, ∑ i ∈ f r, Finsupp.single i (1 : ℕ)) = d).card) : d u < t := by
  by_contra! h
  have p := OMA.R_arxiv_2509_02841_c2_R2_H2_R1_H2_R1.triangular I t ht d z hz
  have row (j : Fin n) (hj : j ∈ I) : ∑ i ∈ I.filter (· ≤ j), z i ≤ ∑ i ∈ I.filter (· ≤ j), d i := by
    refine le_trans ?_ (single_le_sum (f:=fun i => d i) (fun _ _ => Nat.zero_le _)
      (mem_filter.mpr ⟨hu,least j hj⟩))
    apply le_trans _ h
    rw [← hz.2.2]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have heq := (p (sum_le_sum row)).trans (if_neg ne)
  exact (Nat.ne_of_gt he) heq

set_option maxHeartbeats 430000 in
theorem main : H1 → H2 → H3 → OMA.R_arxiv_2509_02841_c2_R2_H2_R1_H2_R1.H2 := by
  intro plain project rest n I hI V _ e a ha G N A L S M P C D R B g hg term k F hF
  have ht : ∀ x y, ¬ (g x < g y ∧ (∀ v, g v ≤ g x ∨ g y ≤ g v) ∧
      (univ.filter fun v => N g x v ≠ N g y v).card ≤ 1) := term
  have sym : ∀ x y, N g x y → N g y x := fun _ _ h => ⟨h.2,h.1⟩
  have same : ∀ x y, g x = g y → N g x y := by
    intro x y he
    simp [N,he]
  have bound : Fintype.card V ≤ n := by simpa using Fintype.card_le_of_injective e e.injective
  obtain ⟨h,hh⟩ := plain n I hI V e a ha g hg ht k F hF
  have ident (d : P) : #((S g k).filter fun c => C c = d) = ∑ z ∈ F, B d z * h z := hh d
  refine ⟨h,fun d hd => ⟨ident d,?_⟩⟩
  have ad := (hF d).mp hd
  by_cases pay : ∃ z ∈ F, z ≠ d ∧ 0 < B d z ∧ 0 < h z
  case neg =>
    have one : B d d = 1 :=
      (OMA.R_arxiv_2509_02841_c2_R2_H2_R1_H2_R1.triangular I _ bound d d ad
        (le_refl _)).trans (if_pos rfl)
    have he := ident d
    rw [sum_eq_single_of_mem d hd,one,one_mul] at he
    · rw [← he]
      apply card_le_card
      intro c hc
      obtain ⟨hc,eq,_⟩ := mem_filter.mp hc
      exact mem_filter.mpr ⟨hc,eq⟩
    intro z hz hn
    by_cases b : 0 < B d z
    · have h0 := Nat.eq_zero_of_not_pos fun p => pay ⟨z,hz,hn,b,p⟩
      rw [h0,mul_zero]
    rw [Nat.eq_zero_of_not_pos b,zero_mul]
  by_cases heavy : ∃ i ∈ I, ∃ j ∈ I, i < j ∧ 1 < d j
  · exact rest n I hI V e a ha g hg ht k F hF h hh d hd heavy pay
  obtain ⟨z,hz,ne,hb,_⟩ := pay
  have nonempty : I.Nonempty := by
    by_contra h0
    have e0 := not_nonempty_iff_eq_empty.mp h0
    apply ne
    ext i
    rw [((hF _).mp hz).1 i (by simp [e0]),ad.1 i (by simp [e0])]
  obtain ⟨u,hu,le⟩ := exists_min_image I id nonempty
  have least : ∀ i ∈ I, u ≤ i := le
  have thin (i) (ni : i ≠ u) : d i ≤ 1 := by
    by_cases hi : i ∈ I
    · exact le_of_not_gt fun l => heavy ⟨u,hu,i,hi,lt_of_le_of_ne (least i hi) ni.symm,l⟩
    rw [ad.1 i hi]; decide
  have lt := room I bound u hu least d z ((hF _).mp hz) ne hb
  by_cases some : ((S g k).filter fun c => C c = d ∧ M g c).Nonempty
  · have pal : ∀ c ∈ S g k, ∀ x, c x ∈ I := by
      intro c hc
      exact (mem_filter.mp hc).2.1
    have link := hook_injection I hI (N g) sym (S g k) pal u hu least d thin lt
    obtain ⟨arc,pos,l⟩ := link ((S g k).filter fun c => C c = d ∧ M g c) (fun c hc => ⟨(mem_filter.mp hc).1,(mem_filter.mp hc).2⟩) some
    let U := fun Q : V → V → Prop => univ.filter fun c : V → Fin n =>
      (∀ x, c x ∈ I) ∧ (∀ x y, x ≠ y ∧ Q x y → c x ≠ c y) ∧
      (∀ x y, e x < e y → g x = g y → c x < c y) ∧
      (∑ x, ∑ y, if e x < e y ∧ (x ≠ y ∧ Q x y) ∧ c y < c x then 1 else 0) = k
    have eq : U (N g) = S g k := by
      ext c
      simp only [U,S,mem_filter,mem_univ,true_and]
      refine and_congr_right fun _ => ?_
      refine and_congr_right fun _ => ?_
      refine and_congr_right fun _ => ?_
      apply iff_of_eq
      apply congrArg (fun i : ℕ => i = k)
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      split <;> rfl
    have old (w : P) : #((U (N g)).filter fun c => C c = w) = ∑ z ∈ F, B w z * h z := by
      rw [eq,ident]
    rw [← eq] at l
    rw [← eq]
    exact l.trans (project n I V e g (N g) sym same k F hF h old arc u hu least d hd thin pos lt)
  rw [not_nonempty_iff_eq_empty.mp some,card_empty]
  exact Nat.zero_le _

end OMA.R_arxiv_2509_02841_c2_R2_H2_R1_H2_R1_H2_R1
