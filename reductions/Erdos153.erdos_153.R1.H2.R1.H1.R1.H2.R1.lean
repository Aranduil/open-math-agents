import OMAReductions.R_Erdos153_erdos_153_R1_H2_R1_H1_R1

-- Reduction Erdos153.erdos_153.R1.H2.R1.H1.R1.H2.R1
-- Credit: @kumagi

/-!
Finite endpoint localization for Erdős 153, inspired by Yu Leon Liu,
Erdős #153: Asymptotically maximum case (corrected note).
We test the convolution of A and an interval against two levels and
sum the energy of clipped gaps across disjoint dyadic windows.
-/

namespace OMA.R_Erdos153_erdos_153_R1_H2_R1_H1_R1_H2_R1

open Finset
open scoped Pointwise

/-- Near-minimal diameter. Proved below. -/
def H1 : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    let Q := 8 * 2^(36 * 2^r)
    ∀ n : ℕ, 4 * Q^2 ≤ n → ∀ (A : Finset ℕ) (hA : A.Nonempty),
    A.card = n → IsSidon (A : Set ℕ) →
    Q * (A.max' hA - A.min' hA) ≤ (Q+1)*n^2 →
    2 ^ r * (n * (n + 1) / 2) ≤
      ∑ i : Fin ((A + A).card - 1),
        (((A + A).orderIsoOfFin rfl ⟨i.1 + 1, by omega⟩ : ℕ) -
         ((A + A).orderIsoOfFin rfl ⟨i.1, by omega⟩ : ℕ)) ^ 2

/-- Intermediate diameter with crowding at both endpoints.
The density multiplier C may be chosen as large as needed for each r. -/
def H2 : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    let Q := 8 * 2^(36 * 2^r)
    ∃ C : ℕ, 3 ≤ C ∧
    let R := 8 * 2^(4*C^2 * 2^r)
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Finset ℕ) (hA : A.Nonempty),
    A.card = n → IsSidon (A : Set ℕ) →
    (Q+1)*n^2 < Q * (A.max' hA - A.min' hA) →
    4 * (A.max' hA - A.min' hA) < (Nat.sqrt (2 ^ r) + 1) * n * (n + 1) →
    (∃ X : ℕ, n^2 ≤ R * X ∧ 2*X ≤ n^2 ∧
      C*X < n * (A.filter fun a => a ≤ A.min' hA + X).card) →
    (∃ X : ℕ, n^2 ≤ R * X ∧ 2*X ≤ n^2 ∧
      C*X < n * (A.filter fun a => A.max' hA ≤ a + X).card) →
    2 ^ r * (n * (n + 1) / 2) ≤
      ∑ i : Fin ((A + A).card - 1),
        (((A + A).orderIsoOfFin rfl ⟨i.1 + 1, by omega⟩ : ℕ) -
         ((A + A).orderIsoOfFin rfl ⟨i.1, by omega⟩ : ℕ)) ^ 2

/- Off-diagonal collisions are determined by the two translation indices. -/
set_option maxHeartbeats 800000 in
lemma collisions (A : Finset ℕ) (hA : A.Nonempty) (sid : IsSidon (A : Set ℕ))
    (L : ℕ) :
    let P := A ×ˢ range L
    let s := fun z : ℕ × ℕ => z.1 - A.min' hA + z.2
    let I := range (A.max' hA - A.min' hA + L)
    ∑ t ∈ I, ((P.filter fun z => s z = t).card)^2 ≤ A.card * L + L^2 := by
  intro P s I
  let C := (P ×ˢ P).filter fun z => s z.1 = s z.2
  have maps (z) (hz : z ∈ P) : s z ∈ I := by
    obtain ⟨a,b⟩ := mem_product.mp hz
    have := A.le_max' z.1 a
    have := mem_range.mp b
    apply mem_range.mpr
    unfold s
    omega
  have count : (∑ t ∈ I, ((P.filter fun z => s z = t).card)^2) = C.card := by
    let f := fun t => (P.filter fun z => s z = t).card
    calc
      _ = ∑ z ∈ P, f (s z) := by
        rw [← sum_fiberwise_of_maps_to' maps f]
        simp [f,pow_two]
      _ = C.card := by
        unfold C
        conv => rhs; rw [card_eq_sum_ones, sum_filter, sum_product]
        apply sum_congr rfl
        intro z _
        unfold f
        rw [card_eq_sum_ones, sum_filter]
        exact sum_congr rfl fun w _ => by simp only [eq_comm]
  rw [count,← card_filter_add_card_filter_not (s := C) (fun z => z.1.2 = z.2.2)]
  apply Nat.add_le_add
  · have size : P.card = A.card * L := by simp [P]
    rw [← size]
    refine card_le_card_of_injOn Prod.fst (fun z hz =>
      (mem_product.mp (mem_filter.mp (mem_filter.mp hz).1).1).1) ?_
    rintro ⟨⟨a,i⟩,⟨b,j⟩⟩ h ⟨⟨c,k⟩,⟨d,l⟩⟩ g eq
    simp only [mem_coe,mem_filter,C,P,mem_product,s,Prod.mk.injEq] at h g eq ⊢
    have := A.min'_le b h.1.1.2.1
    have := A.min'_le d g.1.1.2.1
    omega
  · have size : (range L ×ˢ range L).card = L^2 := by simp [pow_two]
    rw [← size]
    refine card_le_card_of_injOn (fun z => (z.1.2,z.2.2)) ?_ ?_
    · intro z hz
      have h := mem_product.mp (mem_filter.mp (mem_filter.mp hz).1).1
      exact mem_product.mpr ⟨(mem_product.mp h.1).2,(mem_product.mp h.2).2⟩
    rintro ⟨⟨a,i⟩,⟨b,j⟩⟩ h ⟨⟨c,k⟩,⟨d,l⟩⟩ g eq
    simp only [mem_coe,mem_filter,C,P,mem_product,s,Prod.mk.injEq] at h g eq ⊢
    have ha := h.1.1.1.1
    have hb := h.1.1.2.1
    have hc := g.1.1.1.1
    have hd := g.1.1.2.1
    have := A.min'_le a ha
    have := A.min'_le b hb
    have := A.min'_le c hc
    have := A.min'_le d hd
    have := sid a ha c hc d hd b hb (by omega)
    omega

/-- Comparing with height 2Q on the prefix and height Q elsewhere. -/
lemma test (I J : Finset ℕ) (sub : J ⊆ I) (f : ℕ → ℕ) (Q : ℕ) :
    2*Q*(∑ t ∈ I, f t) + 2*Q*(∑ t ∈ J, f t) ≤
    (∑ t ∈ I, f t ^ 2) + Q^2*I.card + 3*Q^2*J.card := by
  have h (S : Finset ℕ) (b : ℕ) :
      2*b*(∑ t ∈ S, f t) ≤ (∑ t ∈ S, f t ^ 2) + b^2*S.card := by
    have a := sum_le_sum (s := S) (fun i _ => two_mul_le_add_sq b (f i))
    rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at a
    rwa [mul_comm (b^2),add_comm _ (S.card * b^2)]
  have a := h (I \ J) Q
  have b := h J (2*Q)
  rw [← sum_sdiff sub,← sum_sdiff sub,← card_sdiff_add_card_eq_card sub]
  nlinarith only [a,b]

set_option maxHeartbeats 800000 in
lemma prefixEstimate (A : Finset ℕ) (hA : A.Nonempty) (sid : IsSidon (A : Set ℕ))
    (n Q X : ℕ) (hc : A.card = n) (hq : 0 < Q) (hn : 4*Q^2 ≤ n) :
    Q*(n^2 + 2*n*(A.filter fun a => a ≤ A.min' hA + X).card) ≤
      Q*(A.max' hA - A.min' hA + 3*X) + 2*n^2 := by
  let L := Q*n
  let D := A.max' hA - A.min' hA
  let P := A ×ˢ range L
  let s := fun z : ℕ × ℕ => z.1 - A.min' hA + z.2
  let I := range (D+L)
  let J := range (min (X+L) (D+L))
  let F := fun t => (P.filter fun z => s z = t).card
  let U := A.filter fun a => a ≤ A.min' hA + X
  have maps (z) (hz : z ∈ P) : s z ∈ I := by
    obtain ⟨ha,hi⟩ := mem_product.mp hz
    have := A.le_max' z.1 ha
    have := mem_range.mp hi
    apply mem_range.mpr
    unfold s D
    omega
  have all : ∑ t ∈ I, F t = n*L := by
    rw [← show P.card = n*L by simp [P,hc]]
    exact (card_eq_sum_card_fiberwise maps).symm
  have pref : U.card*L ≤ ∑ t ∈ J, F t := by
    unfold F
    rw [sum_card_fiberwise_eq_card_filter, ← show (U ×ˢ range L).card = U.card*L by simp]
    apply card_le_card
    intro z hz
    obtain ⟨ha,hi⟩ := mem_product.mp hz
    obtain ⟨ha',le⟩ := mem_filter.mp ha
    have hp : z ∈ P := mem_product.mpr ⟨ha',hi⟩
    refine mem_filter.mpr ⟨hp,mem_range.mpr (lt_min ?_ (mem_range.mp (maps z hp)))⟩
    have := mem_range.mp hi
    unfold s
    omega
  have h := test I J (range_mono (min_le_right _ _)) F Q
  have upper : ∑ t ∈ I, F t ^ 2 ≤ n*L + L^2 := by
    rw [← hc]
    exact collisions A hA sid L
  have jle : J.card ≤ X+L := by simp [J]
  have ile : I.card = D+L := card_range _
  rw [all,ile] at h
  have est : 2*Q*(n*L) + 2*Q*(U.card*L) ≤
      n*L + L^2 + Q^2*(D+L) + 3*Q^2*(X+L) :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ pref) _).trans
      (h.trans (Nat.add_le_add (Nat.add_le_add_right upper _) (Nat.mul_le_mul_left _ jle)))
  change Q*(n^2 + 2*n*U.card) ≤ Q*(D+3*X) + 2*n^2
  apply Nat.le_of_mul_le_mul_left _ hq
  unfold L at est
  nlinarith only [est,Nat.mul_le_mul_left (Q*n) hn]

/-- One dyadic shell. Clip each gap at both boundaries. This avoids
an error term even if a single gap crosses many shells. -/
lemma shell (s : ℕ → ℕ) (hs : Monotone s) (t a X n B : ℕ)
    (hx : 0 < X) (first : s 0 ≤ a) (last : a + 2*X ≤ s t)
    (few : n^2 * ((range t).filter fun i => s i < a + 2*X).card ≤ B*X^2) :
    let E := fun Y => ∑ i ∈ range t, (min (s (i+1)) (a+Y) - min (s i) (a+Y))^2
    n^2 + B * E X ≤ B * E (2*X) := by
  intro E
  let f := fun i => min (s i - (a+X)) X
  let g := fun i => f (i+1) - f i
  let I := (range t).filter fun i => s i < a+2*X
  have mono : Monotone f := fun i j h => min_le_min (Nat.sub_le_sub_right (hs h) _) le_rfl
  have length : ∑ i ∈ I, g i = X := by
    have e : ∑ i ∈ I, g i = ∑ i ∈ range t, g i := by
      apply sum_subset (filter_subset _ _)
      intro i hi no
      have hh := hs (Nat.le_succ i)
      simp only [mem_filter,hi,true_and,not_lt] at no
      unfold g f
      omega
    rw [e]
    unfold g
    rw [sum_range_tsub mono]
    unfold f
    omega
  have cauchy : X^2 ≤ I.card * ∑ i ∈ range t, g i ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := I) (f := g)
    rw [length,Nat.cast_id] at h
    exact h.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _)))
  have low : n^2 ≤ B * ∑ i ∈ range t, g i ^ 2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < X^2 by positivity)
    change n^2 * I.card ≤ B*X^2 at few
    nlinarith only [Nat.mul_le_mul_left (n^2) cauchy,
      Nat.mul_le_mul_right (∑ i ∈ range t, g i ^ 2) few]
  have split : (∑ i ∈ range t, g i ^ 2) + E X ≤ E (2*X) := by
    unfold E
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have h := hs (Nat.le_succ i)
    have e : min (s (i+1)) (a+2*X) - min (s i) (a+2*X) =
        g i + (min (s (i+1)) (a+X) - min (s i) (a+X)) := by
      unfold g f
      omega
    rw [e]
    nlinarith
  have total := Nat.mul_le_mul_left B split
  rw [mul_add] at total
  omega

lemma scales (s : ℕ → ℕ) (hs : Monotone s) (t a n Q L B : ℕ)
    (hq : Q = 8*2^L) (hn : 4*Q^2 ≤ n)
    (first : s 0 ≤ a) (last : a + n^2 ≤ s t)
    (few : ∀ X : ℕ, n^2 ≤ Q*X → 4*X ≤ n^2 →
      n^2 * ((range t).filter fun i => s i < a + 2*X).card ≤ B*X^2) :
    L*n^2 ≤ B * ∑ i ∈ range t, (s (i+1) - s i)^2 := by
  let w := n^2 / Q + 1
  have qp : 0 < Q := hq.symm ▸ (by positivity : 0 < 8*2^L)
  have qn : Q ≤ n^2 := by
    have q1 : Q ≤ Q^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left Q qp
    have n1 : n ≤ n^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left n (by omega)
    omega
  have low : n^2 ≤ Q*w := by
    have h := Nat.mod_add_div (n^2) Q
    have := Nat.mod_lt (n^2) qp
    unfold w
    rw [mul_add,mul_one]
    omega
  have high : 4*(2^L*w) ≤ n^2 := by
    have d := Nat.mul_div_le (n^2) Q
    have e : Q*w ≤ n^2+Q := by unfold w; rw [mul_add,mul_one]; omega
    rw [hq] at e
    nlinarith
  let E := fun Y => ∑ i ∈ range t, (min (s (i+1)) (a+Y) - min (s i) (a+Y))^2
  have step (j : ℕ) (hj : j ≤ L) : j*n^2 ≤ B * E (2^j*w) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have le : j ≤ L := by omega
      have top := (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right w
        (Nat.pow_le_pow_right (by decide : 0 < 2) le))).trans high
      have bot := low.trans (Nat.mul_le_mul_left Q
        (Nat.le_mul_of_pos_left w (by positivity : 0 < 2^j)))
      have pos : 0 < 2^j*w := by unfold w; positivity
      have b : n^2 + B*E (2^j*w) ≤ B*E (2*(2^j*w)) :=
        shell s hs t a _ n B pos first (by omega) (few _ bot top)
      rw [pow_succ' 2 j,mul_assoc 2 (2^j) w,Nat.succ_mul]
      have := ih le
      omega
  apply (step L le_rfl).trans
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro i _
  apply Nat.pow_le_pow_left
  omega

set_option maxHeartbeats 900000 in
lemma spread (r n Q C : ℕ) (hq : Q = 8*2^((4*C^2)*2^r)) (hn : 4*Q^2 ≤ n) (hc : 3 ≤ C)
    (A : Finset ℕ) (hA : A.Nonempty)
    (wide : n^2 ≤ 2*(A.max' hA - A.min' hA))
    (uniform : (∀ X : ℕ, n^2 ≤ Q*X → 2*X ≤ n^2 →
        n * (A.filter fun a => a ≤ A.min' hA + X).card ≤ C*X) ∨
      (∀ X : ℕ, n^2 ≤ Q*X → 2*X ≤ n^2 →
        n * (A.filter fun a => A.max' hA ≤ a + X).card ≤ C*X)) :
    2 ^ r * (n * (n + 1) / 2) ≤
      ∑ i : Fin ((A + A).card - 1),
        (((A + A).orderIsoOfFin rfl ⟨i.1 + 1, by omega⟩ : ℕ) -
         ((A + A).orderIsoOfFin rfl ⟨i.1, by omega⟩ : ℕ)) ^ 2 := by
  let a := A.min' hA
  let b := A.max' hA
  let Z := A+A
  have aa : a+a ∈ Z := add_mem_add (min'_mem A hA) (min'_mem A hA)
  have bb : b+b ∈ Z := add_mem_add (max'_mem A hA) (max'_mem A hA)
  have nz : 0 < Z.card := card_pos.mpr ⟨_,aa⟩
  let t := Z.card - 1
  let ix := fun i : ℕ => (⟨min i t,by unfold t; omega⟩ : Fin Z.card)
  let s := fun i => Z.orderEmbOfFin rfl (ix i)
  have sm : Monotone s := by
    intro i j le
    exact (Z.orderEmbOfFin rfl).monotone (show ix i ≤ ix j from
      Fin.mk_le_mk.mpr (min_le_min le le_rfl))
  have idx (i) (h : i ≤ t) : ix i = ⟨i,by unfold t at h; omega⟩ :=
    Fin.ext (min_eq_left h)
  have fst : s 0 ≤ a+a := by
    unfold s
    rw [idx 0 (by omega),orderEmbOfFin_zero rfl nz]
    exact min'_le _ _ aa
  have lst : a+a+n^2 ≤ s t := by
    have e : b+b ≤ s t := by
      unfold s
      rw [idx t le_rfl,orderEmbOfFin_last rfl nz]
      exact le_max' _ _ bb
    change n^2 ≤ 2*(b-a) at wide
    have le : a ≤ b := min'_le _ _ (max'_mem A hA)
    omega
  have core : (4*C^2)*2^r*n^2 ≤ (4*C^2)*∑ i ∈ range t, (s (i+1) - s i)^2 := by
    rcases uniform with uniform|uniform
    · apply scales s sm t (a+a) n Q _ _ hq hn fst lst
      intro X low high
      let U := A.filter fun x => x ≤ a + 2*X
      let J := (range t).filter fun i => s i < a+a+2*X
      have sub : J.card ≤ (U+U).card := by
        refine card_le_card_of_injOn s ?_ ?_
        · intro i hi
          have lt : s i < a+a+2*X := (mem_filter.mp hi).2
          obtain ⟨x,hx,y,hy,e⟩ := mem_add.mp (show s i ∈ A+A from orderEmbOfFin_mem Z rfl (ix i))
          have ax : a ≤ x := min'_le A _ hx
          have ay : a ≤ y := min'_le A _ hy
          exact mem_add.mpr ⟨x,mem_filter.mpr ⟨hx,by omega⟩,y,mem_filter.mpr ⟨hy,by omega⟩,e⟩
        · intro i hi j hj eq
          have ih := (mem_range.mp (mem_filter.mp hi).1).le
          have jh := (mem_range.mp (mem_filter.mp hj).1).le
          have e := (Z.orderEmbOfFin rfl).injective eq
          rw [idx i ih,idx j jh] at e
          exact congrArg Fin.val e
      have u : n*U.card ≤ C*(2*X) := uniform (2*X)
        (low.trans (Nat.mul_le_mul_left _ (by omega))) (by omega)
      apply (Nat.mul_le_mul_left _ (sub.trans card_add_le)).trans
      nlinarith only [Nat.pow_le_pow_left u 2]
    · let u := fun i => b+b - s (t-i)
      have hs : Monotone u := fun i j h => Nat.sub_le_sub_left (sm (Nat.sub_le_sub_left h _)) _
      have bd (j : ℕ) : s j ≤ b+b := by
        obtain ⟨x,hx,y,hy,e⟩ := mem_add.mp (show s j ∈ A+A from orderEmbOfFin_mem Z rfl (ix j))
        rw [← e]
        exact Nat.add_le_add (le_max' _ _ hx) (le_max' _ _ hy)
      have ini : u 0 ≤ 0 := by
        have e : b+b ≤ s t := by
          unfold s
          rw [idx t le_rfl,orderEmbOfFin_last rfl nz]
          exact le_max' _ _ bb
        unfold u
        rw [Nat.sub_zero]
        omega
      have fin : 0+n^2 ≤ u t := by
        have := bd t
        unfold u
        rw [Nat.sub_self]
        omega
      have eq : (∑ i ∈ range t, (u (i+1) - u i)^2) =
          ∑ i ∈ range t, (s (i+1) - s i)^2 := by
        rw [← sum_range_reflect (fun i => (s (i+1) - s i)^2) t]
        refine sum_congr rfl ?_
        intro i hi
        have := mem_range.mp hi
        have h := bd (t-i)
        unfold u
        rw [show t-(i+1) = t-1-i by omega,show t-1-i+1 = t-i by omega]
        congr 1
        omega
      rw [← eq]
      apply scales u hs t 0 n Q _ _ hq hn ini fin
      intro X low high
      let U := A.filter fun x => b ≤ x + 2*X
      let J := (range t).filter fun i => u i < 0+2*X
      have sub : J.card ≤ (U+U).card := by
        refine card_le_card_of_injOn (fun i => s (t-i)) ?_ ?_
        · intro i hi
          have lt : b+b-s (t-i) < 0+2*X := (mem_filter.mp hi).2
          obtain ⟨x,hx,y,hy,e⟩ := mem_add.mp
            (show s (t-i) ∈ A+A from orderEmbOfFin_mem Z rfl (ix (t-i)))
          have ax : x ≤ b := le_max' A _ hx
          have ay : y ≤ b := le_max' A _ hy
          exact mem_add.mpr ⟨x,mem_filter.mpr ⟨hx,by omega⟩,y,mem_filter.mpr ⟨hy,by omega⟩,e⟩
        · intro i hi j hj eq'
          have ih := mem_range.mp (mem_filter.mp hi).1
          have jh := mem_range.mp (mem_filter.mp hj).1
          have e := (Z.orderEmbOfFin rfl).injective eq'
          rw [idx (t-i) (by omega),idx (t-j) (by omega)] at e
          have ee : t-i = t-j := congrArg Fin.val e
          omega
      have m : n*U.card ≤ C*(2*X) := uniform (2*X)
        (low.trans (Nat.mul_le_mul_left _ (by omega))) (by omega)
      apply (Nat.mul_le_mul_left _ (sub.trans card_add_le)).trans
      nlinarith only [Nat.pow_le_pow_left m 2]
  have target : 2^r * (n*(n+1)/2) ≤ ∑ i ∈ range t, (s (i+1) - s i)^2 := by
    have u : n ≤ n^2 := by
      have : 0 < Q := by rw [hq]; positivity
      rw [pow_two]
      exact Nat.le_mul_of_pos_left n (by nlinarith)
    have bnd : n*(n+1)/2 ≤ n^2 := by rw [mul_add,mul_one,← pow_two]; omega
    apply (Nat.mul_le_mul_left _ bnd).trans
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*C^2 by positivity)
    nlinarith only [core]
  rw [← Fin.sum_univ_eq_sum_range (fun i => (s (i+1) - s i)^2)] at target
  apply target.trans
  apply sum_le_sum
  intro i _
  have hi : i.val < t := i.isLt
  unfold s
  rw [idx (i.val+1) (by omega),idx i.val hi.le]
  exact le_rfl

/-- Unconditional near-extremal estimate with an explicit threshold. -/
theorem near : H1 := by
  intro r _ Q n hn A hA hc sid hd
  have hq : Q = 8*2^(36*2^r) := rfl
  have large : 8 ≤ Q := by
    rw [hq]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have est := prefixEstimate A hA sid n Q 0 hc (by omega) hn
  have wide : n^2 ≤ 2*(A.max' hA - A.min' hA) := by
    by_contra! h
    have lt := Nat.mul_lt_mul_of_pos_left h (show 0 < Q by omega)
    nlinarith only [lt,est,Nat.mul_le_mul_right (n^2) large,
      Nat.zero_le (Q*n*(A.filter fun a => a ≤ A.min' hA + 0).card)]
  apply spread r n Q 3 hq hn (by decide) A hA wide
  left
  intro X low _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*Q by omega)
  have e := prefixEstimate A hA sid n Q X hc (by omega) hn
  nlinarith only [e,hd,low]

theorem main : H1 → H2 → OMA.R_Erdos153_erdos_153_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 r hr
  let Q := 8*2^(36*2^r)
  have hq : 0 < Q := by unfold Q; positivity
  obtain ⟨C,hc3,N,hN⟩ := h2 r hr
  let R := 8*2^(4*C^2 * 2^r)
  refine ⟨max N (max (4*Q^2) (4*R^2)),?_⟩
  intro n hn A hA hc sid d
  by_cases close : Q*(A.max' hA - A.min' hA) ≤ (Q+1)*n^2
  · exact h1 r hr n (show 4*Q^2 ≤ n by omega) A hA hc sid close
  have wide : n^2 ≤ 2*(A.max' hA - A.min' hA) := by
    apply Nat.le_of_mul_le_mul_left _ hq
    nlinarith
  by_cases left : ∃ X : ℕ, n^2 ≤ R*X ∧ 2*X ≤ n^2 ∧
      C*X < n * (A.filter fun a => a ≤ A.min' hA + X).card
  · by_cases right : ∃ X : ℕ, n^2 ≤ R*X ∧ 2*X ≤ n^2 ∧
        C*X < n * (A.filter fun a => A.max' hA ≤ a + X).card
    · exact hN n (by omega) A hA hc sid (lt_of_not_ge close) d left right
    exact spread r n R C rfl (by omega) hc3 A hA wide
      (Or.inr fun X low high => le_of_not_gt fun e => right ⟨X,low,high,e⟩)
  exact spread r n R C rfl (by omega) hc3 A hA wide
    (Or.inl fun X low high => le_of_not_gt fun e => left ⟨X,low,high,e⟩)

end OMA.R_Erdos153_erdos_153_R1_H2_R1_H1_R1_H2_R1
