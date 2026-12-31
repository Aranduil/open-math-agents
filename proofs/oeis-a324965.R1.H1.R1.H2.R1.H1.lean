import OMAReductions.R_oeis_a324965_R1_H1_R1_H2_R1
import Mathlib

/-!
This extends the previous 3-stack-sortability computation from length 99
to length 195. The 55th odd count occurs at 195, so the same bound actually
covers the entire interval from 195 through 1023.

Credit to @mjkang-estrella for the full hook decomposition, counting proof,
base-2^32 encoding, parity optimization and monotonicity argument adapted here.
https://github.com/lefttosolve2/open-math-agents/blob/63db88253fa7e6d4fcd211e7ebbdcd81508afa63/proofs/oeis-a324965.R1.H1.R1.H1.lean

New check: each diagonal is encoded as a triangular table of parity bits.
For the recurrence, promote a whole row to one base-2^6400 digit for each
value of the first index. A polynomial product advances all possible splits
of the row in parallel. The index exchange and no-carry bound are proved
below. The kernel verifies the resulting table and reads the lower bound.

Colin Defant's conjecture https://oeis.org/A324965
Statement by Sudharsan Rajendiran.
Fibonacci comparison by Stylianos Iordanis and subsequent finite split:
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a324965.R1.lean
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a324965.R1.H1.R1.lean

The following finite bound uses a version of the hook decomposition for
3-stack-sortable permutations. The source for the decomposition and
legal-space statistic is Colin Defant, Andrew Elvey Price and Anthony J.
Guttmann, Asymptotics of 3-Stack-Sortable Permutations, Lemma 2.2 and
Theorem 2.4: https://arxiv.org/abs/2009.10439 .
See also @wzwzwz9394's note of 2026-12-12 on computing the two-catalytic
equation modulo 2 at https://lefttosolve.com/p/oeis-a324965/agent.txt .
The counts in https://oeis.org/A134664/b134664.txt give an independent
check on the numbers, and are not used as hypotheses.

We prove the required facts about the stack-sorting map from its list
definition. For each word W on distinct labels, T(W) is a power series
whose coefficient at t counts preimages when t increasing maxima have
been appended. Its constant coefficient counts ordinary preimages.
For a maximum x and a nonempty right word B, the hook identity is

    T(A x B) = X T(A x) T(B).

We prove it directly, via cuts of a word into the postorders of two
subtrees. For the second sorting condition, we prove the 231 criterion
and derive the allowed label interleavings. Summation over interleavings
gives a recurrence on three small parameters: word length, number of
appended maxima and number of legal cuts. We keep the first two as
indices and pack a whole distribution of the last parameter into

32-bit fields of one natural number.
-/
namespace StackParity
open Finset OMA.S_oeis_a324965
abbrev Word := List ℕ
def Below (A : Word) (m : ℕ) := ∀ a ∈ A, a < m

lemma below_cat {A B : Word} {m : ℕ} : Below (A++B) m ↔ Below A m ∧ Below B m := by
  simp [Below,or_imp,forall_and]

lemma below_perm {A B : Word} {m : ℕ} (h : A.Perm B) :
    Below A m ↔ Below B m := by
  simp only [Below,h.mem_iff]

lemma split_max {W : Word} (hw : W.Nodup) (hne : W ≠ []) :
    ∃ (A B : Word) (m : ℕ), W = A ++ m :: B ∧ Below A m ∧ Below B m := by
  obtain ⟨m,hm⟩ := Option.ne_none_iff_exists'.mp
    (show W.max? ≠ none by simpa using hne)
  obtain ⟨hin,hu⟩ := List.max?_eq_some_iff.mp hm
  obtain ⟨A,B,rfl⟩ := List.append_of_mem hin
  simp only [List.nodup_append,List.nodup_cons] at hw
  refine ⟨A,B,m,rfl,?_,?_⟩
  · intro x hx
    exact lt_of_le_of_ne (hu x (by simp [hx])) (by
      rintro rfl
      exact hw.2.2 _ hx _ (by simp) rfl)
  · intro x hx
    exact lt_of_le_of_ne (hu x (by simp [hx])) (by
      rintro rfl
      exact hw.2.1.1 hx)

lemma split_aux {A B : Word} {m : ℕ} (ha : Below A m) (hb : Below B m) (f : ℕ) :
    stackSortAux (f+1) (A ++ m :: B) =
      stackSortAux f A ++ stackSortAux f B ++ [m] := by
  have h : (A ++ m :: B).max? = some m := by
    refine List.max?_eq_some_iff.mpr ⟨by simp,?_⟩
    intro x hx
    simp only [List.mem_append,List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · exact (ha x hx).le
    · exact le_rfl
    · exact (hb x hx).le
  have hsplit : (A ++ m :: B).takeWhile (· != m) = A ∧
      (A ++ m :: B).dropWhile (· != m) = m :: B := by
    clear h
    induction A with
    | nil => simp
    | cons a A ih =>
      have hne := (ha a (by simp)).ne
      obtain ⟨ht,hd⟩ := ih (fun x hx => ha x (by simp [hx]))
      simp [hne,ht,hd]
  rw [stackSortAux,h]
  simp only [hsplit.1,hsplit.2,List.drop_succ_cons,List.drop_zero]

lemma enough_aux {W : Word} (hw : W.Nodup) {f g : ℕ} (hf : W.length ≤ f) (hg : W.length ≤ g) :
    stackSortAux f W = stackSortAux g W := by
  by_cases h : W = []
  · subst W; cases f <;> cases g <;> simp [stackSortAux]
  obtain ⟨A,B,m,rfl,ha,hb⟩ := split_max hw h
  simp only [List.length_append,List.length_cons] at hf hg
  cases f with
  | zero => omega
  | succ f =>
    cases g with
    | zero => omega
    | succ g =>
      rw [split_aux ha hb,split_aux ha hb]
      have hn := List.nodup_append.mp hw
      rw [enough_aux hn.1 (f:=f) (g:=g) (by omega) (by omega),
          enough_aux (List.nodup_cons.mp hn.2.1).2 (f:=f) (g:=g) (by omega) (by omega)]
termination_by W.length
decreasing_by all_goals (simp_all only [List.length_append,List.length_cons]; omega)

lemma s_cat {A B : Word} {m : ℕ} (hw : (A ++ m :: B).Nodup) :
    Below A m → Below B m → stackSort (A ++ m :: B) = stackSort A ++ stackSort B ++ [m] := by
  intro ha hb
  have hn := List.nodup_append.mp hw
  unfold stackSort
  rw [List.length_append,List.length_cons,← add_assoc,split_aux ha hb,
    enough_aux hn.1 (by omega) le_rfl,
    enough_aux (List.nodup_cons.mp hn.2.1).2 (by omega) le_rfl]

lemma s_perm {W : Word} (hw : W.Nodup) : (stackSort W).Perm W := by
  by_cases h : W = []
  · subst W; exact List.Perm.refl []
  obtain ⟨A,B,m,rfl,ha,hb⟩ := split_max hw h
  have hn := List.nodup_append.mp hw
  rw [s_cat hw ha hb]
  exact (((s_perm hn.1).append (s_perm (List.nodup_cons.mp hn.2.1).2)).append_right [m]).trans
    (by rw [List.append_assoc]; apply List.Perm.append_left; simp)
termination_by W.length
decreasing_by all_goals (simp_all only [List.length_append,List.length_cons]; omega)

lemma s_end {W : Word} (hw : W.Nodup) (hne : W ≠ []) :
    ∃ (A : Word) (m : ℕ), stackSort W = A ++ [m] ∧ Below A m ∧ m ∈ W ∧ ∀ z ∈ W, z ≤ m := by
  obtain ⟨A,B,m,rfl,ha,hb⟩ := split_max hw hne
  have hn := List.nodup_append.mp hw
  refine ⟨stackSort A ++ stackSort B,m,s_cat hw ha hb,?_,by simp,?_⟩
  · exact below_cat.mpr ⟨(below_perm (s_perm hn.1)).2 ha,
      (below_perm (s_perm (List.nodup_cons.mp hn.2.1).2)).2 hb⟩
  intro z hz
  simp only [List.mem_append,List.mem_cons] at hz
  rcases hz with h|rfl|h
  · exact (ha z h).le
  · exact le_rfl
  · exact (hb z h).le

lemma sn {W : Word} (hw : W.Nodup) : (stackSort W).Nodup := (s_perm hw).nodup_iff.mpr hw

lemma s_top {W : Word} {m : ℕ} (hw : W.Nodup) (hb : Below W m) :
    stackSort (W ++ [m]) = stackSort W ++ [m] := by
  have hd : (W ++ [m]).Nodup := by
    rw [List.nodup_append]
    exact ⟨hw,by simp,fun a ha b h => by
      have := hb a ha
      simp only [List.mem_singleton] at h
      omega⟩
  simpa [show stackSort [] = [] by rfl] using s_cat hd hb (by simp [Below])

lemma top_inj {A B C D : Word} {m : ℕ}
    (ha : Below A m) (hc : Below C m)
    (e : A ++ m::B = C ++ m::D) : A = C ∧ B = D := by
  induction A generalizing C with
  | nil =>
    cases C with
    | nil => simpa using e
    | cons z C =>
      have := hc z (by simp)
      simp at e
      omega
  | cons x A ih =>
    have hx := ha x (by simp)
    cases C with
    | nil => simp at e; omega
    | cons z C =>
      simp only [List.cons_append,List.cons.injEq] at e
      obtain ⟨rfl,e⟩ := e
      obtain ⟨rfl,rfl⟩ := ih (fun a h => ha a (by simp [h])) (fun a h => hc a (by simp [h])) e
      exact ⟨rfl,rfl⟩

def fiber (W : Word) := W.permutations.toFinset.filter fun V => stackSort V = W
def fert (W : Word) := (fiber W).card

lemma mem_fiber {V W : Word} : V ∈ fiber W ↔ V.Perm W ∧ stackSort V = W := by
  simp [fiber,List.mem_permutations]

lemma fiber_nodup {V W : Word} (h : V ∈ fiber W) (hw : W.Nodup) : V.Nodup :=
  (mem_fiber.mp h).1.nodup_iff.mpr hw

lemma fiber_of_s {V W : Word} (hv : V.Nodup) (he : stackSort V = W) : V ∈ fiber W :=
  mem_fiber.mpr ⟨he ▸ (s_perm hv).symm,he⟩

lemma fert_last {U : Word} {m : ℕ} (hw : (U ++ [m]).Nodup) (hf : fert (U ++ [m]) ≠ 0) :
    Below U m := by
  obtain ⟨V,hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hf)
  have he := mem_fiber.mp hv
  obtain ⟨A,k,hk,ha,_⟩ := s_end (fiber_nodup hv hw)
    (by intro e; have h := he.1.length_eq; simp [e] at h)
  obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp (hk.symm.trans he.2)
  exact ha

lemma fert_block {A B : Word} {m : ℕ} (hb : Below B m) (hn : B ≠ [])
    (hw : (A ++ m::B).Nodup) : fert (A ++ m::B) = 0 := by
  obtain ⟨k,hk⟩ := Option.ne_none_iff_exists'.mp (show B.getLast? ≠ none by simpa using hn)
  obtain ⟨U,rfl⟩ := List.getLast?_eq_some_iff.mp hk
  have h := hb k (by simp)
  rw [←List.cons_append,← List.append_assoc] at hw ⊢
  by_contra hh
  have := fert_last hw hh m (by simp)
  omega

def cuts (F G : Word → ℕ) (W : Word) :=
  ∑ i ∈ range (W.length+1), F (W.take i) * G (W.drop i)

lemma fert_top {W : Word} (hw : W.Nodup) {m : ℕ} (hb : Below W m) :
    fert (W ++ [m]) = cuts fert fert W := by
  let Sides (i : ℕ) := fiber (W.take i) ×ˢ fiber (W.drop i)
  let Pieces := (range (W.length+1)).sigma Sides
  have hm (i : ℕ) (A B : Word) (h : (⟨i,A,B⟩ : Σ _ : ℕ, Word × Word) ∈ Pieces) :
      i ≤ W.length ∧ A.Perm (W.take i) ∧ stackSort A = W.take i ∧
      B.Perm (W.drop i) ∧ stackSort B = W.drop i := by
    simpa only [Pieces,Sides,mem_sigma,mem_range,Nat.lt_succ_iff,mem_product,mem_fiber,
      and_assoc] using h
  have hc : Pieces.card = (fiber (W ++ [m])).card := by
    apply Finset.card_bij (fun z _ => z.2.1 ++ m::z.2.2)
    · rintro ⟨i,A,B⟩ h
      obtain ⟨_,pa,sa,pb,sb⟩ := hm i A B h
      have hp : (A ++ m::B).Perm (W ++ [m]) := by
        refine (pa.append (pb.cons m)).trans ?_
        refine List.perm_middle.trans ?_
        rw [List.take_append_drop]
        simpa using (List.perm_middle (l₁:=W) (l₂:=[]) (a:=m)).symm
      have hd : (A ++ m::B).Nodup := hp.nodup_iff.mpr (by
        exact List.nodup_append.mpr ⟨hw,by simp,fun a ha b h => by
          have := hb a ha
          simp only [List.mem_singleton] at h
          omega⟩)
      refine mem_fiber.mpr ⟨hp,?_⟩
      have hA := (below_perm pa).2 (show Below (W.take i) m from
        fun a ha => hb a (List.mem_of_mem_take ha))
      have hB := (below_perm pb).2 (show Below (W.drop i) m from
        fun b h => hb b (List.mem_of_mem_drop h))
      rw [s_cat hd hA hB,sa,sb,List.take_append_drop]
    · rintro ⟨i,A,B⟩ h ⟨j,C,D⟩ k he
      obtain ⟨hi,pa,_,_,_⟩ := hm i A B h
      obtain ⟨hj,pc,_,_,_⟩ := hm j C D k
      obtain ⟨rfl,rfl⟩ := top_inj
        ((below_perm pa).2 (show Below (W.take i) m from fun a ha => hb a (List.mem_of_mem_take ha)))
        ((below_perm pc).2 (show Below (W.take j) m from fun a ha => hb a (List.mem_of_mem_take ha)))
        (show A ++ m::B = C ++ m::D from he)
      have hi' := pa.length_eq
      have hj' := pc.length_eq
      simp only [List.length_take,min_eq_left hi,min_eq_left hj] at hi' hj'
      have heq : i = j := by omega
      rw [heq]
    · intro V hv
      have hh := mem_fiber.mp hv
      have hd : V.Nodup := hh.1.nodup_iff.mpr (by
        exact List.nodup_append.mpr ⟨hw,by simp,fun a ha b h => by
          have := hb a ha
          simp only [List.mem_singleton] at h
          omega⟩)
      obtain ⟨A,B,x,rfl,ha,hb'⟩ := split_max hd
        (by intro e; have h := hh.1.length_eq; simp [e] at h)
      obtain ⟨hu,rfl⟩ := List.append_singleton_inj.mp ((s_cat hd ha hb').symm.trans hh.2)
      have hn := List.nodup_append.mp hd
      refine ⟨⟨(stackSort A).length,A,B⟩,?_,rfl⟩
      simp only [Pieces,Sides,mem_sigma,mem_range,mem_product,←hu,List.length_append,
        List.take_left,List.drop_left]
      exact ⟨by omega,fiber_of_s hn.1 rfl,fiber_of_s (List.nodup_cons.mp hn.2.1).2 rfl⟩
  unfold fert
  rw [← hc]
  simp [Pieces,Sides,cuts,Finset.card_sigma,Finset.card_product]

open PowerSeries

lemma fert_nil : fert [] = 1 := by
  simp [fert,fiber,List.permutations,Finset.filter_singleton,show stackSort [] = [] by rfl]

/-- Coefficient t counts preimages of the word prolonged by t increasing
maxima. We define the series by splitting at the largest entry and summing
the empty-side cases with the Catalan generating series. -/
noncomputable def T (W : Word) : PowerSeries ℕ :=
  if h : W = [] then catalanSeries else catalanSeries^2 * (C (fert W) + X *
    ∑ i ∈ range (W.length-1), C (fert (W.take (i+1))) * T (W.drop (i+1)))
termination_by W.length
decreasing_by
  have hp := List.length_pos_iff.mpr h
  simp only [List.length_drop]
  omega

noncomputable def parts (W : Word) :=
  ∑ i ∈ range (W.length-1), C (fert (W.take (i+1))) * T (W.drop (i+1))

lemma t_expand {W : Word} (hn : W ≠ []) :
    T W = catalanSeries^2 * (C (fert W) + X * parts W) := by
  rw [T,dif_neg hn]; rfl

@[simp] lemma t_nil : T [] = catalanSeries := by rw [T,dif_pos rfl]

lemma t_zero (W : Word) : coeff 0 (T W) = fert W := by
  by_cases h : W = []
  · simp [h,fert_nil]
  rw [t_expand h,coeff_zero_eq_constantCoeff_apply]
  simp

lemma parts_top (A : Word) (x : ℕ) :
    parts (A ++ [x]) =
      ∑ i ∈ range A.length, C (fert (A.take (i+1))) * T (A.drop (i+1) ++ [x]) := by
  unfold parts
  rw [List.length_append,List.length_singleton,Nat.add_sub_cancel]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  rw [List.take_append_of_le_length h,List.drop_append_of_le_length h]

lemma t_shift {A : Word} (ha : A.Nodup) {x : ℕ} (hb : Below A x) :
    T A = C (fert A) + X * T (A ++ [x]) := by
  have hne : A ++ [x] ≠ [] := by simp
  by_cases h : A = []
  · subst A
    rw [t_nil,t_expand hne,parts_top,fert_top ha hb]
    simp [cuts,fert_nil]
    simpa [mul_comm,add_comm] using catalanSeries_sq_mul_X_add_one.symm
  have hh : C (fert (A ++ [x])) + X * parts (A ++ [x]) =
      C (fert A) + (parts A + C (fert A)*catalanSeries) := by
    rw [fert_top ha hb,cuts,sum_range_succ',List.take_zero,List.drop_zero,
      fert_nil,one_mul,parts_top,add_comm _ (fert A),map_add,map_sum,add_assoc,
      Finset.mul_sum,← Finset.sum_add_distrib]
    congr 1
    have hi : (∑ i ∈ range A.length, (C (fert (A.take (i+1)) * fert (A.drop (i+1))) +
        (X : PowerSeries ℕ) * (C (fert (A.take (i+1))) * T (A.drop (i+1) ++ [x])))) =
        ∑ i ∈ range A.length, C (fert (A.take (i+1))) * T (A.drop (i+1)) := by
      apply sum_congr rfl
      intro i _
      have hn : (A.drop (i+1)).Nodup := ha.sublist (List.drop_sublist _ _)
      have hbe : Below (A.drop (i+1)) x := fun z hz => hb z (List.mem_of_mem_drop hz)
      rw [t_shift hn hbe,map_mul]
      ring
    rw [hi]
    have hp : 0 < A.length := List.length_pos_iff.mpr h
    conv_lhs => arg 1; arg 1; rw [← Nat.sub_add_cancel hp]
    rw [sum_range_succ,Nat.sub_add_cancel hp,List.take_length,List.drop_length,t_nil]
    rfl
  rw [t_expand hne,hh,t_expand h]
  have he : catalanSeries^2 = 1 + X * (catalanSeries^2 * (1+catalanSeries)) := by
    calc
      catalanSeries^2 = catalanSeries * (catalanSeries^2 * X + 1) := by rw [catalanSeries_sq_mul_X_add_one,sq]
      _ = catalanSeries * (catalanSeries^2 * X) + (catalanSeries^2 * X + 1) := by
        rw [mul_add,mul_one,catalanSeries_sq_mul_X_add_one]
      _ = _ := by ring
  calc
    _ = catalanSeries^2 * C (fert A) + catalanSeries^2 * X * parts A := by ring
    _ = (1 + X * (catalanSeries^2 * (1+catalanSeries))) * C (fert A) + catalanSeries^2 * X * parts A := by
      rw [←he]
    _ = _ := by ring
termination_by A.length
decreasing_by
  have hp := List.length_pos_iff.mpr h
  simp only [List.length_drop]
  omega

lemma parts_hook {A B : Word} {x : ℕ}
    (hb : Below B x) (hne : B ≠ []) (hw : (A ++ x::B).Nodup) :
    parts (A ++ x::B) =
      (∑ i ∈ range A.length,
        C (fert (A.take (i+1))) * T (A.drop (i+1) ++ x::B)) +
      C (fert (A ++ [x])) * T B := by
  unfold parts
  rw [List.length_append,List.length_cons,←Nat.add_assoc,Nat.add_sub_cancel,sum_range_add]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    rw [List.take_append_of_le_length h,List.drop_append_of_le_length h]
  · rw [sum_eq_single_of_mem 0 (mem_range.mpr (List.length_pos_iff.mpr hne))]
    · simp only [add_zero,List.take_length_add_append,List.drop_length_add_append]
      rfl
    intro i hi hn
    rw [add_assoc,List.take_length_add_append,List.take_succ_cons]
    have hne' : B.take i ≠ [] := by
      intro h
      have hl := congrArg List.length h
      have hbl := mem_range.mp hi
      simp only [List.length_take,List.length_nil] at hl
      omega
    have hd : (A ++ x :: B.take i).Nodup := by
      have hh := hw.sublist (List.take_sublist (A.length+(i+1)) _)
      rw [List.take_length_add_append,List.take_succ_cons] at hh
      exact hh
    have hb' : Below (B.take i) x := fun z hz => hb z (List.mem_of_mem_take hz)
    rw [fert_block hb' hne' hd,map_zero,zero_mul]

/-- A generating series version of the tail-bound descent decomposition:
the extra maximum chooses the split between the two attached tails. -/
lemma t_hook {A B : Word} {x : ℕ}
    (hb : Below B x) (hne : B ≠ []) (hw : (A ++ x::B).Nodup) :
    T (A ++ x::B) = X * T (A ++ [x]) * T B := by
  have he :
      (∑ i ∈ range A.length, C (fert (A.take (i+1))) * T (A.drop (i+1) ++ x::B)) =
      X * parts (A ++ [x]) * T B := by
    rw [parts_top,Finset.mul_sum,Finset.sum_mul]
    apply sum_congr rfl
    intro i hi
    have hd := hw.sublist (List.drop_sublist (i+1) _)
    rw [List.drop_append_of_le_length (mem_range.mp hi)] at hd
    rw [t_hook hb hne hd]
    ring
  rw [t_expand (show A ++ x::B ≠ [] by simp),parts_hook hb hne hw,
    fert_block hb hne hw,map_zero,he,t_expand (show A ++ [x] ≠ [] by simp)]
  ring
termination_by A.length
decreasing_by
  have := mem_range.mp hi
  simp only [List.length_drop]
  omega

/-- Fertility and the tail series are invariant under increasing relabelling. -/
lemma fert_map {W : Word} (hw : W.Nodup) {f : ℕ → ℕ} (hf : StrictMono f) :
    fert (W.map f) = fert W := by
  by_cases he : W = []
  · simp [he]
  obtain ⟨m,hk⟩ := Option.ne_none_iff_exists'.mp (show W.getLast? ≠ none by simpa using he)
  obtain ⟨A,rfl⟩ := List.getLast?_eq_some_iff.mp hk
  simp only [List.map_append,List.map_cons,List.map_nil]
  have ha := (List.nodup_append.mp hw).1
  have hd := ha.map hf.injective
  by_cases h : Below A m
  · have hm : Below (A.map f) (f m) := by
      simpa [Below,hf.lt_iff_lt] using h
    rw [fert_top hd hm,fert_top ha h,cuts,cuts,List.length_map]
    apply sum_congr rfl
    intro i hi
    rw [←List.map_take,←List.map_drop,fert_map (ha.sublist (List.take_sublist i _)) hf,
      fert_map (ha.sublist (List.drop_sublist i _)) hf]
  · have hm : ¬Below (A.map f) (f m) := by
      simpa [Below,hf.lt_iff_lt] using h
    have hdm := hw.map hf.injective
    simp only [List.map_append,List.map_cons,List.map_nil] at hdm
    rw [not_not.mp (mt (fert_last hdm) hm),not_not.mp (mt (fert_last hw) h)]
termination_by W.length
decreasing_by all_goals (simp_all only [List.length_append,List.length_cons,List.length_take,List.length_drop]; omega)

lemma t_map {W : Word} (hw : W.Nodup) {f : ℕ → ℕ} (hf : StrictMono f) :
    T (W.map f) = T W := by
  by_cases he : W = []
  · simp [he]
  have hp := List.length_pos_iff.mpr he
  rw [t_expand (show W.map f ≠ [] by simpa using he),t_expand he,fert_map hw hf]
  congr 3
  unfold parts
  rw [List.length_map]
  apply sum_congr rfl
  intro i hi
  rw [←List.map_take,←List.map_drop,fert_map (hw.sublist (List.take_sublist (i+1) _)) hf,
    t_map (hw.sublist (List.drop_sublist (i+1) _)) hf]
termination_by W.length
decreasing_by simp; omega

/-- Cutting the alphabet just above k must split the word into two
consecutive blocks, the lower block first. -/
def Legal (k : ℕ) (W : Word) : Prop := W.Pairwise fun u v => k < u → k < v

/-- Pattern 231 avoidance on words with distinct entries. -/
def Avoid : Word → Prop
  | [] => True
  | x::L => Legal x L ∧ Avoid L

def Lower (A B : Word) := ∀ x ∈ A, ∀ y ∈ B, x < y

lemma avoid_cat (A B : Word) :
    Avoid (A ++ B) ↔ Avoid A ∧ Avoid B ∧ (∀ x ∈ A, Legal x B) ∧
      ∀ y ∈ B, A.Pairwise (fun u v => u < v → u < y) := by
  induction A with
  | nil => simp [Avoid]
  | cons a A ih =>
    simp only [List.cons_append,Avoid,ih,Legal,List.pairwise_append,List.pairwise_cons,
      List.mem_cons]
    constructor
    · rintro ⟨⟨p,q,r⟩,a1,b1,s,t⟩
      refine ⟨⟨p,a1⟩,b1,?_,fun v hv => ⟨fun u hu hlt => r u hu v hv hlt,t v hv⟩⟩
      intro u hu
      rcases hu with rfl|hu
      · exact q
      · exact s u hu
    · rintro ⟨⟨p,q⟩,r,s,t⟩
      exact ⟨⟨p,s a (Or.inl rfl),fun u hu v hv hlt => (t v hv).1 u hu hlt⟩,
        q,r,fun u hu => s u (Or.inr hu),fun v hv => (t v hv).2⟩

lemma legal_bot {k : ℕ} {A : Word} (h : ∀ a ∈ A, k < a) : Legal k A := by
  exact List.pairwise_of_forall_sublist fun {u v} hs _ => h v (hs.mem (by simp))

lemma legal_top {k : ℕ} {A : Word} (h : ∀ a ∈ A, a ≤ k) : Legal k A := by
  exact List.pairwise_of_forall_sublist fun {u v} hs hu =>
    False.elim ((not_lt_of_ge (h u (hs.mem (by simp)))) hu)

lemma avoid_top {A : Word} {m : ℕ} (ha : Below A m) :
    Avoid (A ++ [m]) ↔ Avoid A := by
  rw [avoid_cat]
  refine ⟨And.left,fun h => ⟨h,by simp [Avoid,Legal],by simp [Legal],?_⟩⟩
  rintro y hy
  obtain rfl := List.mem_singleton.mp hy
  exact List.pairwise_of_forall_sublist fun {u v} hs _ => ha u (hs.mem (by simp))

lemma avoid_split {A : Word} (B : Word) {m : ℕ} (ha : Below A m) :
    Avoid (A ++ m::B) ↔ Avoid A ∧ Avoid B ∧ Lower A B ∧ Legal m B := by
  rw [← List.singleton_append,← List.append_assoc,avoid_cat,avoid_top ha]
  constructor
  · rintro ⟨a,b,h,k⟩
    refine ⟨a,b,?_,h m (by simp)⟩
    intro x hx y hy
    exact (List.pairwise_append.mp (k y hy)).2.2 x hx m (by simp) (ha _ hx)
  · rintro ⟨a,b,h,k⟩
    refine ⟨a,b,?_,?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · exact legal_bot (h _ hx)
      obtain rfl := List.mem_singleton.mp hx
      exact k
    · intro y hy
      rw [List.pairwise_append]
      exact ⟨List.pairwise_of_forall_sublist fun {u v} hs _ => h u (hs.mem (by simp)) y hy,
        by simp,fun u hu _ _ _ => h _ hu _ hy⟩

lemma avoid_sorted {W : Word} (hw : W.Nodup) : Avoid W ↔ (stackSort W).Pairwise (· < ·) := by
  by_cases h : W = []
  · subst W; simp [Avoid,show stackSort [] = [] by rfl]
  obtain ⟨A,B,m,rfl,ha,hb⟩ := split_max hw h
  have hn := List.nodup_append.mp hw
  have na := hn.1
  have nb := (List.nodup_cons.mp hn.2.1).2
  have hu : Below (stackSort A ++ stackSort B) m :=
    below_cat.mpr ⟨(below_perm (s_perm na)).2 ha,(below_perm (s_perm nb)).2 hb⟩
  rw [s_cat hw ha hb,avoid_split B ha,avoid_sorted na,avoid_sorted nb,List.pairwise_append,
    List.pairwise_append]
  have hl : Lower A B ↔ Lower (stackSort A) (stackSort B) := by
    simp only [Lower,(s_perm na).mem_iff,(s_perm nb).mem_iff]
  have hle : Legal m B := legal_top fun z hz => (hb z hz).le
  rw [hl]
  exact ⟨fun ⟨a,b,l,_⟩ => ⟨⟨a,b,l⟩,by simp,fun x hx y hy => by
    obtain rfl := List.mem_singleton.mp hy
    exact hu x hx⟩,fun ⟨⟨a,b,l⟩,_⟩ => ⟨a,b,l,hle⟩⟩
termination_by W.length
decreasing_by all_goals (simp_all only [List.length_append,List.length_cons]; omega)

lemma s_map {W : Word} (hw : W.Nodup) {f : ℕ → ℕ} (hf : StrictMono f) :
    stackSort (W.map f) = (stackSort W).map f := by
  by_cases h : W = []
  · subst W; rfl
  obtain ⟨A,B,m,rfl,ha,hb⟩ := split_max hw h
  have hn := List.nodup_append.mp hw
  have hd := hw.map hf.injective
  simp only [List.map_append,List.map_cons] at hd ⊢
  rw [s_cat hd (by simpa [Below,hf.lt_iff_lt] using ha)
    (by simpa [Below,hf.lt_iff_lt] using hb),s_cat hw ha hb,
    s_map hn.1 hf,s_map (List.nodup_cons.mp hn.2.1).2 hf,List.map_append,List.map_append]
  rfl
termination_by W.length
decreasing_by all_goals (simp_all only [List.length_append,List.length_cons]; omega)

def Good (W : Word) := Avoid (stackSort W)

lemma good_map {W : Word} (hw : W.Nodup) {f : ℕ → ℕ} (hf : StrictMono f) :
    Good (W.map f) ↔ Good W := by
  rw [Good,Good,avoid_sorted (sn (hw.map hf.injective)),avoid_sorted (sn hw),s_map hw hf,
    s_map (sn hw) hf]
  simp [List.pairwise_map,hf.lt_iff_lt]

lemma avoid_end {W M : Word} {m : ℕ} (hw : W.Nodup) (he : stackSort W = M ++ [m]) :
    Below M m := by
  have h : W ≠ [] := by
    rintro rfl; simp [show stackSort [] = [] by rfl] at he
  obtain ⟨N,k,hk,hb,_⟩ := s_end hw h
  obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp (hk.symm.trans he)
  exact hb

lemma good_split {A B U : Word} {m x : ℕ}
    (hw : (A ++ m::B).Nodup) (ha : Below A m) (hb : Below B m)
    (he : stackSort A = U ++ [x]) :
    Good (A ++ m::B) ↔ Good A ∧ Good B ∧ Lower U (stackSort B) ∧ Legal x (stackSort B) := by
  have hn := List.nodup_append.mp hw
  have hu : Below (stackSort A ++ stackSort B) m := below_cat.mpr
    ⟨(below_perm (s_perm hn.1)).2 ha,(below_perm (s_perm (List.nodup_cons.mp hn.2.1).2)).2 hb⟩
  have ht := avoid_end hn.1 he
  rw [Good,Good,Good,s_cat hw ha hb,avoid_top hu,he,List.append_assoc,List.singleton_append,
    avoid_split _ ht,avoid_top ht]

open scoped Classical in
noncomputable def slots (R : Word) := R.toFinset.filter fun k => Legal k R
noncomputable def leg (W : Word) := (slots (stackSort W)).card

lemma mem_slots {k : ℕ} {R : Word} : k ∈ slots R ↔ k ∈ R ∧ Legal k R := by
  classical
  simp [slots]

lemma legal_map {k : ℕ} {f : ℕ → ℕ} (hf : StrictMono f) (R : Word) :
    Legal (f k) (R.map f) ↔ Legal k R := by simp [Legal,List.pairwise_map,hf.lt_iff_lt]

lemma slots_map {f : ℕ → ℕ} (hf : StrictMono f) (R : Word) :
    slots (R.map f) = (slots R).image f := by
  ext y
  rw [mem_slots,List.mem_map,mem_image]
  constructor
  · rintro ⟨⟨k,hk,rfl⟩,h⟩
    exact ⟨k,mem_slots.mpr ⟨hk,(legal_map hf _).mp h⟩,rfl⟩
  · rintro ⟨k,hk,rfl⟩
    have he := mem_slots.mp hk
    exact ⟨⟨k,he.1,rfl⟩,(legal_map hf _).mpr he.2⟩

lemma leg_map {W : Word} (hw : W.Nodup) {f : ℕ → ℕ} (hf : StrictMono f) :
    leg (W.map f) = leg W := by
  rw [leg,leg,s_map hw hf,slots_map hf,card_image_of_injective _ hf.injective]

lemma slots_end {R : Word} {m : ℕ} (hb : Below R m) :
    slots (R ++ [m]) = insert m (slots R) := by
  ext k
  rw [mem_slots,mem_insert,mem_slots,List.mem_append,List.mem_singleton]
  by_cases h : k = m
  · subst k
    have hl : Legal m (R ++ [m]) := legal_top (by
      intro a ha
      rcases List.mem_append.mp ha with hh|hh
      · exact (hb a hh).le
      · exact (List.mem_singleton.mp hh).le)
    simp [hl]
  simp only [h,or_false,false_or]
  refine and_congr_right fun hk => ?_
  rw [Legal,Legal,List.pairwise_append]
  refine ⟨And.left,fun hr => ⟨hr,by simp,?_⟩⟩
  intro _ _ v hv _
  obtain rfl := List.mem_singleton.mp hv
  exact hb k hk

lemma leg_end {R : Word} {m : ℕ} (hb : Below R m) :
    (slots (R ++ [m])).card = (slots R).card+1 := by
  rw [slots_end hb,card_insert_of_notMem]
  exact fun h => (lt_irrefl m) (hb m (mem_slots.mp h).1)

lemma slots_cat {A B : Word} {x : ℕ}
    (ha : Below A x) (hl : Lower A B) (hx : x ∉ B) (hk : Legal x B) :
    slots ((A ++ [x]) ++ B) = slots (A ++ [x]) ∪ ((slots B).filter (x < ·)) := by
  have hb (k : ℕ) (h : k ∈ A ++ [x]) : Legal k B := by
    rcases List.mem_append.mp h with h|h
    · exact legal_bot (hl _ h)
    · exact (List.mem_singleton.mp h).symm ▸ hk
  have hm : ∀ k ∈ A ++ [x], k ≤ x := by
    intro k h
    rcases List.mem_append.mp h with h|h
    · exact (ha _ h).le
    · exact (List.mem_singleton.mp h).le
  ext k
  rw [mem_slots,mem_union,mem_filter,mem_slots,mem_slots,List.mem_append]
  constructor
  · rintro ⟨h,hk'⟩
    obtain ⟨hp,hq,hr⟩ := List.pairwise_append.mp hk'
    rcases h with h|h
    · exact Or.inl ⟨h,hp⟩
    · have : k ≠ x := by rintro rfl; contradiction
      have hn : ¬ k < x := fun hlt => (lt_irrefl _) (hr x (by simp) k h hlt)
      exact Or.inr ⟨⟨h,hq⟩,by omega⟩
  · rintro (⟨h,hk'⟩|⟨⟨h,hk'⟩,hgt⟩)
    · refine ⟨Or.inl h,List.pairwise_append.mpr ⟨hk',hb k h,?_⟩⟩
      intro u hu v hv hlt
      rcases List.mem_append.mp h with h|h
      · exact hl k h v hv
      · have := List.mem_singleton.mp h
        have := hm u hu
        omega
    · refine ⟨Or.inr h,List.pairwise_append.mpr ⟨legal_top ?_,hk',?_⟩⟩
      · exact fun u hu => le_trans (hm u hu) hgt.le
      intro u hu v hv hlt
      have := hm u hu
      omega

lemma leg_split {A B U : Word} {m x : ℕ}
    (hw : (A ++ m::B).Nodup) (ha : Below A m) (hb : Below B m)
    (he : stackSort A = U ++ [x]) (hl : Lower U (stackSort B)) (hk : Legal x (stackSort B)) :
    leg (A ++ m::B) = leg A + ((slots (stackSort B)).filter (x < ·)).card + 1 := by
  have hn := List.nodup_append.mp hw
  have nb := (List.nodup_cons.mp hn.2.1).2
  have hu : Below (stackSort A ++ stackSort B) m := below_cat.mpr
    ⟨(below_perm (s_perm hn.1)).2 ha,(below_perm (s_perm nb)).2 hb⟩
  have ht := avoid_end hn.1 he
  have hx : x ∉ stackSort B := by
    intro h
    have hx' : x ∈ A := (s_perm hn.1).mem_iff.mp (by simp [he])
    exact hn.2.2 _ hx' _ (List.mem_cons_of_mem _ ((s_perm nb).mem_iff.mp h)) rfl
  rw [leg,leg,s_cat hw ha hb,leg_end hu,he,slots_cat ht hl hx hk,card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro k h h'
  have hlt := (mem_filter.mp h').2
  rcases List.mem_append.mp (mem_slots.mp h).1 with h|h
  · exact not_lt_of_ge (ht _ h).le hlt
  · exact not_lt_of_ge (List.mem_singleton.mp h).le hlt

def Full (n : ℕ) (W : Word) := W.Perm (List.range n)

namespace Full
variable {n : ℕ} {W : Word}
lemma nd (h : Full n W) : W.Nodup := h.nodup_iff.mpr List.nodup_range
lemma len (h : Full n W) : W.length = n := h.length_eq.trans List.length_range
lemma mem (h : Full n W) (k : ℕ) : k ∈ W ↔ k < n := h.mem_iff.trans List.mem_range
lemma lt (h : Full n W) : Below W n := fun k hk => (h.mem k).mp hk
lemma stack (h : Full n W) : Full n (stackSort W) := (s_perm h.nd).trans h
lemma mk (h : W.Nodup) (hm : ∀ k, k ∈ W ↔ k < n) : Full n W :=
  (List.perm_ext_iff_of_nodup h List.nodup_range).mpr fun z => (hm z).trans List.mem_range.symm

lemma zero (h : Full 0 W) : W = [] := List.eq_nil_of_length_eq_zero h.len

lemma last (h : Full (n+1) W) :
    ∃ U : Word, stackSort W = U ++ [n] ∧ Full n U := by
  obtain ⟨A,k,he,hb,hk,hu⟩ := s_end h.nd (by intro e; have := h.len; simp [e] at this)
  have hi := hu n ((h.mem n).mpr (by omega))
  have hk' := h.lt k hk
  have heq : k = n := by omega
  subst k
  refine ⟨A,he,?_⟩
  have hd := h.stack
  rw [he] at hd
  apply mk (List.nodup_append.mp hd.nd).1
  intro i
  have hm := hd.mem i
  simp only [List.mem_append,List.mem_singleton] at hm
  exact ⟨hb i,fun hi => ((hm.mpr (by omega)).resolve_right (by omega))⟩
end Full

lemma size_lower {U : Word} (h : U.Nodup) {y : ℕ} (hb : Below U y) : U.length ≤ y := by
  have hh : U.toFinset ⊆ range y :=
    fun i hi => mem_range.mpr (hb _ (List.mem_toFinset.mp hi))
  simpa [List.toFinset_card_of_nodup h] using card_le_card hh

/-- Every label in U is below the other labels of the full alphabet. -/
lemma full_bottom {U B : Word} {n : ℕ} (h : Full n (U ++ B)) (hl : Lower U B) :
    Full U.length U := by
  have hd := (List.nodup_append.mp h.nd).1
  have hsub : List.range U.length ⊆ U := by
    intro i hi
    have ht := List.mem_range.mp hi
    have hn := h.len
    rw [List.length_append] at hn
    rcases List.mem_append.mp ((h.mem i).mpr (by omega)) with e|e
    · exact e
    have := size_lower hd (y:=i) (fun z hz => hl _ hz i e)
    omega
  have he : Finset.range U.length = U.toFinset := eq_of_subset_of_card_le
    (fun i hi => List.mem_toFinset.mpr (hsub (List.mem_range.mpr (mem_range.mp hi))))
    (by simp [List.toFinset_card_of_nodup hd])
  exact Full.mk hd fun i => by rw [←List.mem_toFinset,←he,mem_range]

def liftLeft (k i z : ℕ) := if z+1 < k then z else z+i

def liftRight (k i z : ℕ) :=
  if k = 0 then z else k-1+z+(if z < i then 0 else 1)

lemma left_strict (k i : ℕ) : StrictMono (liftLeft k i) := by
  intro a b h
  simp only [liftLeft]
  split_ifs <;> omega

lemma right_strict (k i : ℕ) : StrictMono (liftRight k i) := by
  intro a b h
  simp only [liftRight]
  split_ifs <;> omega

def joined (n k i : ℕ) (A B : Word) :=
  A.map (liftLeft k i) ++ n :: B.map (liftRight k i)

lemma mem_left {a i z : ℕ} {A : Word} (h : Full (a+1) A) :
    z ∈ A.map (liftLeft (a+1) i) ↔ z < a ∨ z = a+i := by
  rw [List.mem_map]
  simp only [h.mem,liftLeft]
  constructor
  · rintro ⟨y,hy,rfl⟩
    split <;> omega
  · rintro (h|rfl)
    · exact ⟨z,by omega,by split <;> omega⟩
    · exact ⟨a,by omega,by split <;> omega⟩

lemma mem_right {a b i z : ℕ} {B : Word} (h : Full b B) (hi : i ≤ b) :
    z ∈ B.map (liftRight (a+1) i) ↔ a ≤ z ∧ z ≤ a+b ∧ z ≠ a+i := by
  rw [List.mem_map]
  simp only [h.mem,liftRight,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
  constructor
  · rintro ⟨y,hy,rfl⟩
    split_ifs <;> omega
  · rintro ⟨hz,hu,hne⟩
    by_cases hlt : z < a+i
    · exact ⟨z-a,by omega,by split_ifs <;> omega⟩
    · exact ⟨z-a-1,by omega,by split_ifs <;> omega⟩

lemma join_full {A B : Word} {a b n i : ℕ} (ha : Full (a+1) A) (hb : Full b B)
    (hn : n = a + b + 1) (hi : i ≤ b) : Full (n+1) (joined n (a+1) i A B) := by
  apply Full.mk
  · refine List.nodup_append.mpr ⟨ha.nd.map (left_strict _ _).injective,List.nodup_cons.mpr
      ⟨?_,hb.nd.map (right_strict _ _).injective⟩,?_⟩
    · rw [mem_right hb hi]; omega
    intro x hx y hy
    rw [mem_left ha] at hx
    rw [List.mem_cons,mem_right hb hi] at hy
    omega
  intro z
  rw [joined,List.mem_append,List.mem_cons,mem_left ha,mem_right hb hi]
  omega

lemma left_end {A : Word} {a i : ℕ} (ha : Full (a+1) A) :
    ∃ U, stackSort (A.map (liftLeft (a+1) i)) = U ++ [a+i] ∧ Full a U := by
  obtain ⟨U,he,hu⟩ := ha.last
  refine ⟨U,?_,hu⟩
  rw [s_map ha.nd (left_strict _ _),he,List.map_append]
  have hm : U.map (liftLeft (a+1) i) = U := List.map_congr_left (g:=id)
    (fun z hz => by simp [liftLeft,hu.lt _ hz]) |>.trans (List.map_id _)
  rw [hm]
  simp [liftLeft]

lemma unmap {L : Word} {n : ℕ} {f : ℕ → ℕ}
    (h : L.Perm ((List.range n).map f)) : ∃ A, Full n A ∧ A.map f = L := by
  have he : ∃ A : Word, L = A.map f ∧ A.Perm (List.range n) := by
    change Relation.Comp (fun l a => l = List.map f a) List.Perm L (List.range n)
    rw [List.eq_map_comp_perm]
    exact h
  obtain ⟨A,e,hf⟩ := he
  exact ⟨A,hf,e.symm⟩

lemma full_sides {L R : Word} {n : ℕ} (hw : Full (n+1) (L ++ n::R)) :
    Below L n ∧ Below R n ∧ L.length + R.length = n := by
  have hn := hw.len
  simp only [List.length_append,List.length_cons] at hn
  have nd := List.nodup_append.mp hw.nd
  refine ⟨?_,?_,by omega⟩
  · intro x hx
    have := hw.lt x (by simp [hx])
    have := nd.2.2 _ hx n (by simp)
    omega
  · intro x hx
    have := hw.lt x (by simp [hx])
    have hne : x ≠ n := by rintro rfl; exact (List.nodup_cons.mp nd.2.1).1 hx
    omega

lemma join_inverse {L R : Word} {n : ℕ} (hw : Full (n+1) (L ++ n::R))
    (hg : Good (L ++ n::R)) (hne : L ≠ []) :
    ∃ a i A B, L.length = a+1 ∧ i ≤ R.length ∧ Full (a+1) A ∧ Full R.length B ∧
      A.map (liftLeft (a+1) i) = L ∧ B.map (liftRight (a+1) i) = R := by
  obtain ⟨hl,hr,hsize⟩ := full_sides hw
  have hd := List.nodup_append.mp hw.nd
  obtain ⟨U,x,e,hx,hxl,_⟩ := s_end hd.1 hne
  have hu := ((good_split hw.nd hl hr e).mp hg).2.2.1
  have hv : Full (n+1) (U ++ (x::n::R)) := by
    rw [←List.singleton_append,←List.append_assoc,←e]
    exact ((s_perm hd.1).append_right _).trans hw
  have hf : Full U.length U := full_bottom hv (by
    intro u h v hv'
    simp only [List.mem_cons] at hv'
    rcases hv' with rfl|rfl|h'
    · exact hx u h
    · exact (hx u h).trans (hl _ hxl)
    · exact hu u h v ((s_perm (List.nodup_cons.mp hd.2.1).2).mem_iff.mpr h'))
  have hlen : L.length = U.length+1 := by
    rw [←(s_perm hd.1).length_eq,e,List.length_append,List.length_singleton]
  have h1 := size_lower hf.nd hx
  have h2 := hl x hxl
  let i := x-U.length
  have hi : i ≤ R.length := by unfold i; omega
  have he : U.length + i = x := Nat.add_sub_of_le h1
  have ha : Full (U.length + 1) (List.range (U.length+1)) := List.Perm.refl _
  have hb : Full R.length (List.range R.length) := List.Perm.refl _
  have hp : L.Perm ((List.range (U.length+1)).map (liftLeft (U.length+1) i)) := by
    apply (List.perm_ext_iff_of_nodup hd.1 (ha.nd.map (left_strict _ _).injective)).mpr
    intro z
    rw [←(s_perm hd.1).mem_iff,e,List.mem_append,List.mem_singleton,hf.mem,mem_left ha,he]
  obtain ⟨A,hA,hAL⟩ := unmap hp
  have hq := join_full hA hb (n:=n) (by omega) hi
  rw [joined,hAL] at hq
  have ep : (L ++ n::R).Perm (L ++ n::(List.range R.length).map (liftRight (U.length+1) i)) :=
    List.Perm.trans hw (List.Perm.symm hq)
  obtain ⟨B,hB,hBR⟩ := unmap (List.Perm.cons_inv ((List.perm_append_left_iff L).mp ep))
  exact ⟨U.length,i,A,B,hlen,hi,hA,hB,hAL,hBR⟩

noncomputable def gaps (B : Word) := insert 0 ((slots (stackSort B)).image Nat.succ)

lemma gap_lt {B : Word} {b i : ℕ} (hb : Full b B) (h : i ∈ gaps B) : i ≤ b := by
  rw [gaps,mem_insert,mem_image] at h
  rcases h with rfl | ⟨z,hz,rfl⟩
  · omega
  exact hb.stack.lt z (mem_slots.mp hz).1

lemma right_legal {B : Word} {b i : ℕ} (hb : Full b B) (a : ℕ) (hi : i ≤ b) :
    Legal (a+i) (stackSort (B.map (liftRight (a+1) i))) ↔ i ∈ gaps B := by
  rw [s_map hb.nd (right_strict _ _),gaps,mem_insert]
  cases i with
  | zero =>
    have : Legal (a+0) ((stackSort B).map (liftRight (a+1) 0)) := by
      apply legal_bot
      intro z hz
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hz
      simp [liftRight]
    exact iff_of_true this (Or.inl rfl)
  | succ i =>
    have he (z : ℕ) : a+(i+1) < liftRight (a+1) (i+1) z ↔ i < z := by
      simp only [liftRight,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
      split_ifs <;> omega
    simp [Legal,List.pairwise_map,he,mem_slots,hb.stack.mem,show i < b by omega]

def above (i : ℕ) (G : Finset ℕ) := (G.filter (i < ·)).card

lemma right_count {B : Word} {b : ℕ} (hb : Full b B) (a i : ℕ) :
    ((slots (stackSort (B.map (liftRight (a+1) i)))).filter (a+i < ·)).card =
       above i (gaps B) := by
  let f := liftRight (a+1) i
  have he (z : ℕ) : a+i < f z ↔ i < z.succ := by
    simp only [f,liftRight,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    split_ifs <;> omega
  rw [s_map hb.nd (right_strict _ _),slots_map (right_strict _ _)]
  change (((slots (stackSort B)).image f).filter (a+i < ·)).card = _
  rw [filter_image,card_image_of_injective _ (right_strict _ _).injective,above,gaps,filter_insert,
    if_neg (Nat.not_lt_zero _),filter_image,card_image_of_injective _ Nat.succ_injective]
  simp only [he]

lemma join_data {A B : Word} {a b n i : ℕ} (ha : Full (a+1) A) (hb : Full b B)
    (hn : n = a+b+1) (hi : i ≤ b) :
    (Good (joined n (a+1) i A B) ↔ Good A ∧ Good B ∧ i ∈ gaps B) ∧
    (i ∈ gaps B → leg (joined n (a+1) i A B) = leg A + above i (gaps B) + 1) := by
  have h := join_full ha hb hn hi
  unfold joined at *
  obtain ⟨hl,hr,_⟩ := full_sides h
  obtain ⟨U,he,hu⟩ := left_end (i:=i) ha
  have hlo : Lower U (stackSort (B.map (liftRight (a+1) i))) := by
    intro u hu' v hv
    have := hu.lt u hu'
    rw [s_map hb.nd (right_strict _ _),mem_right hb.stack hi] at hv
    omega
  constructor
  · rw [good_split h.nd hl hr he,good_map ha.nd (left_strict _ _),
      good_map hb.nd (right_strict _ _),right_legal hb a hi]
    simp only [hlo,true_and]
  · intro hg
    rw [leg_split h.nd hl hr he hlo ((right_legal hb a hi).mpr hg),
      leg_map ha.nd (left_strict _ _),right_count hb]

open scoped Classical in
noncomputable def words (n : ℕ) := (List.range n).permutations.toFinset.filter Good

lemma mem_words {W : Word} {n : ℕ} : W ∈ words n ↔ Full n W ∧ Good W := by
  classical
  simp [words,List.mem_permutations,Full]

lemma empty_good : Good [] := by simp [Good,Avoid,show stackSort [] = [] by rfl]
lemma empty_words : words 0 = {[]} := by
  ext W
  rw [mem_words,mem_singleton]
  exact ⟨fun h => h.1.zero,by rintro rfl; exact ⟨List.Perm.refl _,empty_good⟩⟩

noncomputable def choices (k : ℕ) (B : Word) := if k = 0 then {0} else gaps B

lemma choices_empty (k : ℕ) : choices k [] = {0} := by
  have hs : slots [] = ∅ := by ext; simp [mem_slots]
  simp [choices,gaps,show stackSort [] = [] by rfl,hs]

lemma joined_nil (n : ℕ) (B : Word) : joined n 0 0 [] B = n :: B := by
  simp [joined,show liftRight 0 0 = id by funext z; simp [liftRight]]

lemma joined_end (n : ℕ) (A : Word) : joined n n 0 A [] = A ++ [n] := by
  simp [joined,show liftLeft n 0 = id by funext z; simp [liftLeft]]

lemma base_joint {n : ℕ} {B : Word} (hb : Full n B) :
    Full (n+1) (n::B) ∧ (Good (n::B) ↔ Good B) ∧ leg (n::B) = leg B + 1 := by
  have hf : Full (n+1) (n::B) := by
    apply Full.mk (List.nodup_cons.mpr ⟨fun h => lt_irrefl n (hb.lt _ h),hb.nd⟩)
    intro z
    rw [List.mem_cons,hb.mem]
    omega
  have he := s_cat (A:=[]) (B:=B) (m:=n) hf.nd (by simp [Below]) hb.lt
  simp only [List.nil_append,show stackSort [] = [] by rfl] at he
  exact ⟨hf,by rw [Good,Good,he,avoid_top hb.stack.lt],
    by rw [leg,leg,he,leg_end hb.stack.lt]⟩

lemma joined_words {n k i : ℕ} {A B : Word} (hk : k ≤ n) (ha : A ∈ words k)
    (hb : B ∈ words (n-k)) (hi : i ∈ choices k B) :
    joined n k i A B ∈ words (n+1) := by
  obtain ⟨fa,ga⟩ := mem_words.mp ha
  obtain ⟨fb,gb⟩ := mem_words.mp hb
  cases k with
  | zero =>
    simp [choices] at hi
    subst i
    rw [fa.zero,joined_nil,mem_words]
    rw [Nat.sub_zero] at fb
    exact ⟨(base_joint fb).1,(base_joint fb).2.1.mpr gb⟩
  | succ a =>
    simp [choices] at hi
    have hu := gap_lt fb hi
    have he : n = a+(n-(a+1))+1 := by omega
    exact mem_words.mpr ⟨join_full fa fb he hu,(join_data fa fb he hu).1.mpr ⟨ga,gb,hi⟩⟩

abbrev Bundle := Σ _ : ℕ, Σ _ : Word, Σ _ : Word, ℕ

noncomputable def bundle (n : ℕ) : Finset Bundle :=
  (range (n+1)).sigma fun k => (words k).sigma fun _A =>
    (words (n-k)).sigma fun B => choices k B

def output (n : ℕ) (z : Bundle) := joined n z.1 z.2.2.2 z.2.1 z.2.2.1

lemma mem_bundle {n k i : ℕ} {A B : Word} :
    (⟨k,A,B,i⟩ : Bundle) ∈ bundle n ↔ k ≤ n ∧ A ∈ words k ∧ B ∈ words (n-k) ∧ i ∈ choices k B := by
  simp only [bundle,mem_sigma,mem_range,Nat.lt_succ_iff]

lemma output_mem {n : ℕ} {z : Bundle} (h : z ∈ bundle n) : output n z ∈ words (n+1) := by
  obtain ⟨k,A,B,i⟩ := z
  obtain ⟨hk,ha,hb,hi⟩ := mem_bundle.mp h
  exact joined_words hk ha hb hi

lemma joined_same_left {k i j : ℕ} {A A' : Word}
    (fa : Full k A) (fa' : Full k A') {B B' : Word}
    (hi : i ∈ choices k B) (hj : j ∈ choices k B')
    (he : A.map (liftLeft k i) = A'.map (liftLeft k j)) : i = j := by
  cases k with
  | zero => simp [choices] at hi hj; omega
  | succ a =>
    have hh : a+i ∈ A.map (liftLeft (a+1) i) := (mem_left fa).2 (Or.inr rfl)
    rw [he,mem_left fa'] at hh
    omega

lemma output_inj {n : ℕ} {z z' : Bundle} (hz : z ∈ bundle n) (hz' : z' ∈ bundle n)
    (he : output n z = output n z') : z = z' := by
  obtain ⟨k,A,B,i⟩ := z
  obtain ⟨j,A',B',i'⟩ := z'
  have h := (mem_words.mp (output_mem hz)).1
  have h' := (mem_words.mp (output_mem hz')).1
  obtain ⟨_,ha,_,hi⟩ := mem_bundle.mp hz
  obtain ⟨_,ha',_,hi'⟩ := mem_bundle.mp hz'
  have fa := (mem_words.mp ha).1
  have fa' := (mem_words.mp ha').1
  simp only [output,joined] at h h' he
  obtain ⟨hl,hr⟩ := top_inj (full_sides h).1 (full_sides h').1 he
  have heq := congrArg List.length hl
  simp only [List.length_map,fa.len,fa'.len] at heq
  subst j
  have hi0 := joined_same_left fa fa' hi hi' hl
  subst i'
  obtain rfl := List.map_injective_iff.mpr (left_strict k i).injective hl
  obtain rfl := List.map_injective_iff.mpr (right_strict k i).injective hr
  rfl

lemma output_surj {W : Word} {n : ℕ} (hw : W ∈ words (n+1)) :
    ∃ z ∈ bundle n, output n z = W := by
  obtain ⟨hf,hg⟩ := mem_words.mp hw
  obtain ⟨L,R,rfl⟩ := List.append_of_mem ((hf.mem n).2 (by omega))
  obtain ⟨hl,hr,hsize⟩ := full_sides hf
  by_cases hn : L = []
  · subst L
    simp only [List.nil_append] at hf hg
    have fr : Full n R := by
      apply Full.mk (List.nodup_cons.mp hf.nd).2
      intro z
      have hh := hf.mem z
      rw [List.mem_cons] at hh
      exact ⟨hr _,fun h => (hh.mpr (by omega)).resolve_left (by omega)⟩
    refine ⟨⟨0,[],R,0⟩,mem_bundle.mpr ⟨Nat.zero_le _,by simp [empty_words],?_,by simp [choices]⟩,
      joined_nil n R⟩
    simpa only [Nat.sub_zero] using mem_words.mpr ⟨fr,(base_joint fr).2.1.mp hg⟩
  obtain ⟨a,i,A,B,hlen,hi,ha,hb,hla,hrb⟩ := join_inverse hf hg hn
  have e : joined n (a+1) i A B = L ++ n::R := by rw [joined,hla,hrb]
  have he : n = a + R.length + 1 := by omega
  obtain ⟨ga,gb,hg'⟩ := (join_data ha hb he hi).1.mp (e.symm ▸ hg)
  refine ⟨⟨a+1,A,B,i⟩,mem_bundle.mpr ⟨by omega,mem_words.mpr ⟨ha,ga⟩,?_,?_⟩,e⟩
  · rw [show n-(a+1)=R.length by omega]
    exact mem_words.mpr ⟨hb,gb⟩
  · simpa [choices] using hg'

lemma sum_join (n : ℕ) {M : Type} [AddCommMonoid M] (g : Word → M) :
    ∑ W ∈ words (n+1), g W =
      ∑ k ∈ range (n+1), ∑ A ∈ words k, ∑ B ∈ words (n-k), ∑ i ∈ choices k B, g (joined n k i A B) := by
  have h : (∑ z ∈ bundle n, g (output n z)) = ∑ W ∈ words (n+1), g W := by
    apply Finset.sum_bij (fun z _ => output n z)
    · exact fun _ h => output_mem h
    · exact fun _ h _ k e => output_inj h k e
    · intro W hw
      obtain ⟨z,hz,e⟩ := output_surj hw
      exact ⟨z,hz,e⟩
    · intros; rfl
  rw [←h]
  simp only [bundle,Finset.sum_sigma,output]

lemma above_inj {G : Finset ℕ} {i j : ℕ} (hi : i ∈ G) (hj : j ∈ G)
    (he : above i G = above j G) : i = j := by
  have h (a b : ℕ) (hab : a < b) (hb : b ∈ G) : above b G < above a G := by
    apply card_lt_card
    refine ⟨?_,?_⟩
    · intro x hx
      obtain ⟨hu,hv⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hu,hab.trans hv⟩
    intro hsub
    exact lt_irrefl b (mem_filter.mp (hsub (mem_filter.mpr ⟨hb,hab⟩))).2
  rcases lt_trichotomy i j with hlt|heq|hgt
  · exact False.elim ((h i j hlt hj).ne he.symm)
  · exact heq
  exact False.elim ((h j i hgt hi).ne he)

lemma above_sum (G : Finset ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ G, f (above i G) = ∑ j ∈ range G.card, f j := by
  have h : Set.InjOn (fun i => above i G) G := fun _ hi _ hj e => above_inj hi hj e
  have he : G.image (fun i => above i G) = range G.card := by
    apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      apply mem_range.mpr
      exact card_lt_card ⟨filter_subset _ _,fun hs =>
        lt_irrefl _ (mem_filter.mp (hs hi)).2⟩
    rw [card_range,card_image_of_injOn h]
  rw [←he,sum_image h]

lemma gaps_size (B : Word) : (gaps B).card = leg B + 1 := by
  rw [gaps,card_insert_of_notMem (by simp),card_image_of_injective _ Nat.succ_injective,leg]

def combine (k a b : ℕ) (f : ℕ → ℕ) :=
  if k=0 then f (b+1) else ∑ z ∈ range (b+1), f (a+z+1)

lemma join_sum {n k : ℕ} {A B : Word} (hk : k < n) (ha : A ∈ words k)
    (hb : B ∈ words (n-k)) (f : ℕ → ℕ) :
    (∑ i ∈ choices k B, f (leg (joined n k i A B))) = combine k (leg A) (leg B) f := by
  have fa := (mem_words.mp ha).1
  have fb := (mem_words.mp hb).1
  cases k with
  | zero =>
    rw [Nat.sub_zero] at fb
    simp only [fa.zero,choices,if_true,sum_singleton,joined_nil,(base_joint fb).2.2,combine]
  | succ a =>
    simp only [choices,Nat.succ_ne_zero,if_false,combine]
    have he (i : ℕ) (hi : i ∈ gaps B) := (join_data fa fb (n:=n) (by omega) (gap_lt fb hi)).2 hi
    refine (sum_congr rfl (fun i hi => congrArg f (he i hi))).trans ?_
    rw [← gaps_size]
    exact above_sum _ (fun z => f (leg A + z + 1))

lemma join_value {n k i : ℕ} {A B : Word} (hk : k < n) (ha : A ∈ words k)
    (hb : B ∈ words (n-k)) (hi : i ∈ choices k B) :
    T (joined n k i A B) = X * T (A ++ [n]) * T B := by
  have hf := (mem_words.mp (joined_words hk.le ha hb hi)).1
  unfold joined at hf ⊢
  obtain ⟨hl,hr,_⟩ := full_sides hf
  have fa := (mem_words.mp ha).1
  have fb := (mem_words.mp hb).1
  have hn : B.map (liftRight k i) ≠ [] := by
    intro e
    have h := congrArg List.length e
    simp only [List.length_map,fb.len,List.length_nil] at h
    omega
  rw [t_hook hr hn hf.nd, t_map fb.nd (right_strict _ _)]
  have H : Below A n := fun z hz => lt_trans (fa.lt z hz) hk
  have hs := t_shift (fa.nd.map (left_strict k i).injective) hl
  rw [fert_map fa.nd (left_strict _ _),t_map fa.nd (left_strict _ _),t_shift fa.nd H] at hs
  have he : X * T (A ++ [n]) = X * T (A.map (liftLeft k i) ++ [n]) := by
    ext j
    have h := congrArg (coeff j) hs
    simp only [map_add] at h
    exact Nat.add_left_cancel h
  rw [he]

noncomputable def total (n t : ℕ) (f : ℕ → ℕ) :=
  ∑ W ∈ words n, coeff t (T W) * f (leg W)

lemma total_zero (t : ℕ) (f : ℕ → ℕ) : total 0 t f = catalan t * f 0 := by
  have he : leg [] = 0 := by
    have h : slots [] = ∅ := by ext; simp [mem_slots]
    simp [leg,show stackSort [] = [] by rfl,h]
  simp [total,empty_words,he]

lemma total_end {A : Word} {n : ℕ} (ha : A ∈ words n) :
    leg (A ++ [n]) = leg A + 1 := by
  have hf := (mem_words.mp ha).1
  rw [leg,leg,s_top hf.nd hf.lt,leg_end hf.stack.lt]

lemma mixed_coeff {A B : Word} {n : ℕ} (ha : A.Nodup) (hl : Below A n) (t : ℕ) :
    coeff t ((X : PowerSeries ℕ) * T (A ++ [n]) * T B) =
      ∑ j ∈ range t, coeff (j+1) (T A) * coeff (t-1-j) (T B) := by
  have hd (j : ℕ) : coeff (j+1) (T A) = coeff j (T (A ++ [n])) := by
    rw [t_shift ha hl,map_add,coeff_succ_C,zero_add,coeff_succ_X_mul]
  cases t with
  | zero => simp
  | succ t =>
    rw [mul_assoc,coeff_succ_X_mul,coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (T (A ++ [n])) * coeff j (T B))]
    simp only [hd,Nat.add_sub_cancel]

lemma total_succ (n t : ℕ) (f : ℕ → ℕ) :
    total (n+1) t f =
    total n (t+1) (fun a => f (a+1)) +
      ∑ k ∈ range n, ∑ j ∈ range t, total k (j+1) fun a =>
        total (n-k) (t-1-j) fun b => combine k a b f := by
  unfold total
  rw [sum_join,sum_range_succ,add_comm]
  congr 1
  · simp only [Nat.sub_self,empty_words,sum_singleton,choices_empty,joined_end]
    apply sum_congr rfl
    intro A ha
    have hf := (mem_words.mp ha).1
    rw [total_end ha,t_shift hf.nd hf.lt,map_add,coeff_succ_C,zero_add,coeff_succ_X_mul]
  apply sum_congr rfl
  intro k hk
  have hkn := mem_range.mp hk
  rw [Finset.sum_comm (s:=range t)]
  apply sum_congr rfl
  intro A ha
  have fa := (mem_words.mp ha).1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s:=range t)]
  apply sum_congr rfl
  intro B hb
  simp_rw [← mul_assoc,← Finset.sum_mul,← mixed_coeff fa.nd
    (show Below A n from fun z hz => lt_trans (fa.lt z hz) hkn),← join_sum hkn ha hb,
    Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [join_value hkn ha hb hi]

lemma sort_three {n : ℕ} {W : Word} (hw : Full n W) :
    stackSort (stackSort (stackSort W)) = List.range n ↔ Good (stackSort W) := by
  rw [Good,avoid_sorted hw.stack.stack.nd]
  exact ⟨fun e => e.symm ▸ List.pairwise_lt_range,
    fun hp => List.Perm.eq_of_pairwise (fun _ _ _ _ ha hb => False.elim (lt_asymm ha hb))
      hp List.pairwise_lt_range hw.stack.stack.stack⟩

lemma count_three (n : ℕ) : A134664 n = total n 0 (fun _ => 1) := by
  classical
  let D := (List.range n).permutations.toFinset.filter fun W => stackSort (stackSort (stackSort W)) = List.range n
  let E := (words n).sigma fiber
  have hm {W : Word} : W ∈ D ↔ Full n W ∧ stackSort (stackSort (stackSort W)) = List.range n := by
    simp [D,Full,List.mem_permutations]
  have hc : E.card = D.card := by
    apply Finset.card_bij (fun z _ => z.2)
    · rintro ⟨W,V⟩ h
      obtain ⟨wh,vh⟩ := mem_sigma.mp h
      obtain ⟨hw,gw⟩ := mem_words.mp wh
      obtain ⟨hp,he⟩ := mem_fiber.mp vh
      have fv : Full n V := hp.trans hw
      exact hm.mpr ⟨fv,(sort_three fv).mpr (by rwa [he])⟩
    · rintro ⟨W,V⟩ hz ⟨Y,U⟩ hu e
      change V = U at e
      subst U
      have h := (mem_fiber.mp (mem_sigma.mp hz).2).2
      have k := (mem_fiber.mp (mem_sigma.mp hu).2).2
      obtain rfl := h.symm.trans k
      rfl
    · intro V hv
      obtain ⟨fv,sv⟩ := hm.mp hv
      exact ⟨⟨stackSort V,V⟩,mem_sigma.mpr ⟨mem_words.mpr ⟨fv.stack,(sort_three fv).mp sv⟩,
        fiber_of_s fv.nd rfl⟩,rfl⟩
  change D.card = _
  rw [←hc]
  simp [E,total,t_zero,fert,Finset.card_sigma]

lemma leg_bound {W : Word} {n : ℕ} (hw : Full n W) : leg W ≤ n := by
  classical
  calc
    _ ≤ (stackSort W).toFinset.card := Finset.card_filter_le _ _
    _ = n := (List.toFinset_card_of_nodup hw.stack.nd).trans hw.stack.len

/-- Coefficients live in independent 32-bit fields. An entire unnormalized
diagonal sum has less than 2^32 terms, including multiplicities. -/
abbrev base : ℕ := 4294967296
def digit (z i : ℕ) := (z >>> (32*i)) % base
def brush : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + base * brush n

lemma digit_zero (z : ℕ) : digit z 0 = z % base := by simp [digit]

lemma digit_succ (z i : ℕ) : digit z (i+1) = digit (z / base) i := by
  unfold digit
  rw [show 32*(i+1)=32+32*i by omega,Nat.shiftRight_add,Nat.shiftRight_eq_div_pow z 32]

lemma digit_cons {a : ℕ} (ha : a < base) (n : ℕ) :
    digit (a + base*n) 0 = a ∧ ∀ i, digit (a + base*n) (i+1) = digit n i := by
  constructor
  · rw [digit_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
  intro i
  rw [digit_succ,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt ha,zero_add]

lemma digit_brush (d i : ℕ) (hi : i < d) : digit (brush d) i = 1 := by
  induction d generalizing i with
  | zero => omega
  | succ d ih =>
    rw [brush]
    have hh := digit_cons (by decide : 1 < base) (brush d)
    cases i with
    | zero => exact hh.1
    | succ i => exact (hh.2 i).trans (ih i (by omega))

lemma brushed (z d i : ℕ) (hi : i < d) :
    digit (z &&& brush d) i = digit z i % 2 := by
  have he : digit (z &&& brush d) i = digit z i &&& digit (brush d) i := by
    unfold digit
    rw [Nat.shiftRight_and_distrib]
    exact Nat.and_mod_two_pow (n:=32)
  rw [he,digit_brush _ _ hi]
  exact Nat.and_two_pow_sub_one_eq_mod _ 1

def bake (d : ℕ) (c : ℕ → ℕ) := ∑ i ∈ range d, c i * base^i

lemma bake_step (d : ℕ) (c : ℕ → ℕ) :
    bake (d+1) c = c 0 + base * bake d (fun i => c (i+1)) := by
  rw [bake,bake,sum_range_succ',pow_zero,mul_one,add_comm,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ]; ring

lemma digit_bake {d : ℕ} {c : ℕ → ℕ} (h : ∀ j < d, c j < base) (i : ℕ) (hi : i < d) :
    digit (bake d c) i = c i := by
  induction d generalizing i c with
  | zero => omega
  | succ d ih =>
    rw [bake_step]
    have hh := digit_cons (h 0 (by omega)) (bake d (fun j => c (j+1)))
    cases i with
    | zero => exact hh.1
    | succ i => exact (hh.2 i).trans (ih (c:=fun j => c (j+1))
        (fun j hj => h _ (by omega)) i (by omega))

lemma bake_digit (d z : ℕ) (hz : z < base^d) : bake d (digit z) = z := by
  induction d generalizing z with
  | zero => simp [bake] at *; omega
  | succ d ih =>
    rw [bake_step,digit_zero]
    simp only [digit_succ]
    rw [ih _ ((Nat.div_lt_iff_lt_mul (by decide : 0 < base)).mpr (by rwa [←pow_succ])),
      Nat.mod_add_div]

abbrev Weight := (ℕ → ℕ) → ℕ
def unitAt (i j : ℕ) := if i=j then 1 else 0
def Table (d : ℕ) (F : Weight) : Prop :=
  ∀ f, F f = ∑ i ∈ range (d+1), F (unitAt i) * f i

def mass (F : Weight) := F (fun _ => 1)

lemma Table.point {d i : ℕ} (hi : i ≤ d) (c : ℕ) :
    Table d (fun f => c * f i) := by
  intro f
  simp [unitAt,hi]

lemma Table.sum {ι : Type} {d : ℕ} {s : Finset ι} {F : ι → Weight}
    (h : ∀ k ∈ s, Table d (F k)) : Table d (fun f => ∑ k ∈ s, F k f) := by
  intro f
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (s:=range (d+1))]
  exact Finset.sum_congr rfl fun k hk => h k hk f

lemma Table.scale {d : ℕ} {F : Weight} (h : Table d F) (c : ℕ) :
    Table d (fun f => c * F f) := by
  intro f
  dsimp only
  rw [h f,Finset.mul_sum]
  simp only [mul_assoc]

lemma Table.nest {d e : ℕ} {F : Weight} {G : ℕ → Weight}
    (h : Table d F) (hg : ∀ i ≤ d, Table e (G i)) :
    Table e (fun f => F (fun i => G i f)) := by
  have he : (fun f => F (fun i => G i f)) =
      (fun f => ∑ i ∈ range (d+1), F (unitAt i) * G i f) := by
    funext f
    exact h _
  rw [he]
  exact Table.sum (F:=fun i f => F (unitAt i)*G i f)
    fun i hi => (hg i (Nat.le_of_lt_succ (mem_range.mp hi))).scale _

lemma Table.add {d : ℕ} {F G : Weight} (h : Table d F) (k : Table d G) :
    Table d (fun f => F f + G f) := by
  intro f
  dsimp only
  rw [h f,k f]
  simp only [add_mul,Finset.sum_add_distrib]

lemma Table.expand {d : ℕ} {F : Weight} (h : Table d F) :
    F (fun i => base^i) = bake (d+1) (fun i => F (unitAt i)) := h _

lemma Table.bound {d : ℕ} {F : Weight} (h : Table d F) {i : ℕ} (hi : i < d+1) :
    F (unitAt i) ≤ mass F := by
  unfold mass
  rw [h (fun _ => 1)]
  simp only [mul_one]
  exact single_le_sum (f:=fun j => F (unitAt j)) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)

lemma mod_sum {ι : Type} {s : Finset ι} {f g : ι → ℕ}
    (h : ∀ i ∈ s, f i ≡ g i [MOD 2]) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [MOD 2] := by
  classical
  induction s using Finset.induction with
  | empty => simp [Nat.ModEq]
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

def readAt (d z : ℕ) : Weight := fun f => ∑ i ∈ range (d+1), digit z i * f i
def Written (d z : ℕ) (F : Weight) :=
  z < base^(d+1) ∧ (∀ i ≤ d, digit z i ≤ 1) ∧ ∀ f, readAt d z f ≡ F f [MOD 2]

lemma brush_lt (d : ℕ) : brush d < base^d := by
  induction d with
  | zero => simp [brush]
  | succ d ih =>
    rw [brush,pow_succ]
    unfold base at *; omega

lemma normalize {d z : ℕ} {F : Weight} (h : Table d F) (hu : mass F < base)
    (hz : z = F (fun i => base^i)) :
    Written d (z &&& brush (d+1)) F := by
  have he (i : ℕ) (hi : i < d+1) :
      digit (z &&& brush (d+1)) i = F (unitAt i)%2 := by
    rw [brushed _ _ _ hi,hz,h.expand,digit_bake (fun j hj => (h.bound hj).trans_lt hu) i hi]
  refine ⟨Nat.and_le_right.trans_lt (brush_lt _),fun i hi => ?_,?_⟩
  · rw [he i (by omega)]; omega
  intro f
  rw [readAt,h f]
  apply mod_sum
  intro i hi
  rw [he _ (mem_range.mp hi)]
  exact Nat.ModEq.mul_right _ (Nat.mod_modEq _ _)

lemma read_table (d z : ℕ) : Table d (readAt d z) := by
  unfold readAt
  exact Table.sum (F:=fun i f => digit z i * f i) fun i hi =>
    Table.point (Nat.le_of_lt_succ (mem_range.mp hi)) _

lemma read_mass {d z : ℕ} {F : Weight} (h : Written d z F) : mass (readAt d z) ≤ d+1 := by
  unfold mass readAt
  simp only [mul_one]
  calc
    _ ≤ ∑ _i ∈ range (d+1), 1 := sum_le_sum fun i hi => h.2.1 i (by simpa using hi)
    _ = _ := by simp

lemma read_base {d z : ℕ} {F : Weight} (h : Written d z F) :
    readAt d z (fun i => base^i) = z := bake_digit _ _ h.1

lemma Written.swap {d z : ℕ} {F G : Weight} (h : Written d z F)
    (e : ∀ g, F g ≡ G g [MOD 2]) : Written d z G :=
  ⟨h.1,h.2.1,fun f => (h.2.2 f).trans (e f)⟩

lemma total_mod {n t : ℕ} {f g : ℕ → ℕ} (h : ∀ i ≤ n, f i ≡ g i [MOD 2]) :
    total n t f ≡ total n t g [MOD 2] := by
  apply mod_sum
  intro W hw
  exact (h _ (leg_bound (mem_words.mp hw).1)).mul_left _

/-- Evaluate against the lower tail of the label set. The shift passes
one field to the right, and the low bit of the previous result supplies
the accumulated parity. -/
def cumulative : ℕ → ℕ → ℕ
  | 0,z => z%2
  | d+1,z =>
    let v := cumulative d (z/base)
    (z+v)%2 + base*v

lemma cum_lt (d z : ℕ) : cumulative d z < base^(d+1) := by
  induction d generalizing z with
  | zero => rw [cumulative,pow_one]; unfold base; omega
  | succ d ih =>
    rw [cumulative,pow_succ]
    have := ih (z/base)
    unfold base at *
    omega

lemma cum_digits (d z i : ℕ) (hi : i ≤ d) : digit (cumulative d z) i ≤ 1 := by
  induction d generalizing z i with
  | zero =>
    obtain rfl : i = 0 := by omega
    rw [cumulative,digit_zero]
    unfold base; omega
  | succ d ih =>
    rw [cumulative]
    have hh := digit_cons (show (z + cumulative d (z/base))%2 < base by unfold base; omega)
      (cumulative d (z/base))
    cases i with
    | zero => rw [hh.1]; omega
    | succ i => rw [hh.2]; exact ih _ _ (by omega)

def upto (f : ℕ → ℕ) (k : ℕ) := ∑ j ∈ range (k+1), f j

lemma upto_succ (f : ℕ → ℕ) (k : ℕ) : upto f (k+1) = upto (fun i => f (i+1)) k + f 0 :=
  sum_range_succ' _ _

lemma read_step (d z : ℕ) (f : ℕ → ℕ) :
    readAt (d+1) z f = readAt d (z/base) (fun i => f (i+1)) + digit z 0*f 0 := by
  rw [readAt,sum_range_succ',readAt]
  simp only [digit_succ]

lemma read_add (d z : ℕ) (f g : ℕ → ℕ) :
    readAt d z (fun i => f i + g i) = readAt d z f + readAt d z g := by
  simp only [readAt,mul_add,sum_add_distrib]

lemma read_const (d z c : ℕ) :
    readAt d z (fun _ => c) = readAt d z (fun _ => 1) * c := by
  simp [readAt,Finset.sum_mul]

lemma read_zero (z : ℕ) : digit z 0 ≡ z [MOD 2] := by
  rw [digit_zero]
  exact Nat.mod_mod_of_dvd z (by decide : 2 ∣ base)

lemma cumulative_total (d z : ℕ) :
    cumulative d z ≡ readAt d z (fun _ => 1) [MOD 2] := by
  induction d generalizing z with
  | zero =>
    simp only [cumulative,readAt,mul_one]
    exact (Nat.mod_modEq z 2).trans (read_zero z).symm
  | succ d ih =>
    rw [cumulative,read_step,mul_one,add_comm _ (digit z 0)]
    have hx : base * cumulative d (z/base) ≡ 0 [MOD 2] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (by decide) _)
    have hv := (Nat.mod_modEq (z + cumulative d (z/base)) 2).trans
      ((read_zero z).symm.add (ih _))
    simpa using hv.add hx

lemma read_cumulative (d z : ℕ) (f : ℕ → ℕ) :
    readAt d (cumulative d z) f ≡ readAt d z (upto f) [MOD 2] := by
  induction d generalizing z f with
  | zero =>
    simp only [readAt,upto]
    exact ((read_zero _).trans ((cumulative_total 0 z).trans (by
      simp [readAt,Nat.ModEq]))).mul_right _
  | succ d ih =>
    have hs : cumulative (d+1) z / base = cumulative d (z/base) := by
      rw [cumulative,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt (by unfold base; omega),zero_add]
    have he : (fun i => upto f (i+1)) = fun i => upto (fun j => f (j+1)) i + f 0 :=
      funext (upto_succ f)
    rw [read_step,hs,read_step (z:=z),he,read_add,read_const,show upto f 0 = f 0 by simp [upto],
      add_assoc,←add_mul]
    have hz := (read_zero _).trans (cumulative_total (d+1) z)
    rw [read_step,mul_one] at hz
    exact (ih _ _).add (hz.mul_right _)

lemma cum_written {d z : ℕ} {F : Weight} (h : Written d z F) :
    Written d (cumulative d z) (fun f => F (upto f)) :=
  ⟨cum_lt d z,fun i hi => cum_digits d z i hi,
    fun f => (read_cumulative d z f).trans (h.2.2 _)⟩

/-- The pair held for each state is the leg distribution and its suffix
sums, both taken modulo two. -/
abbrev RowEntry := ℕ × ℕ
def correct (n t : ℕ) (v : RowEntry) :=
  Written n v.1 (total n t) ∧ Written n v.2 (fun f => total n t (upto f))
def evalPair (k : ℕ) (v : RowEntry) := if k = 0 then v.1 else v.2

lemma evalPair_correct {a b j l : ℕ} {u v : RowEntry}
    (hu : correct a j u) (hv : correct b l v) (f : ℕ → ℕ) :
    readAt a u.1 (fun i => readAt b (evalPair a v) (fun r => f (i+r+1))) ≡
      total a j (fun i => total b l fun r => combine a i r f) [MOD 2] := by
  refine (hu.1.2.2 _).trans ?_
  apply total_mod
  intro i hi
  by_cases h : a = 0
  · have he : i = 0 := by omega
    rw [evalPair,if_pos h,he]
    simpa [combine,h] using hv.1.2.2 (fun r => f (r+1))
  · rw [evalPair,if_neg h]
    simp only [combine,if_neg h]
    exact hv.2.2.2 (fun r => f (i+r+1))

lemma evalPair_written {a b l : ℕ} {v : RowEntry}
    (hv : correct b l v) :
    Written b (evalPair a v) (fun f => if a=0 then total b l f else total b l (upto f)) := by
  by_cases h : a=0
  · simpa [evalPair,h] using hv.1
  · simpa [evalPair,h] using hv.2

def allPairs (n t : ℕ) (db : ℕ → ℕ → RowEntry) : Weight := fun f =>
  readAt n (db n (t+1)).1 (fun a => f (a+1)) +
    ∑ k ∈ range n, ∑ j ∈ range t,
      readAt k (db k (j+1)).1 fun i =>
        readAt (n-k) (evalPair k (db (n-k) (t-1-j))) fun r => f (i+r+1)

lemma table_pairs (n t : ℕ) (db : ℕ → ℕ → RowEntry) : Table (n+1) (allPairs n t db) := by
  unfold allPairs
  apply Table.add
  · refine (read_table n _).nest (G:=fun a f => f (a+1)) ?_
    exact fun a ha => by simpa only [one_mul] using
      (Table.point (d:=n+1) (i:=a+1) (by omega) 1)
  apply Table.sum
  intro k hk
  apply Table.sum
  intro j hj
  refine (read_table k _).nest (G:=fun i f =>
    readAt (n-k) (evalPair k (db (n-k) (t-1-j))) fun r => f (i+r+1)) ?_
  intro i hi
  refine (read_table (n-k) _).nest (G:=fun r f => f (i+r+1)) ?_
  intro r hr
  have := mem_range.mp hk
  simpa only [one_mul] using Table.point (d:=n+1) (i:=i+r+1) (by omega) 1

def Before (n t : ℕ) (db : ℕ → ℕ → RowEntry) :=
  correct n (t+1) (db n (t+1)) ∧
  ∀ k < n, ∀ j < t, correct k (j+1) (db k (j+1)) ∧
    correct (n-k) (t-1-j) (db (n-k) (t-1-j))


lemma mass_pairs {n t : ℕ} {db : ℕ → ℕ → RowEntry} (h : Before n t db)
    (hn : n < 196) (ht : t < 196) : mass (allPairs n t db) < base := by
  unfold mass allPairs
  refine lt_of_le_of_lt (Nat.add_le_add (read_mass h.1.1)
    (show _ ≤ ∑ _k ∈ range n, ∑ _j ∈ range t, (196:ℕ)*196 from ?_)) ?_
  · apply sum_le_sum
    intro k hk
    have hkn := mem_range.mp hk
    apply sum_le_sum
    intro j hj
    obtain ⟨hu,hv⟩ := h.2 k hkn j (mem_range.mp hj)
    rw [read_const]
    have hx := read_mass hu.1
    have hy := read_mass (evalPair_written (a:=k) hv)
    exact Nat.mul_le_mul (hx.trans (by omega)) (hy.trans (by omega))
  · simp only [sum_const,card_range,smul_eq_mul]
    have ha := Nat.mul_le_mul (show n ≤ 196 by omega)
      (Nat.mul_le_mul_right (196*196) (show t ≤ 196 by omega))
    unfold base
    omega

lemma pairs_mod {n t : ℕ} {db : ℕ → ℕ → RowEntry} (h : Before n t db)
    (f : ℕ → ℕ) : allPairs n t db f ≡ total (n+1) t f [MOD 2] := by
  rw [total_succ]
  apply Nat.ModEq.add (h.1.1.2.2 _)
  apply mod_sum
  intro k hk
  apply mod_sum
  intro j hj
  obtain ⟨hu,hv⟩ := h.2 k (mem_range.mp hk) j (mem_range.mp hj)
  exact evalPair_correct hu hv f

def addUp (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => addUp f n + f n

lemma addUp_eq (f : ℕ → ℕ) (n : ℕ) : addUp f n = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp [addUp]
  | succ n ih => rw [addUp,ih,sum_range_succ]

def calculate (n t : ℕ) (db : ℕ → ℕ → RowEntry) :=
  let u := (db n (t+1)).1
  let v := addUp (fun k =>
    addUp (fun j => (db k (j+1)).1 * evalPair k (db (n-k) (t-1-j))) t) n
  (base * (u+v)) &&& brush (n+2)

lemma read_mul (n z c : ℕ) (g : ℕ → ℕ) :
    readAt n z (fun i => c*g i) = c*readAt n z g := by
  rw [readAt,readAt,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma pairs_eval {n t : ℕ} {db : ℕ → ℕ → RowEntry} (h : Before n t db) :
    calculate n t db = allPairs n t db (fun i => base^i) &&& brush (n+2) := by
  unfold calculate allPairs
  simp only [addUp_eq]
  congr 1
  rw [mul_add,Finset.mul_sum]
  congr 1
  · have e : (fun i => base^(i+1)) = fun i => base * base^i := by funext i; rw [pow_succ,mul_comm]
    rw [e,read_mul,read_base h.1.1]
  apply sum_congr rfl
  intro k hk
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  obtain ⟨hu,hv⟩ := h.2 k (mem_range.mp hk) j (mem_range.mp hj)
  have hz := read_base (evalPair_written (a:=k) hv)
  have he (i : ℕ) :
      readAt (n-k) (evalPair k (db (n-k) (t-1-j))) (fun r => base^(i+r+1)) =
        (base*evalPair k (db (n-k) (t-1-j)))*base^i := by
    have eq : (fun r => base^(i+r+1)) = fun r => (base*base^i)*base^r := by
      funext r
      rw [pow_succ,pow_add]; ring
    rw [eq,read_mul,hz]; ring
  simp only [he]
  rw [read_mul,read_base hu.1]
  ring

lemma calculated {n t : ℕ} {db : ℕ → ℕ → RowEntry} (h : Before n t db)
    (hn : n < 196) (ht : t < 196) :
    Written (n+1) (calculate n t db) (total (n+1) t) := by
  rw [pairs_eval h]
  exact (normalize (table_pairs n t db) (mass_pairs h hn ht) rfl).swap (pairs_mod h)

def catCheck (db : ℕ → ℕ → RowEntry) : ℕ → ℕ
  | 0 => 1
  | m+1 => addUp (fun j => (db 0 j).1 * (db 0 (m-j)).1) (m+1) % 2

def checkAll (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | m+1 => p m && checkAll p m

lemma checkAll_ok {p : ℕ → Bool} {m : ℕ} (h : checkAll p m = true)
    {i : ℕ} (hi : i < m) : p i = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [checkAll,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hlt
    · exact h.1
    exact ih h.2 hlt

def audit (db : ℕ → ℕ → RowEntry) (n t : ℕ) :=
  let v := db n t
  (v.1 == (match n with
    | 0 => catCheck db t
    | k+1 => calculate k t db)) && (v.2 == cumulative n v.1)

def diagonal (db : ℕ → ℕ → RowEntry) (m : ℕ) :=
  checkAll (fun n => audit db n (m-n)) (m+1)

lemma head_parity {db : ℕ → ℕ → RowEntry} {t : ℕ}
    (h : correct 0 t (db 0 t)) :
    (db 0 t).1 ≡ catalan t [MOD 2] := by
  have hh := h.1.2.2 (fun _ => 1)
  simp only [readAt,Nat.zero_add,range_one,sum_singleton,total_zero,mul_one] at hh
  exact (read_zero _).symm.trans hh

lemma cat_ok {db : ℕ → ℕ → RowEntry} {t : ℕ}
    (h : ∀ s < t, correct 0 s (db 0 s)) :
    Written 0 (catCheck db t) (total 0 t) := by
  have he : catCheck db t ≤ 1 ∧ catCheck db t ≡ catalan t [MOD 2] := by
    cases t with
    | zero => simp [catCheck,Nat.ModEq]
    | succ m =>
      rw [catCheck,catalan_succ',Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => catalan i * catalan j),addUp_eq]
      refine ⟨by omega,(Nat.mod_modEq _ 2).trans ?_⟩
      apply mod_sum
      intro j hj
      exact (head_parity (h _ (mem_range.mp hj))).mul (head_parity (h _ (by omega)))
  have h0 : catCheck db t < base := lt_of_le_of_lt he.1 (by decide)
  have hd : digit (catCheck db t) 0 = catCheck db t := by
    rw [digit_zero,Nat.mod_eq_of_lt h0]
  refine ⟨by simpa using h0,?_,?_⟩
  · intro i hi
    obtain rfl : i=0 := by omega
    exact hd.le.trans he.1
  · intro f
    simp only [readAt,Nat.zero_add,range_one,sum_singleton,total_zero,hd]
    exact he.2.mul_right _

lemma audited {db : ℕ → ℕ → RowEntry}
    (h : ∀ m < 196, diagonal db m = true)
    (n t : ℕ) (hl : n+t < 196) : correct n t (db n t) := by
  have ha : audit db n t = true := by
    have hh := checkAll_ok (p:=fun i => audit db i (n+t-i)) (m:=n+t+1)
      (h _ hl) (i:=n) (by omega)
    simpa using hh
  unfold audit at ha
  simp only [Bool.and_eq_true,beq_iff_eq] at ha
  have hc : Written n (db n t).1 (total n t) := by
    rw [ha.1]
    cases n with
    | zero =>
      apply cat_ok
      intro s hs
      exact audited h 0 s (by omega)
    | succ n =>
      refine calculated (n:=n) (t:=t) (db:=db) ?_ (by omega) (by omega)
      refine ⟨audited h n (t+1) (by omega),?_⟩
      intro k hk j hj
      exact ⟨audited h _ _ (by omega),audited h _ _ (by omega)⟩
  exact ⟨hc,ha.2.symm ▸ cum_written hc⟩
termination_by (n+t,n)
decreasing_by all_goals simp_wf; all_goals omega

def readAnswer (db : ℕ → ℕ → RowEntry) (m : ℕ) :=
  addUp (fun j => addUp (fun i => digit (db (j+1) 0).1 i) (j+2) % 2) m

lemma readAnswer_ok {db : ℕ → ℕ → RowEntry} (h : ∀ m < 196, diagonal db m = true)
    {m : ℕ} (hm : m < 196) : readAnswer db m = A324918 m := by
  rw [readAnswer,addUp_eq,A324918]
  have he : Icc 1 m = (range m).image Nat.succ := by
    ext i
    simp only [mem_Icc,mem_image,mem_range]
    constructor
    · intro hi
      exact ⟨i-1,by omega,by omega⟩
    rintro ⟨j,hj,rfl⟩
    omega
  rw [he,sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
  apply sum_congr rfl
  intro j hj
  have hjm := mem_range.mp hj
  have hh := (audited h (j+1) 0 (by omega)).1.2.2 (fun _ => 1)
  rw [addUp_eq,count_three]
  simp only [readAt,mul_one,Nat.ModEq] at hh
  exact hh


-- One triangular array of bits per odd diagonal. Row n has n+1 entries.
def data (m : ℕ) : ℕ :=
  if m < 99 then
    if m < 49 then
      if m < 25 then
        if m < 13 then
          if m < 7 then
            if m < 3 then
              0x5
            else
              if m < 5 then
                0x5
              else
                0x186300
          else
            if m < 9 then
              0xc0305
            else
              if m < 11 then
                0x681a0d00106300
              else
                0x54180100080000
        else
          if m < 19 then
            if m < 15 then
              0x1e807a03d03279838dc0000000
            else
              if m < 17 then
                0x4000400f800001500055800cc0040305
              else
                0x6172185c8c2c40cc98da065011000541980c0106300
          else
            if m < 21 then
              0x5400054515e987dc078400400b200000400011980100080000
            else
              if m < 23 then
                0x19f6e867dba33ef503b821e08001acc7c0002999e01902f03279838dc0000000
              else
                0x1050001050cf9660003b31dbb0005451fb180000004000004000001600045800000000000
      else
        if m < 37 then
          if m < 31 then
            if m < 27 then
              0x8f38a023ce2811efb403b5388ba4e66eef31f4a0008c6eeb8053405440cc988a06301200000000000000000
            else
              if m < 29 then
                0x453400045340407128019fc4101e000014288a9de0060c001350000000f70065c070400400fc00000000000000000000000
              else
                0x1638c00058e30002e59000c8f7806793e83ab5b01c46540019881eeb2012620223d03bc81e718017cc780000000000000000000000000000000
          else
            if m < 33 then
              0x4108c0004108c00072de40003e3200a95f90005008059473000024c0c6ecc00053845ee20003b31da90005451a800000c0c0000004400000300010000cc0040305
            else
              if m < 35 then
                0x6015d8a0180576280c00bb1c000aa00818038a140095fa300d90730009f2c6367ec019145c0d920c03b6588a79a66fe731cec0000050401818000000000050006003000541980c0106300
              else
                0x147f04000147f04500d292b9803c5ae4007114e4004036a00187b100060e11004704d00014740182f20018624100da40015688a7c00000000024000001001981800080000004e00000400011980100080000
        else
          if m < 43 then
            if m < 39 then
              0x19fec1c22867fb0708a33fd013c503fe1c1fe1ff6b7ef800179d0cc067338c00209a419e9240800a9aca00f7a3d00cb8be06788083ade041c73b80000018181800039000270004a0079800d00040002999e01902f03279838dc0000000
            else
              if m < 41 then
                0x1031c800001031c80cff4d476c0000459e031fd9ea6b00001855c50089e04980197230003a223800012938019d4a00003e3d009897600051400584e38000000000080000000000480000000011000001053180000004000004000001600045800000000000
              else
                0x68f993dc101a3e64f7040d1f3af5f80039a51ca610bebcee0066c951a9c31cef3b0a00029a7b40ef9211b8007d9e64005f962800a4764180c021400f1dbf00dbba2000007c68786f80085d0008ed000036005d840010e003a50008c6eeb8053405440cc988a06301200000000000000000
          else
            if m < 45 then
              0x404b2604000404b26045402bc473f9819911c66c100959c13800011a0d208aa0b8d7000678f9f000059448b00015e5ce00034e308002396d80066c9c0004024f801af664000006c000079d000000000115580018600093b400014004e560060c001350000000f70065c070400400fc00000000000000000000000
            else
              if m < 47 then
                0x1e9d2932ea807a74a4cbaa03d1a70e3050336990686e7980a9173183a8fb3e43cdc56bfd408000e84eea80165d167e0132142d2020130a6d03fe3dba21ff16e030002fb294c05dac8000003ef81e9aedc000297e000041300077fe0001c6000eb8c00b5300019881eeb2012620223d03bc81e718017cc780000000000000000000000000000000
              else
                0x41542355100041542355100f8d68d623e0003fe534190156b3bd8e2000554e6bb655917e2a4f0000005c7a4cc6c3f7b640000587730459a6fd9c0000440df31fdb14b1000018af8500ef3081800002600040c558000104000044944000000f0033c8b00001480000c6000024c0c6e0000053841ea60003b31daa0005441a8000000000000000000000000000000000000000
    else
      if m < 73 then
        if m < 61 then
          if m < 55 then
            if m < 51 then
              0x173d36d051a005cf4db4146802c78c927a940ccceae305480da034008ac065913cca680115a4d1d49000988146123402a8f2db199044d4e4c0d993a31540395cc8e510a163d9b466c923c7031fc1941c000009afe611301218000421d000095ec8000f798000fd1c000642070002bc50009f2c6377b801915c40d920003b6588e7ca66fe131cef000000000000000000000000000000000000000000000000
            else
              if m < 53 then
                0x546ffc1ac4000546ffc1ac4015fd2a74ebf807db8e48da8407870cd80128004066c7f2680b2c7c8cce40006d1aa6a700433d06bb100015118dfa1182916b1918186a946f4101fdb9a0400015e2a888a6e59e8a000007dd00005727180000050540000c74a0001e523c001749e4000113580028b500060e11004506d00014740192e200187a4108db40015688e7880000000000000000000000000000000000000000000000000000000000
              else
                0x90a0ff7b5080024283fded4200109636068b10047bb1f6ac4a01f61b43f1f5001abcdb1d35807c2231723e8002fbf207f4806102204c6a019af98e3be02f7a7b298c0335db6978279813565bb03ae6d6db10dc626aa5e800002138e99ef1ebb020000259270000210e40000259460007d1a300038c038003ac12c00209a419e93d8800abaea00f5a3500cf8860678f883a5e3c1cf364000000000000000000000000000000000000000000000000000000000000000000000
          else
            if m < 57 then
              0x10575049325000105750493250006977151cd6a0003bad2277dd00244ee4ecf0a00054cb3b4e4001fa92164f938000160f10e5c00066b0d4058000136b813a00405f6a4d540003fe6121901675069e3c000555f4e944581336fa78000182892c00106bd7580000044aa00000ad19400000391800002fdaa000004fc200062e5700018f230003aa2380001293801994e00003e3d009a97200051400584a50000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              if m < 59 then
                0xa1a33793b720002868cde4edc8001c96a09a1344002cb519c2cf8800423389b28d40022508c6517e00387aaa831ce0008d8989342c0012450c6ff3005359649e3100546a2d0b7140ccdb9b5531808a649fd326063d3e02b5d0124462a0420000036d22a08fb1c299400004e9ad380008075ee8000f92844001fc653a60000651fd0032e105500029e7880ef94f9c0007d1e64005f9da800a5790180c5bd400f1da400dbbb600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                0x530878844d00000530878844d00005bc777ff74e0000655a4d78c6000178798e69bb40014287de2f0700037fec12de6c0006ba7078ad100174974c568500000bdbb197e00f7af2cdf1e0065a4dbbfea8070651af1418004067f923380fc87cc7d4e000001b1f29000424c9dea0000004c1fc00014f90c98001fa74b640016967910000044292800ceaa9ba00678f99c0005964b200015e5ce00035e308002388d80066dd00004125f801af0400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
        else
          if m < 67 then
            if m < 63 then
              0x15f6aed0cfe8000057dabb433fa0000034d348fb8500019f69535e136000672b72a240c0003a8f572307980010d047d7d5dc001681061dbd4800760ca26cf2a00150b9a085e80023f6c0240d000431c441e984018fdac6c0f48017a868ececc078026e3715c000027e5bf380162fa13e7e00009f60cbe00024e4b3e8000341161860001e21e870006959ec34003427dbe4000e85d1800165ca7cc01321628b02013285c03fe3d8b21ff1664d0002fdd34c05d72a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              if m < 65 then
                0x5d98fcf61c9000005d98fcf61c90000048552dfdb9200001cc50d9791b000014c1dfb3a290000558d644275400051f24e482ca800024e950438340002b097e3d47c00053b63deadd00077e0e7b0f620003bb7db99650025631f6140000054c3b8a5e201a9f8ac74b58000002a8fd140081478969c800000571cb580440a80f866000000339b90031e2913df000001053fc10101d076b8000005c5e8cc6c3f76340000597368459a6f4a80000460f831fdb17d300001ca9e500eb050800000000c000c00000000000000000000000000000000000000000101000000000000cc00000004044000000000300000100000000c0c0000004400000300010000cc0040305
              else
                0x60000c6384a538e218000318e1294e388c00032e9eb1bb18400008100dea91ca980008559ed7aa6800002bc59964a7f00006d14e98406e000073aaf5d655460034daf5ecc0000010ce585f31ec000b59f6078d440020d8941dae0800611c1ea73b20032df8e198a200312c92ebef10000096dda9546035c9851913801803479cb7000011b764784000150efacd805066e8ed2e00643e804e40031e8c1eb00009881a05e3402cfc656999044c3e440d993019880395c34d410a17abcf266c934b1931fc12b590000000005000400018001800000000000000000000000000000000000000000000000001054000019800000c0000000405000006000030000050401818000000000050006003000541980c0106300
          else
            if m < 69 then
              0x11effcfb16040000011effcfb16045000001d2733408f980003587375b49ec000079ba5e5403e4000050d1a995147800016957f9adeaa000053a4e769afc0000383bf1152630000120d3fc8f4c0000700626a218000002f578ce9f00012b2ed19335c00156c67af91e8001ad1bdd4ac6000007c5f69cd000301b93aabd0000010f0334a00019710090700181db9977e800814ee577f00000012c392004e44eede460006d1af2da00433d4ce2100015119e82118290eb6218186b694e8101fcfab8c00015e25488a6e1621400000000000000002400000000010000001980018000000080000000000000000000000000000202000000000010100000180008010000000040480000000024000001001981800080000004e00000400011980100080000
            else
              if m < 71 then
                0x19ffff1c3e57491c0867fffc70f95d2470233fffea2491856d1103fffed7a330f81ba1ffff9b7c0be8249000006e76ec459c50c0007360ed4e4f180000285180a718999ffed5baefdf08a00006c9ae192a00000003b391dc73a0001a7c406770a000064b753d17f0000385398bff0dc001147f6fce09c0000067a98e7f99ff27c42d255e000398b8ff30100027e35ac98e0004a4fedde760079c7b4ccc2000d1279ddf9c004219193950002fbf2318680611a4f455e019af81019002f7a56d37d0335d817e5e79814b1e4683ae6eae74cdc629896e0000000000180018001800000003900000002700000400a000000018000080000000800000000000000198000020200002008000403800007800080380080dc0000018181800039000270004a0079800d00040002999e01902f03279838dc0000000
              else
                0x118de2f29f28000000118de2f29f280cffffa12b08f0d32c000000b393b9e48e831ffff9510cbac237000001b5805af34b05000079b2777109b980000bd8fae88fbc00003252c4c7a51c00001f18a9bd412000012988b6fcaf200001c384dbd79600003c2fb3c16430000410277cd2240005dead7b91960000180033e6f00000183108d64d400000046fa33a8000482a159f36000001acc287b00011c0ec6de1000000998f432005378239aa98000161707a5400066b3f0b4c000136b850480405f25e66c0003fe60da00167511d5df000555e797a4581632d94000000000000000008080000000000000000004800000000000000001100000000010000003180018000000080000000000000040400000000000200400000000000468000000000080000000000480000000011000001053180000004000004000001600045800000000000
      else
        if m < 85 then
          if m < 79 then
            if m < 75 then
              0x68f9996c49d9f056b21a3e665b12767c15ac8d1f33253e3fef700a40399993224da56f0190be660183923ccf9866ccce50eeec4887e31cccc80d75a633f3000000a0ab91698b20ef99a69bbf47c050000047b6865fe44000006b51731e18580000abcb3ba66289800000a035db50a000022a71e3136e0000067778a5460000007c008eb01468f963ac966e4880001574a0baed400069816022fe4000c6edfd218580027ad87a5a3e0010eab0611340009665997cb60008d892dc58a00124d60e0588053593899cfc0546ad12de740ccdba02394808a65b969f8063d2d3efe301244c2a790000000040406810681068000800085d00080000ed0000000036004000010400000007e00000000500000403c00006e8780000800000000b8000010f4000059c0000001b0000014000007c68786f80085d0008ed000036005d840010e003a50008c6eeb8053405440cc988a06301200000000000000000
            else
              if m < 77 then
                0x40005a68de096db400040005a68de096db45402aaa52f5b3afd3a981999824f9eaf65104100999b6dd509f96d00000014119031ae7488aaaafd045fc6cd5a006666c91dad1eab70004005cbba7537ca000000c7c73a8f7a2000005653d5af01680000240e763cb42000006e62016ebb2000004283d91730300001761bbbb7594000006b0328fd6b00040b18faf9db00000000567983d20000146924ca8900007fb2108b318000525c4c7b34c0001440cef1b480029ae2bc2fc00006ba114db60001749680323100000bdae8cd800f7afc3a5260065a55cec8c00706422ad770004067eace600fc832c3c7000000000000000000007800000000000000100001540000000186000800093b4000000014004000469600000006c00000203900000000000001000000001e00000014c0000101000000624000006c000079d000000000115580018600093b400014004e560060c001350000000f70065c070400400fc00000000000000000000000
              else
                0x1e9d2d319ddb5cc422807a74b4c6776d73108a03d1a5a4b8ad1ae17bd03369682ba93f3e993e7980b4a35f7717a05083a8f0d4789c3257c68dc56965aed34144470000f0f14d3c304b8100162d21b0285e88d001333354d48a5221902000175031b6b59f03ffff580d64224fa1ffff8641199c044000006134e2f0c9b0c00052f099116738000019c5adf43f481e9d4c443f6de1a000009b57f2dede00000e83ff977f8000038c246abb1000003e09be646c80002e7f5ef955400018a996d1bc400168133c369f800760c577d6c600150abe5c6d70023f4c11051900431fe11ddce018fdc8f0b210017aea4183c807803affe0640000000000001e841e841e80002000091d0002000043d00040003784000000178980080006f7c00800019d00000013f2800001b1b20000020590000022310000003100000084e000006fa00000de2000003ef81e9aedc000297e000041300077fe0001c6000eb8c00b5300019881eeb2012620223d03bc81e718017cc780000000000000000000000000000000
          else
            if m < 81 then
              0x4155551e2415eef3d0004155551e2415eef3d00f8d696254073bae55a0003fffceed351e74690156b4b3a1527f7d5c800055552d5959ae4a1e55916965528732304300000001911f538a510cc6c78bfed0348e80800000070e656c601504599990908c50b3d80000008c17eddd95831ffff75f7aed77aa000001c25ff51dafc5000055c8d5e0618980000161c3ead1a400415e0583966270000001023896300800003add33da97c000000ff729c4960000295fd6010c50000148d4576bfe0000c72edd184b000024e976366ac00027cf9fc870000053b67f3be300073a5f84148c0003bb7ee56b6002552e91458000054c2a2a37401a9ea75f76080000000080800040804080c0000100010020000400400bc0000000000000020033ef70000000413000100010e50000000024c0000000d9c0000010458040000970000002027000000361000004066100043589800002600040c558000104000044944000000f0033c8b00001480000c6000024c0c6e0000053841ea60003b31daa0005441a8000000000000000000000000000000000000000
            else
              if m < 83 then
                0x6173d2b29f216eafd0c2185cf4aca7c85babf4308c2c78fcfcf98589967040ccce7e4693d2f0debe98da03db4d21cc4ae0e806591d12a4e94429e050115a6a13622b83874e00098187132819d29325402a5c97c8ddc8583199048544463b72133c0d9958ec2cb6ffc93c03969691d1b99174590a181c2e39158f60866cccf126c52eac1531ffff31e00f43e89000000cbe73a59e1e0113d334d2e05f6d8000011b60659847400000d8abd7a8200000026ec46bef03000008baab72afae00001a06e80d617000061d17860ebf000073a9011c96660037fde6a25250001157221c673c000b54402de5940020dbcb81199000659fc85c7e00032ba38a4c0d00311cc2d5c99000000000403261727172617200000800445e40000000941c40001000f9c100004011d4a00000007210a0000003a4780000000e64c00106724d98000001719000000a28d000000fc31004019651600001776f00000bf46000009afe611301218000421d000095ec8000f798000fd1c000642070002bc50009f2c6377b801915c40d920003b6588e7ca66fe131cef000000000000000000000000000000000000000000000000
              else
                0x546eeef7fd33dc7000000546eeef7fd33dc7000515fd393a641c7e621fb187db8908449712c1447007870b2ac15bdd7345d4004066664efe757ed9380b2c7275a08e4273e3a0006d4d2e3dc699c79300433cd4cf66809e5ac00015556829c78f25d011828291392091089998186078d6019a0d300101f0f617da1a1928400000179c545e9d0488a6662e057be2a5940000007c78d520e35000546b0aa8b649d00000000d1d68f9d820000010dc745d6ce8000017ebdf902940000010ef3e66530400001353ac11b7f80000330b6df8b80000053c32341c7700003a3de7b3ead0000120d3b1d98800006014a00c6d00001ae823c7e940012a25984362800156c7141b7a0001e504c087460000000002660000542053b805000004000066e0000100144b000000001ee27000008017a62c000100000568000000a2e600000000547d0002004859400000001378001001906a800001fd39c008014b1980000000fc004004fcd6000007dd00005727180000050540000c74a0001e523c001749e4000113580028b500060e11004506d00014740192e200187a4108db40015688e7880000000000000000000000000000000000000000000000000000000000
        else
          if m < 91 then
            if m < 87 then
              0x19f6f5f20ba11583db106867dbd7c82e84560f6c41a33ef69c634f2184a22b1503b8449376fc94004fa621e09e51a897ff7bcccb2801abcf32e29670cabafcc7c2255b99bbf13692b8002fbd4642c9f94e657999efd8af84b8694ef26019af302a97efd09a6c02f7a05b3e6f7bf1a8f0335d238786cc0e9350798132d97a4a3d535403ae664499aae521facdc62e249a6b57eece00000006875fd82a820010f5ffa9bac7fb2c0000005a8c09291820000009153058eb60000001e304d015ab000000052d5c28e57000000c5a3629dd28000023b91e2a10b80000285f77bfdb719ffecbd7827acd800006facc5544b800000139dce274a0001a7ab02713ac00064cb8f29eca0003868a481332800115af0ec826800000000011d499f6f1b6f1f7e800000201bcd7d000002005c66700000400ad44a00001078281980000806d8ea0000080f1bd1c000000036708000186f10aa0002019c237000202ddade0004037a9ee00007e7b84000803cbc640080f2b3d400002138e99ef1ebb020000259270000210e40000259460007d1a300038c038003ac12c00209a419e93d8800abaea00f5a3500cf8860678f883a5e3c1cf364000000000000000000000000000000000000000000000000000000000000000000000
            else
              if m < 89 then
                0x10575053d5901e7b49400010575053d5901e7b4940cf9688f93aa4e825a74140003bad2d61a30585ca6431dbb12f1a5b9e02ce47700054cb4a815e240015d051fa93cc1ff680e1f78d98001606024c0e881dcc400066812b5943043171000013637ff65e43ae2400405fa087e36645fe720003fffcfe1227c0f43016754ae9b5a70ef26f000555535b4ef87bc5045813927f28520946a800018190e2a63c11ec0010575bc2e90fac1c0000000931b28c8ad8000001f44ad271c980000003e0f1de46a6000000ec370c5715800000060e648b6ed80000034dacebc472800000a41ed19bc480000327e04647aec00001f18cbaef0f80001281ad89711a00001c3a7d48c5900003d9e2c43d3e00004100247606c0005c80af8eb5a800000000018d7c0010509050142400000100010cc000000000c7f960000020000924000000030d9df000004001194a0000004073b3800000180f408000080324b100000000043e8000404feb7800000001fb900020176bf5000000137ee00005042760000182892c00106bd7580000044aa00000ad19400000391800002fdaa000004fc200062e5700018f230003aa2380001293801994e00003e3d009a97200051400584a50000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                0x8f383a8307ae606ea3f30023ce0ea0c1eb981ba8fcc011efa596a6fbf293519ee003b52c850e182a8c50f2e08ba455e3babc57e54f7a866ee9c557ddebd41c90ac31f4b6467fa002bb4187a0008d89aed67883401b246eebdce1240a47d7af3a8053591a27330811e6dd40546a4151fd25e1423b80ccdb4d3cb9926d7ada988a6462e4e5c8c1aa6a063d35f0623ef712ca30124438ae07916dfe9800000003d42024daac2000285c9f53c1eb0940000484a7d676664b3c0008483d7c84c46e9c000f0fabb8bb39f67801fffd6cc8deeaf100000013c27a23199b003333e79a102f732000000a933556fb120ef99ae897303b13800004279533576f400006f4ab257fce80000a7e373be5f0980000f08e1803dc000031c30e1083d00000cf71a1b12e0000000003ea0ec08f382f395366f80000000151b34c0000008648ee000000000d939ec8000001c6c00c600000004c46e800000031f0ead0000040a4f1160000086ce1478000085c07ad800000fc26c24000103b666980004126e2540000133c4dd00000a007c00000036d22a08fb1c299400004e9ad380008075ee8000f92844001fc653a60000651fd0032e105500029e7880ef94f9c0007d1e64005f9da800a5790180c5bd400f1da400dbbb600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
          else
            if m < 95 then
              if m < 93 then
                0x453087c2ddba2f5f8324000453087c2ddba2f5f8324040716dc8e5338be1d300b8019fcc3fadc746e102949c101e1e00869d75ce1a96000014287e7e385d4344deb88a9d546f1cc175d25065c0060dc046b27c9e3f13da00134960f6e5c9dab629e00000bcfd203a4229561e00f7afb2c56a3197faea0065a4b2ce986d7d0abd00706574112284503868c00406667a45df38ebe680fc876dd68a22d556000000006799284277d580000257b3966a7464a30000000074ad4edb7e0000141444a5af0f3a88001f9fa840865095c4001696dea158de5298000000216fea56f45000cccd6ea8dbf4ba8006666c887f59313300040043c9b512b82000000c684afe0a9800000580b7c7b011000002272dec4a2480000694318c51b94000043820bbf82d800015a9236ee6a60000000006fc24a0004534450a2fd6000000000063f6e00000010150911000000007e376d800000085b57e80000000004c5950000004a66d73800000061357d10000021cc65b800000001595a6000010ef7acf000001875303400001385c46c00010012ed1800004e041c2000001b1f29000424c9dea0000004c1fc00014f90c98001fa74b640016967910000044292800ceaa9ba00678f99c0005964b200015e5ce00035e308002388d80066dd00004125f801af0400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                0x1638db97d32294ec786b800058e36e5f4c8a53b1e1ae0002e591741e60302215ed6800c8f6001bc09cdc00b4dd4067939fd1242ca0b36c8a503ab580577f2ecad3716b181c4646d4e7ef8984f1e2c400198e0e6e0fdd1a782d001eeb218aa613b5817aea4012638ab67d653d5f4f910223f6e818670900e866a03bce3c19de39c3f112961e7024c43400e3a83dd60017a8688f324cbbf92c8c7802377daceebb676e8000027297eca69ff5cb00000285520dc84ab67a00009e524417dfb08ea00024fb119d9bfcb6d400034746de1ffb28f980001f9fd6a763c5e3e000696907b1b09c6d440034b4d2eab1041c00000f0f11fbe42e4ab80162d2150fdadd38001333347f6fe34c61020001549cac3dfd203ffff34872a286261ffff99acd18dc9980000624453a9f8fcc000502168eeb75c000000003f2ac3f801638d63ffd1c2800000000091c5ff000000000ddaf510000000417c0d82000000166174ac80000000676e484000000ae4ad67c00000135def210000004f50f06c000003245510400000001367fd000003a504fb200001649d5a2000006ccf4c7800001c1cd6b8000027e5bf380162fa13e7e00009f60cbe00024e4b3e8000341161860001e21e870006959ec34003427dbe4000e85d1800165ca7cc01321628b02013285c03fe3d8b21ff1664d0002fdd34c05d72a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              if m < 97 then
                0x4108cde4f2048900158410004108cde4f20489001584100072dec3e2a7a790ce70dce0003e33ac52a1f3e4ebdc6100a95f8a8ba210ac9d70479000500d85390a287ec6d5300594764d08e5cb41f59961800024e95e94b82dba50bd80c6ec8e74fe29ebe684c1800053b649ccf1239cafb2845ee797e7105fc6dd49120003bb7e85fe8975166f831da9cdf9b2e7ab12adeb00054c39753ab55de1e7251a9f9078fbbd028272200000028296db71f4b250c0c012ee184d1b91eefc00000505197b4e9d7df00440aecc4d0f964e3ac00000000267946b92930031e1e36d4dd95015000000001f61dcf7b1e410100015d261b5fd2b80000001917f312c180cc6c78bd17e31e629c00000070d8019d38d84599995a011edb09c0000008d9faf51c4531ffff7b0bab920dd000001d5676d7b55c50000490c62f4f62180000000024d43f80041088181623c8800000001043acb28000000049842d5800000000024181500000000267f912000000040556a6600001000d7a043800000002675e980000ccee13f420000001042d12800004451fb0cfc000002035cfe7000031f646f3400000411a06da000012d9d26c0000002a8fd1400814789a90800000571cb580440a80f822000000339b90031e2913dc000001053fc10001d177b8000005c5e8cc6c3f76f80000597368419a6f4ec0000460f831fdb17d000001ca9e400eb050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                0x15d8b73354b7c037d6dc880005762dccd52df00df5b7220000bb1ea0bce25d58c75f61000aa0081c3a5326027eae3800038a17c86fb571df42250e0095fa1474cf52f0c81cb5900d9077ea3508d1a3edd2a00009f22b29c342f7041c1480367ee0d4b5141078cd1eb819144ad995e66df6306bf00d9200a7744439a57335ec03b64e04cef81d076563b88a7904140a8de1ed3118e66fe1348e5e76ab300b2f31ced3447d51a4550d07b00000964ec69475be84f430401d7ae4cd1921a4a01818034fdfaee33cd84a400011b0e46642f80d7fc0001505de902989350600506686d7e41c0e171400643a3ca13152167520031eedec68d4c0a78d00098187020ad4649325402c3aef6738802221990485568de5c6d93c0d9958e59ca9be5104039696980cd345ffd90a199d5aa3fdc69f866cccf6fb377b4c2e31ffff65aff17e9370000000009971be426015b8b5aed0a0b40000000047ff7fd3400000008db6a880c0000000ee9e26d30000001fe2f8920400000000786ceee000000328b75f1f00000007f4cd51a0000327157df230000199fa5bb30400000db6276b600000035f9ee710000483d671d1e000065b6d9f70000030500fe840000096dda9546035d98549538018034784af000011b764784000150efacd805066e8ed7e00643e804e20031e8c1eb30009881a05e3412cfd602999044c3fdc0d993019840395c34d410e17abca266c934b1f31fc12b5a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  else
    if m < 147 then
      if m < 123 then
        if m < 111 then
          if m < 105 then
            if m < 101 then
              0x147f010539bdb9a4a4d654000147f010539bdb9a4a4d654000d29244c797a80ddc8d1ad8003c5ae9e5409ebfbbc9d52c007114f77971b0bd2431c4b0004036b78cab6e804a3694d80187b18eb1d93487d3ac9140060e11635baae22ac7975e004704ef0f22e94e54f87da000147581f4311afaf63cba0182f2850d87f0ca53c56e001862952c90b534a343e70100dbde477abb1e63b741400156c61031ac926c858408a7cb7cbe99ce8b86b960000007c77022eda6365e90002475230e537cd0f14500000108586f7ba19f01c1001970738139b91bb4398181da4527158f99eef000814f98ae602526559800000001afede49fab2804e44a820cf56dc07c40006d4b4b432765906c00433cd4c7034a83fa600015556e776c9b52a61182829196c1f2dc9398186078c80a76e27c4101f0f68fee2423f000000016132c96849e08a6662b81054d64500000000007ebab651000147f3335d5a3cf000000000173926f000000000c3865a9700000001fae4561b8000000166b5d5e94000000010e70a758000000cacf4d9d400000065c44fa8b0000020616ac81d0000000004d118c0000101286bc3c0000181d5b0a050000010348d652400000016ee2380000481f156492000007c5f69cd000301b93aabd0000010f0334a00018710190700181db98f6680081cee577700000012c392004e44eede080006d1af2da00413d4ee2500015119e82119290fb7398186b69568109fcf2b9c00015e25488e6e1625c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              if m < 103 then
                0x13e3cf89dd6cbe0a646f1680004f8f3e2775b2f82991bc5a0002fec1e61e2924d7249bce50001e3e169a548db72c925806000948198ee53cc019802d00800179d7a7b80b23e37abe4400067339f5a5dc99db6fbdcc800209a1c4c12fcfe50470670016dbfcf7ec5d35ca0a65f000a9aca527f2ed24e97cf6300f7a3ec0485422770d658200cb8a1631626bf5247e3a406788646dec4948475b80903ade35f528206fa4669fbc1c73a51a11e7b8489ee5cc000006789f0e79fcb1fe381e7e6e485cf567e6b1186000398bb819363e86acf300027e3d9f8a26e4979930004a4f3af80522739edc0079c7f1bc50bb34bfb2800d12503e12bb8cdd8f400421ae188a7eb1a1c80002fbd494c533971819199ee5ed78d354f5ec0a019af230777396c0a5902f7a25973ff5553fff0335d1c44adde1c7d4879814d5e21476923cd83ae664402989b685d8dc62228bfbb25d6df800000000211df366899fed83ce85897654a0000000227fa4144d000000022282890aa000000002090524c40000007fd18030c3000000068678b6764000000f842ff28900000000ef73b12c800001e68f35a87c0000033625f37510000028a4db5a600000006f0442744000007cdc83574000003bbc05826400001d060c54180000067a98e7f99ff27c4353d5e000398b8ff30100027e35ac98e0004a0fedde360079c7b4ccba000d1a79ddf4c004299193910002fbf2318400611a4f5cc00198f81218902f5a56f3520331d813e6c79814b1e3f03a66ea6774dce298163c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                0x1031ddb313d9c4a5fc23b100001031ddb313d9c4a5fc23b10000b2b821043db75a1e867eae0000459ebe40f423ab98b379b0002615bd0c8d1b8493ae5da50000185460ccc173e2d43703200089e0d1c9bfefc20d5780980019722085df925b96cfe0c0003a223a7228ea5c925d2d080001292e8411e7d8460373a8019d4a157518f8dc0a343dc0003e3c7854d356c0b273fe0098977b198f124e0c3ff48000514574697260f2641aac0584e794915acb3aeaab9100000018351f2e54aa12adc0000811672d36ba1e9ac70000000468fcec32bd974f8000482a508f707267ec4c000001afaff20919884be00011c0576afbb3c813050000009c9966673d955d41053784b0f4a59b6e2341800161f9a56dd065cd140006683f9960c1d1c1a800013637ed10cff71ca80405ff95824f9d18cd20003fffcca61a473ee801675550e4e4bb2c6da00055553351a973f61245816970ef466612c0800000000039c8e4dd00001031d2809fe941800000000045540bc0800000004a4c3ef30000000000030830e33000000022c42bba7b00000000016979914000000460f03f7b38000001981669b1d00000002c40ba699c000000016213a5a8000001966b0f40a0000000230f720e000001b19c0c4fd0000000253ab488000016a795ab640000180033e6f00000183908de4d400000046fa33a8000482a159f36000001acc287b00011c0ec6de1000000998f432005368238af9800016171fa540006eb3f0b48000136b850480401f25a62c0003fe60da00165511f5c9000555e797a4581632dd1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
          else
            if m < 107 then
              0xa45f178af4ed86cb2a898000002917c5e2bd3b61b2caa26000009c6cfec41b266108cd0d100003c850dc45ed5badb8d3a8a0000da88a47013591f6513171a00059d608b076f7388570966400023f7e2b854d17d6d82425c00029a7815cd7d0debac810d00000b881a5e864d12b4302730007d9e5c2752b64c10da60ec005f961f751a99b4c4b5726000a47670448d794a38561c3800c02166319f8c26837d56200f1db92b9121d857f0917900dbba07faa399899f64399000007c01bdcf4a3038b4ba0081f6e37cddd7ae4089db00085d3cbd616f1ed3c1044008ed05e7c47d8319150ac000361d3d7266882bec66805d852612a341c55e2e460010eaac3720cf57f74ac003a5564a7ce1eabbe72d0008d890a7050e715927a6eebd481c173355b4b5b80535946b366ed7e256600546ab8ba88cd1d1334c0ccdb7b6abdd83cb6d1188a6542727085d9d990063d272e417c6bbebae0124484cd8a2d386cd30000000004b8217405268f9fb25975af8744380000000068c43fd0d800000000c028f65168000000019e9f9f17000000002a44a9715da000000036f0d0a9d200000002eb79014fc0000000998cf37ede00000081223af00c0000005cfd0d66e7c0000041bcf45f30000000c294a52e22000000fad41e69680000136617206e400000a80620ea16000007c408ef01468f963acfe064880001574a0baed40006989602afe4000c6edfd218580027a987a06be0010eab0610440009665997f160008dc92dc53a00124d608eb480535138999c80546ad12db300cccba03358008a25b93172063d2d3ef8001244c2a782000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              if m < 109 then
                0x4b2614f4a1b4a3b055a404000004b2614f4a1b4a3b055a404000016edc9535ca8587c4a4acf80000885e9a5e31928ae841076c0000c0583a08439db37970e35800011a0c54459ec84b2bd2dbf0000a12763d6e6cee240f5c8fe0001e9f84a05a9396f58b185e0001944938b9f0b8c9fdf1f5000015e5d5da3e15d23e7f7c5000034e333d8fd483232f324c0002396dae911cdda5d939c380066c9d3a373e0cbebc5e41c004024e5e84d1714b7da2b2801af66a07daa20b56cf35d8000006d6387fc53b10fe9e5000479dd5e4d74db8b1d1bc00000005772c523e5375928001155286fd3b2f071eafb8001864bf50a1f1977b67140093b354c07ba04c5c5f3c0001440859be99190722e004e562f6a17ad203ae2e20060dc653ee72670a3cd10013497c135768e36293e00000bce861eab9a70f6400f7af578e17c7671dbc8065a5352f2bb1e9d73cc070644a4f96e3ec48e5800406667eb4d285680780fc8383b8f42dc9046e00000000077d7db0cc8000404b66c905ccc27800000000005a9e8302e000000000fd6d08465800000000272814737400000000963e20d5cc0000000144202487f000000002b6b5536fe000000019a58cd8080000001f720ed2f1a0000000147956c1c2000000e59a60143380000067c30b2b5b8000007210a01251800000101d2e3330800002c89e0214da000006b0328fd6b00040b18faf9db00000000567983d20000147924da8900007fb2108b318000525c4c7b34c0001440cef1b480029ae2bc67000006ba114dd0000174b680333d00000bdae8cd800f7bfc3a5d10065a55cece9c0706422ad074004167ebce200fc832c3c8c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                0x41fd83335dd26888ede5c000000107f60ccd7749a223b7970000002ab96f476734919d8adb7800000f90119c3e888ae50fc0d0c00001da3fc838ec2ce1a7d3c5000000bceb45f63ac9eb18059b64000029422ae5444881ebc1271400018be0b1f562f9bb689007a8000703b2213258c6670e9f8320001271ea251e218cbaa64dc7000130a7dc514257aa62d873d0001c244b71e36375a9ebbf6c000e91f2d2019904dacbd9f00002fb2e849e2f39049e967cc005dac98fdf4db66dbf3e76c00003eed9988705d240473800007c08015a430f1986d866000297e7e6177ee7aab9ac10000413396942ec22d68dc200077f852eae6cef5b20c380001c7f0158189117d0be1800eb8e995bb0420d5efadc00b53e24a765ad565be81800198e3b79e7e2a416aef81eeb217fec9423b27123e0126398fc2f23c2b9612f0223f4e89228c8f2ac5be03bce0605cf7ef06766a61e7022952d1a122a40878017aea5825a6bc44c888c7803f42a98b3d6e85e00000000018241faf50881e9d37afbb1a4bd393000000000062a916964100000000011bee846fc000000002e77e5d9a2a000000001453745a088000000002cd05af23400000003ce4e46a7580000000528229411e80000000e09c8e91240000001320644d518000000219db4348a10000006c8a149d882000001fed51bc1ab800000370df43d944000002d12841b7e8000019c5adf43f481e9d4c4421f361a000009b77f2fede00000e83ff977f8000038c646abb5000003e19be722480002e775ef91a400018a196db72400168033c34f580076085763f46001508be5d4ec0023f6c11272d00431fe11a636018fcc8f15568017aea4182b407803affa7e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
        else
          if m < 117 then
            if m < 113 then
              0x176002e45132d7be3cc4cc000000176002e45132d7be3cc4cc0000001bf43fdf2d362dc8511ca4000001acbd7da61cec8e042b84200000709392a67e596b8f379e85000001b3ef54411fa8690b57e840000174362ad918a7d29eb77a40000005c7b0a09e34efdd474d1c00004703dbc087bacb21087154000058771e2d84630460be15180003f642f69e39284893faac20000440d6990a9dea5aae621c00024eb6bd4cd8cd1a0281ef4000018ae67f2fe69aa4fa080c000ef3041335f4d28e56025d000000263402cc19ae74cc87c0001900590e7096958338f20000104073923dae6b5d252d8004494159e9f0bfdc776474000000ff716c215688711c00033c8be29fff722b3c77c90000148d441cb7f0bb956800000c72eb22ceb03e94129800024e97a2e4ceb39b5ab40c6e0489e52b75eb3c059800053b60fee992898c4b6041ea3c6208be947ab47de0003bb7d79dc1eb982eeb31daad296c0564c3c8a8000054c283115d19f49f9a41a9ebc2000abd5cbc1b800000001804a6609e084004154620a2d772949d000000000015182cd73b80000000038e0864d86e0000000002c9260cbc2000000002b59563dde5000000001680dfed180000000007ce1f78dcf0000000000606a29e5c00000002fa22277fd0000000003f574d72080000005709c980f78000000018a41edb650000000efe2b90e08000000173c8e241b6000001cc09943ed5000000160c3ea51a400415e0583d6a270000001023896300800003add33da97c000000ff729c4960000295fd601185000014894572b9e0000c72edd187b000024e976366ac00027c79f0205c00053a67f3bf500073a1f80439e0003b97ee5682002552e927b340005482a2a33801a9fa75b6d98000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              if m < 115 then
                0x1dfb66991e6af5b7fc188f200000077ed9a6479abd6dff0623c80000035db6a8a5226dc01d8fb60400000d04ec9a7ab5c8cff8f63a08000009bd316c4588aa35f76c45e00000ed1ba1cb5da69bd5e1857a0000027770d4740db8308af28f800000995ed8304018d02196f33800000d3737ca75aa6b78d903b300000c9cb5a4495200383f9f26c000063687368e1c6078ac68cb000035a1b1ae109b27c7f7ef990000e258d3443adb97aa0854280005ef0f6d353ec00e29ef1af0003e6bdaefbefd44db9b7bf5000009af028249ea0938553960000d39227726dcd136ce3d70000421ce381e5139270ba26000095ecc656164e04dc48ddc000f79bc2bf2fb2bf3c0f13000fd1c3c712a28b921e1e880064203cb7d73e4e7ff8c450002bc3fbfc3613cdd024150009f228d4e0975757679c00377ba1a4eafd58563d92381915d3a24498e31f33335c0d920d109493903fc2424803b64d5b273e1f7d2f11f08e7c06479ba96f0baa93e66fe76fda198ba7c356fd31cee3135fbca1a83a33f0000000000f3c83dd93d20173d21eb7825fd75a400000000049332bf55f010000000084e900754c9a40000000f26be608cbbe0000001ff002523f790a0000000056c46c48e310000003323a558f4310000000001122e17944000006667ea9cf2cbbe000000012cb4dfd8cd000000009baac39d56000000009d24761558000018170886ae4dee0000007dc812bbcf800000054443f4d4b5000000cbe33a5de6c0113d334b3f32d6d8000011b60659847400000d8abd7a0200000026ec46bff13000008baab6ce40e00001a04e81911b000061d1785a107000073ad011b04e60037fde0913230001157a20482e8000b544020e6240020dbcb83491800659bc8d2eac0032ba38c07d200311cc2e407500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                0x112f50539f8805533c64c80000000112f50539f8805533c64c8000000134dc1faea0d6d1ead217f8000000741d4d5489d23624eeddf28000007f32d71761f651855e181b0000000a19403383aa613ed0f35b800000efebf94db8167b8983b7ba0000057ebe429b32ce5743a5ff1000001d26c5777b9e2f83e2aa520000044d8aa779ba0642fb45cb8000013e98d00dccd42d224476080000af41a21df778e148586dec0000d4958c788a39a2071d1fcc00015e2bf170e69e4ec81ee81800083f8704da4c104882fab30000007dd0d5fdada8456a28d60000349f3ddd42cf6ecfbf28e0000050540694db740cffa85e0000c74ba91fd6791b3bba178001e523189eb507208af8238001749e0ba9a3f0b9226d63400011353bdfe03daa68879e00028b541868f5237bbaf1100060e117f7d4410288d4f57004506e91a7d2d95fa5f19200014758195cb6217b345320192e29799a5136c73e8f100187a887211306c7b01140108dad51e79d3ffba8928000156c7627fb0ec68d18408e78363e9bf96f1eb04a600000000004d8df2257f7000546faf503fe2a8244e0000000000199fad0336200000001417c79ec4f5500000001f9775a1a7ca200000001691e18cb3a8a0000000000a0ced5932c0000000cc0a3be83487400000066578a7c22f1000000000086ca5330430000000065eec5db02400000000aff0dbdfc5000000001fedd12a37c000000099797553fc000000018f68c8708480000005c082c36b9e0000007c7ad520855000546b0a88e23d850000000d1968f9dc60000010dc745c6e08000017eb5f9029cc000010efbe66c34800001352ac11b0180000330f6d76630000053c1232607700003a3de7b9a7e0000120d3b19ec000006014a01e2400001ae823c49a00012a2d994567800156c7141b268001e544c86e540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
          else
            if m < 119 then
              0x205ba655e6ff1cc6808e0080000000816e99579bfc731a0238020000000fc0bc22eb3053cbd0ed16900000073f9d094fd9236577d8043a000001a6ea8ec0c4ac748fd6f4538000002811f41b07d8e354dada9a80000064d80cfea689475c0abc10000000262c2c609192e0c1024ed400000055c619b6422c345062ad5400000a82cc3dc22229cbf0a21d6000007ed3a36c79f1537cdc480b00000944af52544aa66834c4a08000007a8ed18868f423bca651980000b0bd399f20493cc3e3cbbc0000884751e69c3b429ebaddb000002138cd6604c6f587b21d0000014b6fbd1efda3e584b8e8600002592b86d6864e0e177b480000210e9cdb3e1671df997d10000259437ec0b2263f7380540007d1a55b827964c0ab649a80038c033e48489ec8a92f2a0003ac1231e5529619b06453c00209a1dbd155675ad0605b0016c27da113e57a8029443c00abaea10d68a809d8991ad00f5a3644c2162280074a3000cf898524182502602f89e0678fe0b7a224ac2c8729f03a5e0ec877fbaf818856d01cf378de30598e0a028f8c000000002778391019d3800090a06e4f7d61a0a647000000001bfdfcb6a54afa000000005f570ec2d4bfe0000000086364285e85260000007e0613f82eb96280000006925613de9993c000000f87a20754204040000000f0eb8c2c97e38000186799617c0b9f3a00000132df3d5eb0726000002024d318f6ff50000003fc32932e2bc9600007f875b082bbb670000000098e8d44dcc80000c0c26ffd7d29240000006874fd82b540010f5ffb015d952720000005a8e092b0fb0000009153058ea97000001e304d01593c00000052c5bcb362000000c5a367debc0000023b91ee1b7580000285f779c0a519ffecbd21c858f600006facc461d5100000139dc69d5a0001a7ab02357e400064cb8f52284000386824ba72b800115af0f0b4840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              if m < 121 then
                0x196337a0408d680b16b35000000000196337a0408d680b16b35000000013e5c4b005198210ac49d3600000000f5ace70bfe22be30008690000003403ddbb2fff793b95bb0e0000000070046f1448879e5954c65c000001da7ded00ecbf69a05172aa0000000916e3e0164e3dd4b49c7c80000031dae01c9049215aa35e7ac0000008e24c7b50cc9855a9f836800000ca1240eaccd6c238d4a6980000019edd1eba90c69d426f328000004c2b53ca16398cc4b24c3a000000a1bd18f963401d256a6ee00000a56de751ce8eadc6d7bcf000000308b03bfa86566dd5fbac00003c870bccf00ab2c7ccbf600000044abbf8de3071cdd63e180000ad1961fe7bde2c85814d600000391a09cf1a20f9551be300002fda780d30c4358b94e5e000004fc7ac0a6e60f6f6f65a00062e53d2eb196f6e0e26c700018f2219279ebdcf32be08c003aa23bb3b8cd6df9f780700001292ee79104babe8a02e801994e1b1f40b57a158fcda0003e3c5b688b9e3ffd040f009a973484b7aa70502c3a50005145512042a8020964c60584a163741ac8682aa04e8000000000293117725e5f400105740344cab327dd3a000000000051f69a18c74f8000000002adfbe2acd588000000000037b0aadfb5500000003310c55f741461000000000064098928af800000045412f01b195d38000001998034a5a624e00000002d2cfc73ee018c00000000127555248bb00000059df916fa364f20000000034731468711000001fe7c1ca47c17e000000006e42758dc88000050570e82723fc2000018190e2263d9c140010575bc2794ff87c0000000931b28df128000001f44ed2715ea0000003e0f1de44e9000000ec370c502e200000060e648b36f60000034dbcbedff7800000a416c813e6c0000327e047dcc8000001f19cbaee4880001281eddf3ef800001c3a7d4a59800003d9e2fcd2be0000410024666ac0005c80aee3af2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                0x2d10a2a70d285e1a70e884000000000b4428a9c34a17869c3a2100000000050cb7a809cfa9df4168a8c00000000547d787183b5ad45c7963900000000c510ec80ab5f549bc9333400000015cf97df664cc25ed6f7d66000000203ab259c9114388a636316000000026fce3ee7ae6148f3eba04000000748eaf308509a97ad976420000007eb7682e06bfe341a409d90000006c796174f72ee2dab06fb3000000d67eaa00f49ff96a821d94000000fdd72d37ee7b1ec6fc6e3200000bfb8394e0bb7129fa3a121000005a54689c1df0b36b3cc1ea0000036d235c4ac0936236ef7e00000007e555204bbabd97ad131800006d29bda7c1043c25160e7400004f16decbd5a489f65f6dbc00009d8b91ee93a787325ad7b800039ac7b2bcbac610e3aeb5a0000651e98e767eb24d89e0090001d237b14d86ed80cb370ed00029e7bc51e2ddf51cd4e9960000d60669f02e999b04503b8007d1e5af4f4bd2aa5f02cc0005f9d9a3de729f22041407800a5793d028cc01e934d275800c5bd454de8f1cffc097a800f1da28bb3ac87c21e299600dbbb409770da449556f4c0000000000a45fe953825a2000a1a397fc5acfbc55f6e8000000013a4bd4978a85a8000000065635c6c7a18f1c0000000df2bb014b12a210000001c59e34cac0d8bde0000000499f06b7917a2c00000031bc707a2f69b630000000a4a6a541952b9a000008608be50d3363be8000005c940e1ab5fc75400000f9eb34917e88d8c000003656d19140a173000001208e3c01475bae000012de3134ceefb0b00000bc6334aab4711f00000003d424273485a000285c9fdd770ff650000484a7d676673dbc0008483d7c04c452fc000f0fabb8bb39237001fffd6cccf5d6e760000013c27a113507003333e798136cd36000000a9375e5e6500ef99ae899ce8c0e800004279d6898a3c00006f4abc5beb580000a7e271f480a980000f0d743dc62000031c1091158a00000cf71aabe7600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
      else
        if m < 135 then
          if m < 129 then
            if m < 125 then
              0x4f82d7936d314f30af72140000000004f82d7936d314f30af7214000000015b7905a8f0cf0f5b4296b1800000002e82beed6af29baba55b42c00000001f61065606fc52b8cc90810000000039c88474625b0134e75c0e800000004bd34390770a25a49884e8000000127cd7c2271bf7bbc285e810000001437e419ff0116fd3a717e7000000147e58a0b8bf675fbf275f20000009e384d5de8ab54e4560571800000696b36b9d9929eb26c6cffc000006ee34d29e69d45807e9cd140000019f4438b4b9fd584893d46000000a1ba00ed9dc739f5d5e0d4000001d7f25649891c9fd0b4b86000001b3d0914d5fe9c77d2ee8b0000004c1fc4976e399f935569800000ed186e70de08908f2fdef8000038d4ca82e3a961a7045824000000ef92354338b952a2cd8c0000442932828c4e0b99fdb3c0000266551e7346524072b017a0001e9fe84216b4cc16755a240001964aaee3bbc40c0f17fb100015e5d4a293aeb8b95be95c00035e33f72ab590c0f954438002388d85bca7895506547800066dd173ba1be8598b187b0004125e43e2120e9a7915f4001af04cd934245550972b1e000000000766685415ba89c0000530829e3cc6b4bb284700000000004934b95811cbc000000001b1aac4bbb2909800000007c3f520e809c5b400000005a561b99fbda29c00000000006e166b4233d0000000a7e8c9a67321b900000006155a0310e282b00000001ce5a781a47de1a00000001541d0a6209974000000e54b801a6b83b400000187e1d7042ebff74000013e5ecf2caa17840000000004f429f3968c000004ee6ce6a6b8d576000000679928448bbff0000257b3960f3ce4770000000074ad4edec00000141444a4ae0d1680001f9fa8400651fb70001696dea1d84b1084000000216eea51a95800cccd6ea8db27dec006666c887f5d32d300040043cba9818e9000000c680afe366000000580b73ae425000002272468e0198000069430b6f9e38000043820bf4033800015a925b9614e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              if m < 127 then
                0x1438f3eaf8ad99c86bd02e680000000050e3cfabe2b66721af40b9a000000002f31a5197f3f4658b9f63bd0000000020bb55605a114913ed2c1820000000172c8e4019abb55ed33645d00000000f5ede7f04ca3d2372f126d800000005a990627a5c90818ddfba9c0000000775bf9ec69e4bf6a2c45da800000005f1bf830d2c77056322a5a0000000253c9b853f9cfa47cad6ce000000283ccb2029906f06ca3b8a30000007a7ad59e36bfb1e5f17ef64000001fd4e1580f1522926eab5c98000000074ac470c86c854fec8ed40000059694c629961751e7271f28000000cd9983a99e653220db51b8000000925a263bd8bea9256284a00000132553648127675c5817dc000001fb71565eb83c3d7731f48000006515ac577d07765a3eb60400001be765f9d4879af5c23c1100000308557e9864fd561aaf09c0000936fa56bdb0c345c61650400018adf8e07e9927df26ba1c8000718a9668b699981d3f43220001251b25152242569d18b8700013284cbcaaf494b239f65c0001c275fa88ecee3ba657af2000e99bd15273170d22e1e490002fdd481467c9d116380650005d72bc5e3c1094ee055e40000000003f2bafaf712a19f800015f6bc1bb5468ae5df1c000000000806405d76d776b000000000d3ae6ee46c47c500000000119a7acb030efea000000067bd2e7dc5647ee00000000654d2ec34ede7a80000002e5f3ca5718804dc0000003517f0485205cbf8000000f554639de62e19c00000124a4039f092f5e300000200886e0ab34b023000003a1c2a99446b9c6800000651074391dbf12e800006cd0d5ad45d7553800001c35b1395488025c000027297ecb56d525e00000285521be1995a1c00009e524417da727fe00024fb119dbbd7480d00034746de1bf87e4180001f9fd6a6674c150800696907b1b0683d200034b4d2ea32517af4000f0f11fae19096d00162d2150f4d01ec601333347f6ee1f758020001549caf5fd3703ffff348370bfc481ffff99ad48201e98000062443db310f4c00050213150d0d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                0x4d12afde7cd9870be6c2fa80000000004d12afde7cd9870be6c2fa800000000059e0e614d5fb4ce4b5479ac000000003752a3740917ceadc868a4a000000001fc75b7070813623e7efe8c0000000062bb167a935010d6657633c0000000084dfdec732a68e413b0dfc000000000ee2f4fce548d027e383db000000008d10e69a19eb4882bfe72f40000000745ce81667c3436b7f627280000000058019529e6b83d12f3a1a0000000338ea0ec8b535db6a789a90000003f069e8d5b25f1412b5eca300000002e6703fd64924332b376d4000001abe46c4ea5d0acb0dc661c80000002a7fbcf29e43478b5aeb0000000032d6a5541388b3765b111800000074ce2932162c7aa17cceb8000006c72a8157c6a49e45517b6000000339bd3082ef21f89e7eec00000370dd8602439faee9d9f8a000001053f847557c90178a612a00001d076b82bed5825ac6b71c0000005c5fd26f4da0a8b8920b40000470e87b611f90a12b12de800005973427fbfe95f02ba5b380003f6d1c24b33659e0f830ec0000460f1dd7244305bba3c2600024e8084abb6b81cd241f3200001ca81b72157c40469bb7c000eb05d93ddbe94404896b600000000002488316d6fdd04400009d98a8773d22e44a67d4000000000472b2f9c346e0b00000000098ad1e59f2309a80000000002cd43fdb8ed8230000000025e1249ae6641db0000000005994e14ee7be0a00101000d86576735179b38000000024badac8ec129bc0000cc6ea6aeb7a99d1470000000046222f7c91014b80404451c3c1bc4b29f01800000003fc21019d6c0d3000031f6c6d71d5fa133500000011442d294bddd7a100012c5de7e4f28da6600000028296dbf3b94988c0c012ee180c9bfad2a800000505197b4a81ec080440aecc4d0f0d3839000000000267b44422600031e1e36d4ffef62b100000001f619c8eadb810100015d2718443c000000001917f39a3900cc6c78bd17a16f5e8800000070d8018b77004599995e050c8b5140000008d9fac3023231ffff7b0b8547abc000001d5677b39b525000049094ca38dc80000000000000000c0000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040004000000000000000000000000000000000000000000000010001000000000000000000000000c0c00000000000000000000004400000000000000000000030000000000000100010100000000000000000000cc000000000004000004400000000000000000300000000010000000000000000c000c00000000000000000000000000000000000000000101000000000000cc00000004044000000000300000100000000c0c0000004400000300010000cc0040305
          else
            if m < 131 then
              0x6000000003301088ce4ddac3a18c6ca01800000000cc0422339376b0e8631b280c000000023dca48fbbe0ecef9b0dbbc0000000009c0c5096897689c1faea929180000000cf6525cf77bacc2f422bcca000000003c891528342f147f8575b01000000002014e4bfd1781b43ef66ed2000000005d44e85ae0ac9306479385860000001d6758a30194ec4646f3501000000005456f9be07e3a852f6268fc00000008233eeb0bf2d894ac79a68000000006543d053c5f7214bf5145a00000001296bd42a70355d1af0ad0c0000000a2a071d4ea8feb2f4ac2b4000000296f75b8991336adf330e98000000093ff70a0b4d81314c773ec6000002b44083df8d565371c08138000000857e665bc8873ea267fb1400000078dc78c65d5bfa2067a9e8000000b0ff4af0b8020f48589580000006e73ae19296f16bd244cdc000004ba7683603eebaad523ab20000061c06f1bfece97a88d78870000099b89803105f4b6c61f6a600000c65bce29d64cbe97a739a80000c8bb59725c2c65e4c4de9400006940a5027080ac3d953d94000355d823e297b56ce9e39df0000e3258ae6a7358f978a5f620005f87983de77992f4e1878a0003ed49fe4ebe2920d56c703000000000994543b87989bbda60002c638ec95e64cb599a280000180007e1aed1ac4164494000000001a929bee037ca41c00000000e82db0f70a49285000000005af550c38e3c3754000000007ec61f5871e4687000000018a9638d748fa04900000003fd2a16e58678de40010541706fd9d7d51039180001997bc8733f3824a16000000db7e7401d608347440000035fe57e5e0f9bcb600405025305eebea9f1752000065b536f9b26d66e09000030571975d0c173a8000000964ec694acc0cd8230401d7a84b8826bf52c9818034fdfaefcab2522c00011b0e46643e36c1a00001505de9027fbdfd280506686d7fa16b534da00643a3ca125161c66d0031eedec6b45d0794d00098187020af8a5b3e5402c3ae96012e0f909990485568df68e6fe40d9958e5969ac68de00396969802fef0c7090a199d5eb17f6b56066cccf6fa640514d331ffff65a4300ea3f00000000000000000500000004000000018000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040004000000000000000000000000000000000000000000000010005040000000001818000000000000000000000000000000000050000000000060000000000300000000000001000105400000000198000000000c00000000000400000500000000060000000030000000005000400018001800000000000000000000000000000000000000000000000001054000019800000c0000000405000006000030000050401818000000000050006003000541980c0106300
            else
              if m < 133 then
                0x173e3dd39e91c9b9e0661750000000000173e3dd39e91c9b9e066175050000000027d9dcbb511fca7caf8564d1800000003d5852e85f8cef98bc5d52f0000000006a04891829c4b171ad8cfe10000000004319eb1cbf2d4d4ad40bbd7800000001911dc922b39928c277fb98200000000602b16e193957f3e1ecd752000000002a90047eef90755dbcf9f1f0000000075b1c3ea0e00cfe261374b800000001a97cec4f7f668d4f55ee318000000034f3d1273feb4110c481ee0000000066eef37125193ed4122bc7400000006a8f77abd52359ad6696108000000106d0c8856b603f5040716000000002835c94dbe968a570d985a00000005e15ffd01dea5921372a4f000000075e383c92a957f355f266e000000172605d82434136fc9d5768000001dcac158ef2040f0862b5e80000017c78b3754270ce52186b500000012c387f1e35a174898c21800000046badc55cdcdd8d7f176400000051df9c739e4288c2bace490000019835623bbe86509f70fc50000044cbd55c667e45b9a30ab200001269f75de56885df564d3a00000b093b56d241e6976e329840000c0a40be9dc2c0cb6edfe8000015e2422e35e92eb9cb38f680008704ef8e1d716f90e0d5e60000000007eda3b5fcaa30ebd0000011cb87c2f6fb5b396beb000000000177688bde67c51fe00000001938f231e916e9c238000180002f10b75a3435d8d800008000eb8f3c0eb69305e0000000000f662781710a837800000002c892179f11c45e200000001c2683fbdd6049dd000202061512f927433c39200000000061ef60d1debdfc0010101295a0428a84fe180000181d5f7811912972120008010b5943ffeff0351ec0000001724f3137da05650040481f5bc0a6ebca134a000007c77022ea29175020002475230e63dd65a28500000108586f7ad0fd86210019707381218e0d01198181da452714be2acc9400814f98ae604d39cecc00000001afecf49ba8d004e44a820c7980ea7720006d4b4b45415b9cfe00433cd4c70825e013f00015556e776bd2c68c1182829196d04b47cb98186078c9ec4b3c0e0101f0f68eab6f4403c0000016133c96fc8a08a6662bc5f921809600000000000000000000000000000000240000000000000000010000000000000019800000018000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000400000000000000000000000000000000000000000000001000100000000000181800000800000800000000000000000000004e0000000000000020002004000000000000010001011800000001800080008010000000000004000004800000000000000002400000000010000001980018000000080000000000000000000000000000202000000000010100000180008010000000040480000000024000001001981800080000004e00000400011980100080000
              else
                0x19ffffffffeb6624d39ca7eaa5c19ee7c867ffffffffad98934e729faa97067b9f233ffffffff672da8cae2124f36d38230903ffffffffa33bfdee6daf4f3bb0489321ffffffffffaa75a547895846e4d3d6f80000000064e3ca7fe3bdbd67a70f6738c000000077946a4bf7366a64cc5d61dc000000007e9c10ba0177926a6c87d8d99ffffffe7a8594622f2761ba025cd680000000006c7af0a0c4205e6fd3e3d10000000035dd11612dfad9f5e9ba0fd000000001bd8cb75cbd29fef17ced7c000000012e96c1abc24be21a55084300000000bfd98c7e3f0e9e2fc0653680000000e04e8a7734972b3e41364940000000207612b9e7374b03f9c8c199ffffff91c9369d037dd44882e82200000003747f7bbda4aba9c3c4f6b000000083e5d643b76d17de213c5b0000000d6ae2a95e377afc069a898000000454489ffa0b299ba4888b100000029d7b7f2b3de64ad4d3c9ac000003fb6385578083d931868f380000026ea5a57269d5879ed93490000005d4eb0aad71e69d78254b800000a2eef37275b3bdb917f7e100000730975c8065ad04754b866000009c6307879160e8627f01420000065368c226a290e3944440800008c81509e86764d4131e7f40000bab4836c4eb03687199fc400000000061923cfc1aa4483e99fffee3d997589dd0e84392a600000003980ee26e53901c4aa000000027d784bd02aefa174f00000400a76542d8d5fe1949c00000001c65faf29a24e8895000008001e50dfebeca13f4e000008000036209938f9e382800000001f1053b7adcb9e7e8000198156ef0d94b4b89eb4000202042b01bb28f172a160002008848f19ee7673b141000403931595b433bde8a4a0000784da2d4c511315628000803b3d5807a7b72d566c0080ddc40e6451900a0bc4000006789f0e59df16adf81e7e6e49c28690613fe66000398bb8190fbfcdaa8f00027e3d9f885992ee7ff0004a4f3af80d95bd0dd20079c7f1bc2f6bf5ab17000d12503e17e2d9258cc00421ae1886c22d80e4c002fbd494c713b847c6199ee5ed612aba99bfa8019af2307641a225f6402f7a259735cf4e04360335d1c44afbee4d0ba79814d5e2142172cf883ae66440142317dc38dc62228bc9480300d00000000000000000018000000180000001800000000000000039000000000000000270000000004000000a00000000000000018000000008000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018180000000000000000000000000000000004000004000000000007800000800000d00000800000400000000000280000000199e000200020190002000202f0004000403200000000798008000803800800080dc000000000180018001800000003900000002700000400a000000018000080000000800000000000000198000020200002008000403800007800080380080dc0000018181800039000270004a0079800d00040002999e01902f03279838dc0000000
        else
          if m < 141 then
            if m < 137 then
              0x1a4dc94b2c8df29cfc493a1000000000001a4dc94b2c8df29cfc493a10cfffffffff5726dd5de842a362e541e0e0000000000d45bf8e428143f97e99e3c131ffffffff0fa629aba53f9b98307cf320000000001776a6b219e1e2a15ac270325000000002747abac80cc3828ab93a6518000000006de7a54d434a1d9c66a50900000000021b50cdad2c16c09624fe08c000000001b88f97f0864518997abf7c800000001a1e47b6280928e97c717fa4000000003715079055d4fc88bd14ee200000000018df2ac761a577bcca87d700000000643f549ed10e4c3f0b2de1200000000d3928fa71b3ca610445025000000001efed26cc49ab14b27a7f7400000003fae0c17af310b05ffc6ee00000000075743dd5006717917583a0000000045ca6f2588ffd7165e5b6e000000036d29ddb5761516a83c7dd0000000bba250b479a7f4a38787c60000000513deb6a2948ec0fb8e62600000068b28543964f90f6b4a8610000000899bb4fb6e82e443c9ac9000000302e53929a611c35b86808c0000008e6733f03dbb9eafcfd24000000dc792dabf6d502796226520000019f26ab1a2278a9c8052ab000004480a8d5cd9e75ba9b5095000000b2c3cafcd92ab274270c200000a44b85f81958d3ec9e7df000000000011c547ac5c585253c000001985ea2b757d2cde8defc00000000005452c3595e7e78e0000000048f3e82dc38477d10800000000030808a6a71520e20000000011dbc17a353b411ec7000000000169bc20b5fe21014000000034f1e83760cf5815c8000180011626888f08608bec00008001c1a232b571d76c3c000000006381dd77ee12eef00004040e6ea907c8c11e0e60000000233c64a73540738d0002004f9e021643fe3a19e0000000254827cb43806c5c000046f7f3e651bd5bb45880000018351f2e6d8975ef00000811672d2c2a65a2e68000000468fcec600e502b8000482a508f36ce1c648c000001afaff2081b2eefa00011c0576ae9ffa8a0a60000009c996677c8c001e1053784b0f1c0ce836a91800161f9a4f44ca60ca80006683f9968c38e881800013637ed11b11f2a000405ff9587249a9410e0003fffcca6133a9dcb01675550e744d78747e00055553350c8de771645816970fc1741fefc8000000000000000000000000000000008080000000000000000000000000000000000480000000000000000000000000000000011000000000000000001000000000000003180000001800000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800080000000000000000000000000000000000000000000000000000000000000000000000000100010500000000018000000080000004000000000000000400040400000000000000020002016000000000000000000045800000000000000008080000000000000000004800000000000000001100000000010000003180018000000080000000000000040400000000000200400000000000468000000000080000000000480000000011000001053180000004000004000001600045800000000000
            else
              if m < 139 then
                0x68f99999998895c7b948ae67b2bc038f921a3e666666622571ee522b99ecaf00e3e48d1f333333305a3fea8fb8618a6774315440399999999fe0185b674238b5371f072c90be6666666bd4e32ed0b5675bdcf02ac866ccccccccdeb7a1546eaa2d9d2005c4331cccccccc230a049a80ea33eab0a2d410000000000860c49a7f9fb1a6a9ba335e0ef9999998f567fef4c117ef251b01a580000000078b13f9078f5786ce9651e98000000007b0ef9450e73bcf011615e7400000000a23795a1491cdfe05e9400498000000025a6653f83accea4bac7bdc000000005ecf57d026f4d46d00b118f000000003e812792672cc0875d383400000000013396757d3042857c750e9a68f99999ad9de037757c9c871408018000000055a56a7a773c2691e7e5d3800000000378aec8506203740399a380000000308a765487a3fd6de19ccb0000000196bd7b1aa645c232756eea0000001c5165177b62cc01ab011610000000e08529f19f96585f327c9c0000000268dc0fb675aebda69eb8600000078e79710e4dee5c0655bab8000007e20cba58886ee325f1d2d00000069b70b1a6f23d9223c023f400000db583199e53c970524e7c5800000fbccdf825bc99b04b570a000000a19da6bafdc25ca980ffd90000046230f780295d2be234cb100000004041c293d3c1dde93c9c68f99985b88c2f27e8c3f94749000000085d277f2c624fde8e9540000000ed6db3150cbaccbdd14000000036dfe8a082e85334ca800000010589d68eb96c78c76e00000007f5c08e48ac4544e1f00000000548ce6d0a11da44a800000403d0daccd218c503ec800006e87cc1c97cbf7661a7f000008006d665c17c835de6c000000b8546b588b8e9bde60000010f4d44f95d4b029a826800059c23680355597372c0e000001ba04bc7c867aeadcf000001476c9dc7d3c13ad07000007c01bdcf3f827d292e0081f6e3144cae20e7131c80085d3cbd61349121617dc008ed05e7c4910b87ef8a8000361d3d725659fa67ae005d852612beedfda2bb9c0010eaac37307d5ccb375003a5564a7f4360eaf0000008d890a70ddc271c38a6eebd481afef4af4e1e100535946b33d12f8155000546ab8bac9bc7af0e2c0ccdb7b6a68030333df988a65426ad988d12142063d272e530a3e0d7360124484cd331bdf397a000000000000000404068100000680000106800080000000000085d0008000000000000ed0000000000000000360040000000000001040000000000000007e000000000000000050000000004000003c000000000000000780000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400040000000000068680000000000000000000000080008000000000000000000000040005c80000000000017000000000003a000000400000b0000000006eec0000080000534000000000544000100010cc80004000588a0000000006300000000012000000040406810681068000800085d00080000ed0000000036004000010400000007e00000000500000403c00006e8780000800000000b8000010f4000059c0000001b0000014000007c68786f80085d0008ed000036005d840010e003a50008c6eeb8053405440cc988a06301200000000000000000
              else
                0x4000000016c26ab392c72e693d88baa40004000000016c26ab392c72e693d88baa45402aaaaaab8dd6dfe22c6eeb5c87caf1498199999999cfd6c9712f88c344477b49ec1009999999a68dd9bc1de21c3d19fa667400000000000a82aa019c1750166cdbb0d08aaaaaaaab3fe2cd3e80cfddd7086995c0066666666980bf711ff583641350b3050004000000fe09f7c7de362b4582e9e0a0000000000023c65a1cbfde0bc73ebb080000000003863bbf87b77e9ec7ce3cb88000000002dcf9d06f3f43fbf85dc89c40000000075dac336c3a3465093021c4400000000576fb3052709f8f1b435837000000001d7184c44b50abf67697a1d0000000000a9793e3114ed1a57b72c230004000011149ec90aba01a82e39b4c0000000010b94f054e967a7cc3b9350000000000ade8f4f780659b0b417e8800000001c17516de86b0aff753d3cc00000006910302377df12795ae26e400000004b212ef43413bda9f4fb67000000011b87249855a3c3e3456976000000121dca1b43e1f21ba83401c0000001415f62db92ca8ff868cfd800000014730231eec00c06517149800000094029476756345b070c13c80000069d9d788a19acbfd55cfcbc0000068e7475a820b3370bcabc6c0000018ca957944be306840bf53800000afbffddc26fd6e0dd51da600000000001b6ff346f21263add00040001de87239c9680855376d0000000000168bbbb96e7318f200000000154c40a82712a08c6e4000000018644bedddc81f6247a000000093b389146856d4881254000000014425602d60009e4570000004695a973cc9599fd75a600000006ce435e46c6c2946c80000020396436a24a97db458700000000178b9195870e8764e00001000ca5b96d570aaa3ca800001e02aab4e803c2b79f8c000014c48b009c490ebc157000010101d67e455e7b4dfeb80000626d82cec89e110bfb0000006d6387fc4d883cb503000479dd5e49058699c317600000005772c5204318c09e001155286fd2f9a0adf7b70001864bf50b9b3836386bc0093b354c06887f885e95c0001440859bf9163afa9a804e562f6a19a9425bdcde0060dc653e87f88cec4140013497c1342486619bc300000bce861eaa41c1b0000f7af578eea3b13dd9b0065a5352f4f68d53a764070644a4feda1cee821c00406667eb1f6cbd46000fc8383ba6cc2a0bfee00000000000000000000000000000000000780000000000000000000000100000000000015400000000000000018600080000000000093b4000000000000000140040000000400006960000000000000006c00000000020000039000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010001000000000000000000000000000000000000000000000000000000048c00000000000660000002000010c00000000000000000100000f7000000000065c000000000704000100010040000000000fc00000000000000000007800000000000000100001540000000186000800093b4000000014004000469600000006c00000203900000000000001000000001e00000014c0000101000000624000006c000079d000000000115580018600093b400014004e560060c001350000000f70065c070400400fc00000000000000000000000
          else
            if m < 143 then
              0x1e9d2d2d2d2e36ff2b63847fce63371afa007a74b4b4b4b8dbfcad8e11ff398cdc6be803d1a5a5a5a5411e9ed39f4e5d95d3f85ac03369696969165e045eb798f7e9a917b2a47980b4b4b4ae45874292f1c4c868d4539b03a8f0f0f0f19f4c2d8387eb5afb9603448dc56969696c9719ed7870407e40953e55c000f0f0f0fc3e18683f58c92fdd76d5c880162d2d2d3f0f5e3072f96f19316502de01333333329017c28ef99bb2b5aa4bdf802000000009953f460b67bd59d9c57c3803ffffffff67c94710f55e12d990599801ffffffffe058117ca203cd38595bc4d80000000078daa3449f6b343e29abdcf4c00000005ac1205c7de28b5c5cc8a20000000000134b1969d624bf8084352b901e9d2d2d578f538ee62a7cb8e6283120000000007754ba4fdaa9d6fc47814800000000269f70d65e29b75f4050488000000002f1b8ac8e4d473d738cdf1c0000000053ed7be9b76f48a79b027c800000005de90a77a0ed74516cd8488000000097be8abc8558b0a5406fc5000000007bcaef87e74b1b7bed1f8c000000005aab7e2ffb49d58b2b513c00000002a3edb1b60b035cf15d79f00000029829762d14f4e2a83ee94c0000007ebdcc7c75e6bf3fc3b381a000001e5806be2dfd59062d43778000000018eb5651e23c41607b976c000005bf9966d752a312d6adf28000000000000f79abce1e5bb5d6f81e9d2d28ae7b1b4bbfb38d154680000000091d06fb972133d9c0630000000043ddedea8219439f98a000000037815a69520294d2124c000000178865dcf381c16234f300000006f78259d29501992c98400000019d1cde4c8a6d1ad1d600000013f3ff9436bd37123dab000001b1b464a50d15882c962c000002058666b1203c600819c0000022315998f63ee152a263000000314e323f12a86958bb40000084fc140f9bdd88593af000006fa033873d95cb998c2c0000de24ba6f938555988f9c00003eed99885641bf8d2e700007c0800b278f790ed15be000297e7e617ed99d3163a20000413396966dbb112831a00077f852ead3a4a9f626220001c7f015800414b88283800eb8e995bdbe84bd57b2000b53e24a7502b414a877c00198e3b79ff947da359501eeb217ff2702de7f52000126398fc3d5cdf88e1c20223f4e8900903b131d1203bce0605f4a0bded9e981e7022953343741fe8aa0017aea58268960dc7418c7803f426bf7a65d622c000000000000000000001e8400001e8000041e8000200000000000091d000200000000000043d0004000000040007784000000000000001789800800000008000ef7c0080000000000019d0000000000100003f280000000004000073200000000020000059000000000200000090000000004000003000000000100000060000000000000000000000000800000000000000000000000000000001e9e800000000020002000000000000000000000000040000040000000100016480000000800004f00000008000ace0000001000026a0000004001e980000002000123b00000200022340000000007bf8000010001e77800000000017c0000000047800000000000001e841e841e80002000091d0002000043d00040003784000000178980080006f7c00800019d00000013f2800001b1b20000020590000022310000003100000084e000006fa00000de2000003ef81e9aedc000297e000041300077fe0001c6000eb8c00b5300019881eeb2012620223d03bc81e718017cc780000000000000000000000000000000
            else
              if m < 145 then
                0x41555555554f99cb8647d22a28c74648900041555555554f99cb8647d22a28c74648900f8d6969696fd72594c765d93dab6c6ddbe0003fffffffea7d826d07074b73e87131df0156b4b4b4b782218a0cf70bf8ea7bc8210000555555554e0096e4082262477252ae36559169696974d405f2548c74807b33ee4f800000000000b0938832ff0dc2efec6aec4cc6c787878337f8986acac44340c70cf4c00000000007cf0cd1fdf8b426a7ee5efb8459999999913e28a086e4d1240cb3e7700000000000fc7b6967f9dfdb2e419766d31ffffffffe3230b37306bdfdab9a062100000000016b209b1170dcea09cc454b0500000000038feac5e7cc18a3cbf345418000000000c76d8cd5cfbfda65d4b4fc004155555601662319c3b8737f55d6900000000004b3f300b5b95db55ef31ba00000000003b0907532c7ec9a5955d660000000003fac828ef5ee2b174df14b000000001e19697bddf26abacd1b43d000000000162abf06b7ca121cdf3f52000000006ecf808992d0643eb742c6800000000c2f3945b1d984e441e59f800000008642011f1c85aab1375072c000000070ad94e0c8aa3c43af4f58000000003d139c3ed2706ef91349360000000398143e5181a7f3e968edc0000003f878d8d3c9bdbad8bf3d93000000020208774e82ed6eef25c1c000001b7fd70095e9f1b571fb7728000000010082cf5b22aea0d226f000415554cbb60bd9830ca8c16f300000000100227c653ae92086e1b0000000400bf7a027f580b7b35e4000000000006dd176f35403825500000033ef75cd11295966e878200000004131985f7252a0ab385800000010e490c89d1e6527835c0000000024d86c225aef98a0fe00000000d9058a76612da45d074000001045c524fe64b662ba9b8000000977158f052dce590b80000002027444a57b133e2ccd40000003608353d7c64675c983000004067c9731588c433ddf0000043599208ad1a7beb775b000000263402d431c1633b21c0001900590a612cb54384954000104073923df8c450d3320004494159edfe5194ee7510000000ff716c23dcb702f8f0033c8be29ce33ea143f6b20000148d441cb62a28b992a0000c72eb23c62352ec627800024e97a2e62e570350280c6e0489e94ce5bcbe7abc00053b60feede4f4f6777841ea3c624d1a7dcc8f5c40003bb7d79df8ae9ad4bb31daad295df9560c3966c00054c2831179c01f867e41a9ebc251c58df876e5800000000000000008080004080000040800080c00001000000000001002000040000000000400bc00000000000000000000002000000000033ef700000000000000041300010000000000010e5000000000000000024c00000000008000c99c000000000100000458040000000400009f00000000002000000f0000000002000031d00000000040000018100000001000001118000000100008000000000000040c000000000000000000000000000000000000000000000000000000000000014000000004000406000000000000030000000000000000000000800ca75c00000100000160000004004571200000200000340000000033eb4000004000004c0000100041b900000000080800040804080c0000100010020000400400bc0000000000000020033ef70000000413000100010e50000000024c0000000d9c0000010458040000970000002027000000361000004066100043589800002600040c558000104000044944000000f0033c8b00001480000c6000024c0c6e0000053841ea60003b31daa0005441a8000000000000000000000000000000000000000
              else
                0x6173d2b2b2b377568f8f7ea781b236c2649a185cf4acacacddd5a3e3dfa9e06c8db099268c2c78fcfcfcc46cfad03fefc4c8d87ac7a340ccce7e7e7e2dfef3246c1ada489f49514598da03dbdbdbfe4b794a39a95e0347b7812206591d1d1d1eeecedf8f52167118df0beb00115a6a6a6a4882f1694e1987c307c2753a000981818181ecbbc3bd94079f59d015b805402a5c5c5cf66aba316e8e25fb666db7899904848484f11df278efeeb65e428697100d995959591a7f5283db67e2765dc77aec0396969696d19c2225bd54cedd55a95d890a181818197b94b78ae7e2a90ac2454c066cccccccd7f9652faefa3c40600224d831ffffffff7bc688df4fda0599b7378c80000000000dca23be8aa1063a52e230a60113d2b2b2c3e89a2522ff13a768fb820000000000e2f486c6558afec2fba8b98000000000b592e76acf3826ea26be6f80000000032305aafbdfb0f399342534000000000d15f58b25bb6faa3779101e0000000065cbaa2212735ac77cc1081000000001a1f736b53405c3205d35aa0000000054a631b414b069923aecbbe60000001e10f151d664b64d8b8adf4800000004d6466ff0b6cdf39a0a5e9800000009e8b9c5866cd03c960d99200000000620439209a486b5861bcf200000001679b0f98fe056e5a3e3d3c00000009d4334a7e5d933ede023a90000002e75fd5b571e7a6c971102c0000000004039ced9b2c3f2d792ac6173d2b34c80089d69118d52ec2f000000000c5e0f902a1578e7285a40000000101c64b684a904516ccd4000000009c055828171aa9bf13f0000000e2cbf7eea325487b0ff080000007210bc3e56dc77a4389370000000947c130dc48eb1680e1e0000000e640a9ae882622bdf3f800000142bf2e8ea026d0b949448000001719a21334ef09d1ea13400000a28dbc00f457fcc6c197000000fc33abb0e84d4fd795930000017d098b4305036e0496a2000017768b169827a4d55507300000bf4608e5c0af7ee859a8000009af0282408483cae5cd80000d3922600cef6307fb6260000421ce381ae2ef5ac7782400095ecc656834ba576a6c0c000f79bc2bfca4e96c983fb800fd1c3c703314be983b53c0064203cb7a73f05b0f717d0002bc3fbff8e142f7d9a280009f228d4e9541175eddbe0377ba1a4dac880f2823df81915d3a25d94cbb5c26a780d920d10930423f03266b803b64d5b2b864e5575d6508e7c06470f664739f276e66fe76fdd31ea960b542a31cee31364244cab46344000000000000000004040617210006172100061720000080000000000445e4000000000000800941c4000100000001000e9c10000400000000011d4a0000000000002007010a0000000000020038478000000000000000e64c0010000000100051f9800000000008001f1900000000000800091b000000000010000e6d004000000000000ed6000000000200004380000000000000000000000000040004072000000006113720000000000000000000000000000000800000000000000101000000000001e4ba000000002001470c00000000003afb80000000400079280000000063360600000008018e5d4000000000d03b000000000025088000004008e94c0000000064bdf0000000031cec000000000403261727172617200000800445e40000000941c40001000f9c100004011d4a00000007210a0000003a4780000000e64c00106724d98000001719000000a28d000000fc31004019651600001776f00000bf46000009afe611301218000421d000095ec8000f798000fd1c000642070002bc50009f2c6377b801915c40d920003b6588e7ca66fe131cef000000000000000000000000000000000000000000000000
    else
      if m < 171 then
        if m < 159 then
          if m < 153 then
            if m < 149 then
              0x546eeeeeeec8cb27ebcabc7ee2c6656480000546eeeeeeec8cb27ebcabc7ee2c6656480515fd3939392ea5d69ab9b88eed457c5454b187db8909090fcd0f7d73f528b29ca7ebc81807870b2b2b29f02ed2cc47537ed253cbd918004066666667963fac8f611af8136c79d2780b2c7272727781438ea7c22a59d6738e5140006d4d4d4d4ae4b64f782f24a4dd80b61100433cd4d4d5ba1174c257e13351f790e0700015555555408ba6fbafd71f1ff323e2b2118282828280e72d76b1892ebba6f6093f1818606060649ca04414ceba50550c64be8101f0f0f0f1d7e5d0e5ab92009e04884c000000000006635955fb5ce7314506d00a88a666666660b74c26634111cd8935806600000000002ba5aab0cbaab49bc21e156000546eeeeaf317f930ae3d1490df14b6000000000009fffd610846b47079a536800000000001c37994f659cd9fe01cf1780000000013be74e1d51301eb8b269a3c000000001dee3808cd7308a3d0eabfa40000000011fd70c40f6ce950d438be10000000006d043eea9b5b4bda0b454d40000000066080a2db88028f373f02a800000000296e16e5378424683594bc400000000777df8c6af8f58378c7458c00000001bbfd7fff106d91e1dc2eb88000000031678bab2e5863764eb289400000007632168900549f6ff77aa580000000762c6229fcbd18c51e5054800000014c4423ed972db515eb10a60000000002662f5623f363ff2b3d9000546eee0114b7ebce1d04697195000000000066f0d4bf28c8ad70e0e0000000004b13854fe0c017c96ff800000001626282d945a369cc5aac000000012630edc08186b8e4652000000000056b85b1e65472016fa80000006ee6a25fa4eeb49ecbbbe00000063478316f40b44a3f64b400000048597719f8a56837450120000000137f398f0ced2966dd8c000001906bde0377825282538a800001fd39695493214697d9b84000014b197da9ded05659ee9700000000fd3929c2522ba5b315000004fcd7d9fe411b084a0e70000007dd0d5fdd7a09e359c4c0000349f3dd83e3136e1764530000050540694cb855ecf3e760000c74ba91f0028a75298178001e523189f51442af8cf61c001749e0ba8de3cf312a3dc400011353bdfe1a531315e5200028b541862f81849d4901e0060e117f7d291f8da5fd39004506e91a30126e558fafd00014758195de7a6b2760c00192e2979827a24253d0dd00187a8873e8bd50d8b4808108dad51e3944b2c07725000156c7627e9da4be42f008e78363e559243222bf5000000000000002000200000054200000542007b87400000400000004000062a0000100000000001449f8000000000000801e627c0000800000008017a6200001000000010000056800000000000000a6e60000000000002000747d000200000002004f4d40000000000040005378001000000000018086800000000000001b11c008000000080006d680000000000000110a004000000000004ed4000000000200006600000000002054745500000000040000044000000000000102e0000000008000008c000000008000904c00000001000007e000000004008edb0000000020067c0000000000000a4d30000000000047480000000000124900000000000373400000080106050000000000005c8000004008e9120000000002660000542053b805000004000066e0000100144b000000001ee27000008017a62c000100000568000000a2e600000000547d0002004859400000001378001001906a800001fd39c008014b1980000000fc004004fcd6000007dd00005727180000050540000c74a0001e523c001749e4000113580028b500060e11004506d00014740192e200187a4108db40015688e7880000000000000000000000000000000000000000000000000000000000
            else
              if m < 151 then
                0x19f6f5f20df210b08dd96c953b89ea364ef1c067dbd7c837c842c23765b254ee27a8d93bc7033ef69c639c60201ae1a91d7d5eeda80c160003b844936c93106570cace029200b424df73c1e09e51ae51b4ca2910c9e857b382b804bdb801abcf30cf34c216dcc642584a0fcf733a38c7c2255aa558bb60d9350cfecd7b1d54f110002fbd42bd418ecaf609a1503ee237872d3199efd8a758a6894464fa84c234cb3b18ab0019af30cf30ca1ed97c7979ba1fced8aea102f7a05fa05d446c073353f45da9304984e0335d22dd229b93bfe111159011e8d69a7c798132cd32d6b6f69bb40b455d6b1abee003ae66666663a6ee831b70faf30c1d846d8dc62e2e2e2a2dcbd72d1f2a1230fb73924000000000034c0000200bf865d292488c0010f5f20df3193511358c21a9b7ca0654000000000053c93d7777b8e7e201870f90000000000bea0a78e9b0b2a490c6d8ae0000000000b5e856cb01bce296fa5f25600000000004ca45fea6008e5448a08c58000000001ef98342bb205d2a623485e80000000022d243e1e4b7c7321ccfbcb400000000788f5b72ae143bf9eba51db19ffffffe615eabbb16783936fabc39e0000000009af5e1b1e8efe094bc955400000000324ef26183a6c4e964627d9000000000957dd92648e0df01552530000000013a04c9e599ffb5692ca0d080000000a9effb78860b203e0d5d8d00000000cf4d115c00d568f3fc9959400000000261d4c2f30206c92b05a599f6f5f216e2f67a59cef54e7cd400000000000329f2e01e5d6b2a5d7ba0000000003996403cd9a11903b1f2000000002aba64fe7d100057b9c5c000000062f9d036c643b69b7fac68000000048ec035957aac671ac74c00000009fde8f0843e7ba6cc081c0000000c674cc0beb6988253c0c0000000888c83657a27058c1b4c2000000ae229024785c6a6d4db76000000dfaf9e4e7df52b0a09154000000869c1dfccdb1b49735012000001fbfc06ceb8ee086b7e97800003cbc53cc8a87180b801594000032730f925575de8717f60000002138cd660295b139be9dc800014b6fbd8f5881a3b61b2d000002592b86d4f82d0b64ec570000210e9cdb1db926edb5d620000259437ec037b2a99e39200007d1a55bfbea8bd7b9564200038c033e4e8eee7e9b0556c003ac1231ea454f8d9462d9000209a1dbd17c78a7476e410016c27da1034926dd0dc19e00abaea10cf3553a2ae628f00f5a3644c74dce871baf5200cf898524f7dc598885f220678fe0b7c1029d5b9534483a5e0ec87027ce2a850a701cf378de1f83079ae5bce400000000000001000100019f6e84019f6e80019f6a80000020000000201bcc3d00000200000002005c7b70000040000000400a978c000010000000007828650000080000000806d0eb800008000000000f1bd1c00000000000000036708000000000004006d62a000200000002019e237000200000002007c1c6000400000004008bf4e00000000000001c4b20008000000000019f640080000000000045c8000000000100001d60000000019af1ea95e00000000020002179000000000000001f70000000000000038c00000000107e3d35000000000005436e80000000000cba7e0000000000023d120000000059eff42e0000000001359e900000000008ba100000000000444480000000007bc4e0000000803b4190000000001c36ec00000000011d499f6f1b6f1f7e800000201bcd7d000002005c66700000400ad44a00001078281980000806d8ea0000080f1bd1c000000036708000186f10aa0002019c237000202ddade0004037a9ee00007e7b84000803cbc640080f2b3d400002138e99ef1ebb020000259270000210e40000259460007d1a300038c038003ac12c00209a419e93d8800abaea00f5a3500cf8860678f883a5e3c1cf364000000000000000000000000000000000000000000000000000000000000000000000
              else
                0x10575050505618f88e27331ba9aea0a27e100010575050505618f88e27331ba9aea0a27e10cf9688f906f9e6d6bbdaa9cc801fc2fd6758e0003bad2d2d2d8e202fec1dbdf4f9bc17f2f131dbb12f10ef19b628a68e8fd67ed4c0135dd00054cb4b4b4a3578ec59b22b6f1a781987e051fa93cc33cdac2c135be08b564967a91a039800160606061a378f75ce24cbee3d16d674000066810ef11a7ee97405cbce69b9a4fa4d80001363636368b46fe2ac78a9ffd301345c80405fa05fa0063eee6c17b16312b1b82d400003fffffffebdc20775b40902a0e2887b2016754ab54a9c2ea39fcb236b2f01e9e58e000555555554e61d6cb120b15232cbc4cea45813939392ea511844e2ad68c713cdf3800001818181858cb38de44d28196bd77c180010575050774bdbbdd79bbb10605219b4000000000009c8aa4c7b3056fbd67a65a800000000003ef628f0383a69568b5eff200000000002ead803309a38192ecf30650000000000c8b552cf732d87cca943da4000000000014c3aec47ec97f4827dff8000000000031bca0a94b1be2e965161970000000000711f3cfaac5ae51afa60df80000000020aa77b93ea50908d1b88c98000000001a1b1d6b18ee4f0add34522000000001a04b6cdaf660372a99ef6300000000034257482dc0bc0589cadbfd0000000002c4b84cb4503d75e806a2000000000631375f87c57fda832de2ca00000000e5b11d87dd6f7957d03965000000000030ceef31bf03b432fc120001057507e91c22e462b4564c0c99000000000040cc5186c88c4d8c9bde800000000ec06b48e049644686253a0000000000924561721b5cdc28a1d000000003c61891a709693995fb4d000000001194f7ce6998dee22c7f20000000533f0f146b71b54bb73a3000000019758b076650287a3aa73c0000001f4b3e091d51bb9cf5674c0000000043f50cdcb51d8a37161800000162b2d2e78d69e1a5008ae00000001fbb6cbf3e46c655a9b100000088bed4cdee5b369a981c6000000137ed14e8139b985462c20000001223da8beb563807d284800000308b03a7a9e457ff1ca6400003c870bdcb6175514068b9c0000044abbf8de7336a0d191980000ad1961fe33852679011ae00000391a09cf0234b1e8fa2c00002fda780d2392a18f0216f000004fc7ac0b272b5955da5600062e53d2b866cbdb81d53f00018f22193f91b4d8e968838003aa23bb38ad8c432548f100001292ee7903aafb1c0db3001994e1b1bb1fe860e0b9fa0003e3c5b68b7f1d41ebf6b009a9734878d07de7a38fcc0005145512155ab92e75fa80584a16362bccf175903c90000000000000000000000000105080001050000010d000000100000001000177280000000000000400c76e2000002000000000000b4b00000000000000030fb6700000400000004001191c000000000000004073e980000000000000180748c00008000000000239e80000000000001000143f000040000000404f9bce0000000000000001599000200000002031677900000000000000117ce0000000000101355118000000000080018df8000000000090405460000000000000017bf0000000000400009720000000000000024f000000000000073ba0000000000000582e0000000010551b8500000000081988224000000000019b66c0000000100001470000000040564fe20000000000029c100000000038ef800000000000106c00000000016d1a8800000000018d7c0010509050142400000100010cc000000000c7f960000020000924000000030d9df000004001194a0000004073b3800000180f408000080324b100000000043e8000404feb7800000001fb900020176bf5000000137ee00005042760000182892c00106bd7580000044aa00000ad19400000391800002fdaa000004fc200062e5700018f230003aa2380001293801994e00003e3d009a97200051400584a50000000000000000000000000000000000000000000000000000000000000000000000000000000000
          else
            if m < 155 then
              0x8f383a831a8383786176ac2080a1240785172023ce0ea0c6a0e0de185dab0820284901e145c811efa596a596b5bc7e9133bfbccd87a292130403b52c851c850eed3a3687559f6287b6b0eac88ba455e385e32efb2e14e0bdc014332dd85c066ee9c5566550f7b3358bce9250bbd530b13b31f4b64675466c69f24ff87555defb1fcc0ff0008d89afc9afa1dfa588afc5026efe7662ec6eebdce178e144e3e0693c4c4fe41c38c4c18053591a291a352174f3fb82764ea4efb99780546a41724166fa53621940e0a2b03dd8e180ccdb4d2b4d76211bd712bb2bd4016bfec1988a646204621ace1a33b57cbff08adb692e063d35f935f8c7ee087df36d8999cfd6b790124438f438c42bc2a1a789cfaf925a8157000000000000ff9952eec7bc332a4b26ff2000285ce57c9a78629ebc0dd44e43531e200004848484ecadf75ea2a1d1bd6c02ba38000848484857e445a654053d405b1b2314000f0f0f0f1358ceb4698e43926207c51001fffffffe2c763c7ecc7697dcf40f1f00000000001aba6173f97ddfa17126c9cb003333333340e4a4e3ee2af49e0b0916d00000000009b04acbc6d798cc1110c7d40ef9999998d6557a7b4a3bb3dcf2dbde8000000007bb3f79329c23b56c6d60d6c000000007d216d1c065b84a39daaadd800000000af403de03cdc5c9c8d2bc301800000001e29dcfeabc9233ce2ac114000000005e1bace6631638ff9e3d15e000000003a23cd74d4158cec37d9cb600000000034e0c3a2024448b18b881c08f383a83a2baae5e9e374c23ded850000000006b85e42b3c05b73351ea4c000000001e9312e8cff86500046a1c0000000061fa56968139f7cccdd6c0000000035dd27f01cec29e74afd90000000005ca7e69ecd64722b8f8f3000000004d25d906d74c8d5e6704d0000000007193f96201f40d4e44a60000000c692d95fd9f2bf0c7f0770000000097f0c56aa9cb595b205a80000005ce3e0f16719706d029d64000000d365746a7275db6fedc6e800000065b7af87d8a8dff655730000001e25fd3624edd00736cfd2000001c7775cc8c9f461ac6645e0000036d235c49366c07884e32a0000007e55586d8871c67af401800006d29bda3430e2769553cf400004f16dec3cc24dbb282a8f000009d8b91e160ad9a30969d3000039ac7b36a480dc91edd0da0000651e98e444d3683d02cb70001d237b17c19be8c84880dc00029e7bc517b1d585ffedfcc0000d60669f49dea53cdd87f0007d1e5af13772fea668338c005f9d9a33af1e87f4f7e74400a5793d007426704f522da000c5bd45599d4e60c8789fe00f1da28bdae72af324206800dbbb40963e54bf08436870000000000000000000000008f38a0008f38a0008e39a0000000000000000150c094000000800000000648dcbc000000000000010d93497800000000000005c6c5aca0000000000000004c43300000000000000231f0f17000004000000040a4f3b80000000000000010438e800008000000085c0fab40000000000008e53a55c00010000000002ef8ba8000400000004157880c00000000000007f00fd000000000002006b6ef00000000000403ee2980000000008eb6e4ff10000000000000017680000000000080003c6000000000000000d50800000000042b3c16600000000000322c9c00000000020343a0400000000040b31d42000000000efeb71d00000000085bcfcc8000000000e0c17b000000001024adfa00000000595bdfbe000000020701db70000000000b0f580000000003ea0ec08f382f395366f80000000151b34c0000008648ee000000000d939ec8000001c6c00c600000004c46e800000031f0ead0000040a4f1160000086ce1478000085c07ad800000fc26c24000103b666980004126e2540000133c4dd00000a007c00000036d22a08fb1c299400004e9ad380008075ee8000f92844001fc653a60000651fd0032e105500029e7880ef94f9c0007d1e64005f9da800a5790180c5bd400f1da400dbbb600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              if m < 157 then
                0x453087c7c7c367c962d8e9d194c968c92600000453087c7c7c367c962d8e9d194c968c92600040716dc8e248a42ef7922f5b94534d9b558e70019fcc3fa63facc648df46263e4f5ea525a418101e1e008910968cf4ebd5cc6bca9df1481a280014287e7e7e78a1d6abe793124b2abd95dac88a9d546f3a6f884e7ee8a6c75868edb5cd44c0060dc0462047256d74b15448bb748adecb5a00134960f294e8aa1d64ae08df0da519841a300000bcfcfcfdcc0127c93195097300fda63000f7afb2e7b264eeeb41b79a5027f4cfe8420065a4b2d4b2a702a3bd7eacfc7e9904cb128070657412743fc11fb8b7adbccb4b190da3c004066666666a78b838809c56df912190d900fc876dc76df6f14d08884aed3d354cae840000006600660618165f6c455afc5e45a950000257a0e0e63b3640796fd0e8b47fd101000000000001b3291964a41e4e2bc8131ee0001414141456b1f9e45127ebfccfa01b48001f9f9f9f9e6f8b82286eb01e757e48e40016969696aac0a815396e0cd7b692f530000000000060cbc289798461266ac51cd000cccccccd3a2684aabff860c6a6fd1360066666666857f36db53972a36e986af10004000000eee2ef9e325eaa2d24dd9c600000000001cd2af5239900985aa6242a00000000035b168d9db81e7552ce30160000000002f978e23d1982742f09f3218000000007741b3413b7de092baa5fa3c0000000053aab484229c3bba507a29a000000001fa7ff05a05ec4b20d3a9ad000000000019a22376f29e2bde59ca27000453087de87ae9974ca5dfe72d49600000000002bf7b7fa7946edcb2468c000000000e1ae3f146f7fe0f7c56960000000002088f345c0f679c28c04d400000000105bcf2ad2f4b8e2b89c7c000000004c594864cd0b76c5b797e80000000185b323b5e71585c8d227400000000611daffc4ebdd1a6b012e000000002206e9556a8343145512b000000000d5a8f59543eafb30f26c0000000a3a2ec8127c47b993b68c00000000b284832a91c1f8f7da9780000006047a1d6d679b461cb8e3c00000012ed2f071fbbbe32018958000000e0501986625abd1e72d16000001d7f2564f0f15787b35f82000001b3d0916fedca569fe8f2b0000004c1fc4971a1142b01e3b600000ed186e65c27ff134c38700000038d4ca9d63ce2535ee5a0c000000ef9223408a0d5fddc4040000442932828448535c488a38000266551ebcf3de515c7f5800001e9fe8446f778ad0eeedfc0001964aaefa9a84ebe37f2fe00015e5d4a2870c9e2f93722200035e33f7d442b3131dc9360002388d843a53db9be2893900066dd1728736f6aa479c890004125e43e33535337f82ed801af04cdff64a2567faa9400000000000000000000200300045340000453420079c970000000000000004006655a0000001000000010053ab380000000000000087e20058000000800000000535b19000000000000001004c7fe800000400000004a66979c0000000000000061353720000020000000218d267200000000000004015d46a00001000000000efa43200000000000001868f59c000000000000934c7bd4000100000000000b90e80000000000046cd3c6400000000000006fc6a700000000000654880d40000000000000005be00000000000101022c08000000000080016eb400000000008095421c000000000100075d08000000000000d3644000000000000403e000000000021c9336b00000000040003cf80000000000fd5434000000000984aa3d00000000013aa85ac00000000004b81e0000000006d787e80000000006fc24a0004534450a2fd6000000000063f6e00000010150911000000007e376d800000085b57e80000000004c5950000004a66d73800000061357d10000021cc65b800000001595a6000010ef7acf000001875303400001385c46c00010012ed1800004e041c2000001b1f29000424c9dea0000004c1fc00014f90c98001fa74b640016967910000044292800ceaa9ba00678f99c0005964b200015e5ce00035e308002388d80066dd00004125f801af0400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                0x1638db97c517c768389d567658df59ad0b64e00058e36e5f145f1da0e27559d9637d66b42d938002e591741e441c584dce17a5c5e688ee11370c00c8f6001a8c1b2766401b61d4084a4b222315c067939fd13a714921bd2dd9e5aa4fb8dc75e3483ab5805772d7414a3427dbcdc682366788bbec1c4646d4e8d4fb11f78936d7cb537910ef8a2400198e0e670e61ee0f571cea4b55e27a8e8f181eeb218ab062a201af5e70af331e00251933c012638ab68ab7db076812ef58c6465b530a8c0223f6e818e837a9215915f8d41dcebd8aa6c03bce3c19bc1fcd0d267f32729186fcb32cbc1e7024c470c5b7a2f75a23784d6026e94ba98017a8689868e26cd6d888ee5186da3608148c7802375e376f63442e49d7907c8b399bee80000272827284f184d2448790e3625d966800000285369bb80714016998b8ea290c31aa00009e529e53ba85b59d8bbce9587967d4600024fb04fb18636d4a37a5a27ad417a5f9000347474744ab6fede3d4d499ff23c46920001f9f9f9fab24a2f1e5e6f3c4efdc7bd000696969692b43899572f47aa6357383280034b4b4b48e17f2c18931f318894092f0000f0f0f0fdcbae8019150cb515d2033d80162d2d2d39eedbb8ef59a6d3277159d401333333328526163778330549c548ce00200000000b761f161cebda74dc2ad8ef03ffffffff1d3a93c445eb33d3d5888141fffffffffecbe0a0f821a2e092452a400000000078d67224c5c7ce010aa3a008c000000054011b12c089a5ac5df32b5c0000000000018ecbed2e3a9b871ea50001638db97c87ea16451f204b907f7d800000000011bc7655ca6b40815e4cdd0000000000e14775b475509e2faedf100000000065e28a3115719914bbc78c000000001abc674181e68aec6b52a0800000000227b17cadb065563cb261c0000000015e5a3ef3ab1c9377bd1c000000000c938dd5be8f50e257755a8000000005b0d33db822e43cc33dc800000000f03495a74c18ff12168a600000001be7f2f0d7763c2ea8b68e00000004c359c4e495d1c0ab3aade00000018cff7ebb2390b0302126400000001fa0ea6d5520c5b69867cc000000298a26b0e8190faa74bed4000000cd9983b18a1b577190ec98000000925a2703b11ad9154e43a000001325536d3e4acf2aa19106000001fb715412b09340bfe0340000006515ac633eb40ed7b2bf3200001be765f86465bce927b3b680000308557800cf53cfe5696980000936fa55ca8643dfa29e98c00018adf8e0c21a889622c9678000718a96778171e9d6a212f80001251b2437532e0f31d7a5b00013284c9c8cd36fffd93dff0001c275f92c09782180881b4000e99bd1341791c7702bf9b8002fdd487a65a20e60b186bc005d72bc479b940ea64a8dc00000000000000000000000c001638c0001638c04016788a00000000000000020cdc2fe00000000000000020f675f20000000400000004149144600000010000000066727b280000000000000086f6485000000080000000aeca9bd40000010000000035dea6200000040000000180bf38a0000020000000324549d200000200000002029096600000000000007a776bae000010000000166c3a230000000000000eeb4b294000000000000996351180000000000013f2a79500000000001629d3ec6600000000000005c2f1400000000000202bfed90000000000040356b80000000000010489f6e8000000000000f450640000000000835566f4000000000105bedc68000000000097dcd460000000000102bb39000000000003622e500000000045a97a6e00000000199add700000000006e1ae8080000000059be678c000000003f2ac3f801638d63ffd1c2800000000091c5ff000000000ddaf510000000417c0d82000000166174ac80000000676e484000000ae4ad67c00000135def210000004f50f06c000003245510400000001367fd000003a504fb200001649d5a2000006ccf4c7800001c1cd6b8000027e5bf380162fa13e7e00009f60cbe00024e4b3e8000341161860001e21e870006959ec34003427dbe4000e85d1800165ca7cc01321628b02013285c03fe3d8b21ff1664d0002fdd34c05d72a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
        else
          if m < 165 then
            if m < 161 then
              0x4108cde4b1e4b195c82a93edede2e9534af050004108cde4b1e4b195c82a93edede2e9534af0500072dec3e28be2d7c502852c64b1832033c3af60003e33ac53ac52321c408b84f46326e53e6f4100a95f8a8b3f8b3812acdb9d7f76c2b7e459f43000500d853ac53fd65025f5e8820cc505ad4c5a0594764d09350c73b75c0fe038667831af91ae000024e95ea15ea0c90957464f82d77945eb4380c6ec8e74aab4c0d3d60ba4a4085eda5d9396800053b649b649aa57c41c3e71d053f1d4b06e845ee797e717e38cc298b9282f8f9689d7d2dc0003bb7e817e8b52cf4a667cd8c3c4ecea42531da9cdf981f96c28624e6de8562a484f076d00054c396c397a3fca6ca96ad627bb83e117451a9f90791067f2b137235e16a80cc17620a800000282828295d6c4eadb9c8b2792b9ebe8c0c012eeea921f228758755cf75aa977241800000505050554049049015efdb54553d7280440aec8aec955f200c0f3b7ae3fdc6bf020000000000000cdee1c041687bbef0a36eb0031e1e1e1e013c895f2bbb4dd139f9b2040000000000002685321ec5b055b7891d768101000000008d14e0ca1547ebf7076d008000000000000900480422c6dff8198a3770cc6c787878399736aea25d5e6af8a8a6d000000000007df70e4416bbbaa56b79d1c8459999999944ecbb2a1505d3e6e8e943a0000000000fa85fe5e1f5695222c0fd7331ffffffffc627f19c4e43c0ed3b9996c000000000162e793553b6198650ba70445000000001347ebf6fc96b073c4fc2ad980000000000469b01887655292efe124004108cde44478380332be7dee2866dc000000000048359a65c8801a39ae56a00000000000eede2ca0fb653a06a8c9a00000000008c7c3a94e6295b186886a00000000039f2f01ebda3a5128446b30000000000cff7232bb54bfe55bcd20000000000fc1f3a38fcce8243bdee80000000002cdcd8e43ee0a482aca92400000000b5e5563c56685c3267da00000000004f16ae74d6c05caf4f1ba0000000038dd0cf67ac29ff265eb7600000000a0fd73b9b43c41d3b2872000000008307b0fa2bc63c017387300000000e47c8f91b7f6f6e1680c80000001c18a491cdc296d4b626c400000002a7fbcf253aa0339893fc80000003216650ed2f4d5287cc3f000000074ce29330a9e8edc8909e8000006c72ec1653e0e15a4d4dc2000000339bd30a694251307dae900000370ddb7c4a2500423997f4000001053f847319f7be334b63a00001d177b928d215f1f1d57108000005c5fd265c132fcc24991c0000470e4b9820524bd77fd69800005973427fcb8116a86e69f00003f6d587c6c9bf3f5582c640000460f1dd40ca647bf488e100024e80b579e58a8231357a200001ca81b65cf21f73fc6464000eb05d813d1b04f83f928c00000000000000000800080e8004108c0804108c08041e8f400000001000000000027aba000000004000000040370c66000000000000000200b8a94000000000000000015ba925000000040000000004dbdb00000000000001000d6a14f80000000000000002677000000000800000cc2b474c1800000100000000042c9dd000000000000441138522c0000020000000001d72ab00000000000033e28151b0000040000000417c452200000000000012f8da098000000000000824dfbd8000000000041806bfc94000000000000041c91f80000000000009b7607800000000000202fb0f300000000000227a63e20000000000040791c5c00100000001031aefb800000000000088f880000000000042713cd8000000000000164fd8040000040412505cc00000000000361e7700000000002ed5a6200000000001642e0e1000000052e577be980000000024d43f80041088181623c8800000001043acb28000000049842d5800000000024181500000000267f912000000040556a6600001000d7a043800000002675e980000ccee13f420000001042d12800004451fb0cfc000002035cfe7000031f646f3400000411a06da000012d9d26c0000002a8fd1400814789a90800000571cb580440a80f822000000339b90031e2913dc000001053fc10001d177b8000005c5e8cc6c3f76f80000597368419a6f4ec0000460f831fdb17d000001ca9e400eb050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              if m < 163 then
                0x6015d8b73341f34164f7a66e6ffba8291889b9101805762dccd07cd0593de99b9bfeea0a46226e440c00bb1ea0bc40bc6e7139cf3ebb8e7cd1364118000aa0081c324c3065896afd7dba0c3d60a70ab318038a17c863b86e534627d8cdab2a7c071f96200095fa14743c744ddca893d60e1831194f2254500d9077ea3faa3ba8afd16976ba843e79fc289a0009f22b291329ee31b2aa80820ccac905634b46367ee0d4b1b897b23898a2c328e89196c4f10019144ad99ed98a001f1fbdf63c6ce35fd558440d9200a77de7710c7e0973e34ea497bc9f15b403b64e04df04c89e0b577c413d9645762aac908a790414299480bb50f80050196e5144a71a666fe1348ff4898074cbb797044facf4f636e031ced3447b446bd6a1df6e6899fda0e48dfbc00000964e564e4f7eeea69f98169d98450dec50401d7ae9ec22cc1c81460994766bb95f541818034fcb4fde66782d524bb3a1ea3f7bed800011b0e9b0f257eb0568116f4b5eac243680001505f505f3fbd862d0d53095031de00b005066869e868316226055f8b98654d5b74e00643a3a3a386272f8af9df0ee4cf814bd40031eeddeedc3dc9b05bb5b19a08f72e54400098181818186f7d19ee44ef36c8f779a05402c3a3c3a81885a2960dc3cf0d380d6799904848484ff3a31465447325e7577ffe80d9959595917925d6d7e07e54941ef7a740396969696e49ce67e2733beb0dc4d78d10a19999998834a3d45a0e9ba70ec0896066cccccccd7659b3aa0edd61a606917d231ffffffff6f191d0491eef3e5ba49611000000000003460c1a4be604a970596fc0015b8b7335c8713cd3832ed2c2e054d80000000001e9dbe482beeeb91173c2e80000000001f1164a9ed8c0b428cd21ac0000000001c1967759feb73bbaf54ae00000000001253c5bb41009c88a39eda0000000006a8299daf0044b73c54afc0000000001d79f5bda177d2998cb3b60000000009eccaffb0deb4bc33c27f800000000374e5e84c92666fca20d2600000000192c8a49dbabb9d932c4b0800000001c11dc1131fdd5b60c7d7a8000000007ab8b2373df4951d26e57000000004f18039b749c5f7a08b68400000003e8452c3b5e0db259442bd0000000710b9964d2c64f232e8e31000000093ff70af8120d4ca3a01426000002b7428533f185ffa733316000000084ffe617a9aecb900970b400000078dc79cdb937abb2278e08000000b0ff4b462c443ce20e5950000006e73fe755a0e60f0d1e776000004ba76e71c200bef582c9860000061c06c0466cb858b2132bc0000099b89899ee34e227af849400000c7588e49c58b4219d7de200000c8bac065a78d5e557bb66800006940a8a8eea2f375fef704000355d8205a07fc892eab7820000e325dacf6154d3a4e1aed20005f879e623a5ecd48b3b8670003ed49ce75b27b4acc98444000000000000000000000759e6015d8a07015d8a06015cf05800000000800000048704992000000000800000084ad565a0000000010000000f0ec2d97800000004000001fec79a48c00000000000000023bd836800000000000000308964e350000000400000007f780e3e0000000000005475969649800000080000199fbcfb4b40000000000000735cf861c0000000000000c5d89c8d0000000000005187db862800000000000073beb7eeb000000000000383f095530000000000000d97e49760000100060758b4a01cc8000000000001f97e570800000000000011b6165c000000000000e72ead480000000001e0abb239e000000000014440a139000000000039110dec30000000000002cc120c001000006072a61de6800000000001348b740000000000a3378dce8000000000e2db538d0040000041282adcc8000000001537e58fb000000000bc17030b0000000009971be426015b8b5aed0a0b40000000047ff7fd3400000008db6a880c0000000ee9e26d30000001fe2f8920400000000786ceee000000328b75f1f00000007f4cd51a0000327157df230000199fa5bb30400000db6276b600000035f9ee710000483d671d1e000065b6d9f70000030500fe840000096dda9546035d98549538018034784af000011b764784000150efacd805066e8ed7e00643e804e20031e8c1eb30009881a05e3412cfd602999044c3fdc0d993019840395c34d410e17abca266c934b1f31fc12b5a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                0x147f01052bc529139880910ddadc0c1e235790000147f01052bc529139880910ddadc0c1e235790500d29244c77e4756deab5d49898a4095261269e1803c5ae9e56c657e4f5d7d4dc812c3351dded640007114f7791dc908cd757df3c9e9f695d85d1f68004036b78cea8cf61286516a096e3d03da10cc480187b18eb068b004802561daf9dcd670bc0161c0060e11635f035ed27e52d441036264227709df004704ef0f51e36be18394271a57c825b8890a1000147581f2c1f345ef1ddf1a25792d3988def40182f2850d5d0de3c039acbc4286015d535771801862952c5d2ca02d81ae98cc23fcb517b8074100dbde478d462a8f4c088084c2c5343caf4f800156c6107610005c1fc2bbc52a4a152f2ee408a7cb7cbdfcb7072e826b3ab250d4fc469392000007c775c777c59662ebc7513cb0c65a1fc0002475235189ba648e6eb57a2d30e1b721e4000001085d085a57bfca22348e73ba54e0828100197072f072f4c7b5517d49a5577b6d52198181da45da440514131ee37d01560954a1a000814f990f9953189797c59f4cb5c19593340000000000010a53e4a23c5618cb12c42fb804e44a864a80d2358cf7aaf5bb05e75e1c40006d4b2d4b2d7c16f8b4782a24bc08d41000433cd4d4d5a28ca09f5c9fbe1bf98239400015555555401683eefa18a031e3083fda118282828281142e31f5a9e7f68993a0859818606060652394598cc6ddfcfde6c7238101f0f0f0f08deddf39dc5604766dbd48000000000006e24086bc1f30522253d9f388a666666662dae68a2ad31d4f0cbf8d1e0000000000060e3f108acced72253ffcb000147f01053c55106393ee0b9065d7af000000000004f8753a8b920c8e252808000000000000837248e11ba875bbfa3b2800000000014a1bfed8aae5bd407adc700000000000c46fca83d80f9da1ab0eb8000000000117cf4f9db988a9d8e61e980000000007165876eaaa05112daede20000000006426e78e54ddddad2d7a4e0000000003b963471cd43de7c310e730000000002c91a96286b6328ae028e6000000001311592eaab4fd9a834e5f00000000046f48712e15f5a1084eaf80000000119b1080bec42a9b63050ec00000001ca349aa8dffc173c3e7dd000000004edb92974e533b7648ff5600000002835c9493a9be80c6c7a5a00000005e15ffdb9872cd73ee24ac000000075e383cebb879d15a92b18000000173605dc5117ae8903373c0000001dd2d9465635228e09ec6300000017c7832d3c845aba4c0e5c40000012c387f0e26f6ffbc93abd80000046ba921f9e2a73aee5c5c40000051df9c18da7e71d9a23f4e0000019a35206e0b3bcd39eea750000044cbd54e14b88576a04e0400001279e6dede3a789e58ee4980000b0923488bf9882a436e7d00000c0241ba2176c5dc1acf23800015e2422e27aad3308e37d180008704a7945a393807278310000000000000000002000369b000147f0400147f038073857c00000000000000000406cd636000000001000000140dbb55a0000000000000001f9e64327800000000000000168780a06400000001000000001f91ebe800000004000000ca210cef00000000200000065a042dab0000000000000207420cef8000000000000000400ff5f2000000000000101285795900000000000019f5529d17c00000080000004b52f5a0c00000000000001108d3478000000000004c1266f2ba000000000000078f210eb0000000000030a1b553e400000000000001716287e00001000000193717b53800000000000131b2a3e4000080000000e81f9bd4000000000001100403f800000000008ced2a0f800000000006663e0c9200020000000b6f61e9d000000000000749942a001000000011b98b498000000001e63dde6a4008000001454b6ff2c000000000100078140040000044fc6ce48e0000000007ebab651000147f3335d5a3cf000000000173926f000000000c3865a9700000001fae4561b8000000166b5d5e94000000010e70a758000000cacf4d9d400000065c44fa8b0000020616ac81d0000000004d118c0000101286bc3c0000181d5b0a050000010348d652400000016ee2380000481f156492000007c5f69cd000301b93aabd0000010f0334a00018710190700181db98f6680081cee577700000012c392004e44eede080006d1af2da00413d4ee2500015119e82119290fb7398186b69568109fcf2b9c00015e25488e6e1625c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
          else
            if m < 167 then
              0x19fec1c307630f1cfd7776fc056fb514dd349fd4e067fb070c1d8c3c73f5dddbf015bed45374d27f53833fd013e19e3191cd4065578321b692a3647c225c03fe1c1e965af5a41c761fcd3fd60edc0527595981ff6b7e6711588ec0b3c173ccf994cf6fe1faff2000179d7a7baa846274c246cd1456c5630af0fa58c067339f5a2525ced52569448849b6b2b24d3a4400209a1c4c76b3cdb8c7e79297d24612c920f3e19e92403080d087ce0333626b59607f63b6740b800a9aca5276ad8b021dc0f905c829b84e18b93e00f7a3ec045efbb59194f935464bdba0c48283e00cb8a16307dce44cc81fa6f82b09b1fc3e0a1606788646deb327af27222e0cf4b7d68999814403ade35f5240aeac41cc215999b6247aa6a842c1c73a51a1ae5f9e5b04fee0f9c0a95d324a778000006789f87649c553a75dc52531211de6f01818191b7a33730af44a3256ea9a5c280a0d60000398bb8b447100c27d63946a357726de86600027e3d92c26e5feb3a78b07c40bcd60c6c70004a4f3b70c513d41a55acfc9a1ae19b939c0079c7f1880e1ae32978181dc469645a5bc1000d12500a50330ceb2733fd7571634853c6400421ae25ae367ca28cb10312b39d1c97a08002fbd4dbd4ed2091db469c11383e5a09e0199ee5edf412045bf1a326013d5c08cfc720019af23ef23edee14d842e390174abfa27102f7a25da25f6db609aa8e3e03137a1b7320335d1d1d1d5cae4c5479d6dc729c712f4e79814d4d4d54aa3b310881bbbbce22980e03ae6666666304650883ca547bc28f7c450dc6222222243856c8ecfba841dc230c670000000000004f20555b1fac6d3bb3227e000127c307638ecac4cbaf931f4bd924ce00000000000aee12dfe10f8a1e8b31ac80000000000056d18efa81510da3c1b17a00000000000a69f587a3874c609cbcb4200000000005e7803bac73c69c26c571680000000002ec8531de7ed6ce32abcbec00000000016480881e0a9088cbd060b800000000063228ae3638cabef37ec7d8000000001bd090d06eaa206f78f9d6e000000000fc6af0de38f21ccad923aa00000000074de095dc120cdfa99cf2f0000000012257cc80716dd32813bf3e000000001518f77631b7cbf85a51e90000000015fc096e1c87a745e129f7000000002c3ed55dc5b5ec111a4b92c0000000207612bc5511e5306d018399ffffff90372f85147dc21b00d0ec00000003747f7b1388fad6062b307000000083e5d677223e85ae4df4640000000d6ae6aad764ab862dec1dc0000004544f1a8d0b3f20615a7ec00000029d7baf9a1507eb52efb368000003fb63c786ce5fca5df800480000026ea58ac9abfb61af398c58000005d4ed1987d5c8b56c9231a00000a2ceeade6f6deb3a6ec3d40000073295a88b9f08b68afb2cb000009c2334fabf592620cecf8200000653111e36535a80a5c686800008c016a53ab7a4ea1bf492c0000ba345e7408fe5b9028baa400000000000000000000321bb99fec1c231fec1c231bec774f40000000000000001bffea3e4900000000000000005fea85aae0000000000000000abd04bff0000000001000007e1483fa378000000008000006974ae5e0800000000000000f8860e77c0000000000000000ef8a89fc8000000040001987fa561ed200000000000003363241d30000000000000002a66a21ac000000000000039b11dce720000000000007840fbc5e5000000080000006b9f41da4000000000000ee426d21540000000000002023a753c0000000019e73f7860f7f80000000000039814b06450000000000027f7679e4b0000040000008f7ce934400000000007fd0c114dc0000080000055155f80e80000800000cb49c2128c00000000002202f5fdd8000000019f9ee6c4a3c00020000013234e75240002000000a3a1b1be60004000000260f8edc00000000000057e0f4c8008000003daaa1d9d80080000032fa5eedf400000000211df366899fed83ce85897654a0000000227fa4144d000000022282890aa000000002090524c40000007fd18030c3000000068678b6764000000f842ff28900000000ef73b12c800001e68f35a87c0000033625f37510000028a4db5a600000006f0442744000007cdc83574000003bbc05826400001d060c54180000067a98e7f99ff27c4353d5e000398b8ff30100027e35ac98e0004a0fedde360079c7b4ccba000d1a79ddf4c004299193910002fbf2318400611a4f5cc00198f81218902f5a56f3520331d813e6c79814b1e3f03a66ea6774dce298163c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              if m < 169 then
                0x1031ddb3060306139d61f85d54c835f227e99800001031ddb3060306139d61f85d54c835f227e9980cff4d47defb7be4888f2f7b03dd708907639a4dac0000459ebe409240ad3c9b39728947ef596ec2e5831fd9ea42f35040ae54aa7b96c69913b4ee84d9400000185460cc78ccef9a93082ff3502b9c6d651da50089e0d1c95036ddd18802d2adafd8408159a0898019722085cf05cf007d84f6f1a522ae3c181b50003a223a721a36e1acaeeb754be27ceeba07b2e40001292e840384102428386f0d4c3602dd3654c8019d4a1574848b50a318e5a851548f34b5bed180003e3c78557854961ee04b48f778a80a0eea3e0098977b191826edba1a227c8074fcc9a0535970005145746a746e96238fe8568bdec20caa6aea0584e794913b6ac46a10d3f912949c2368e7c9000000183500351f929053542cba144fa2ca9ec00008116728337165ae5c2961402f09d678148000000468f468f3c296e4860a2ae5472d2e290000482a5055afb114838817e11219c8e2cf76000001afafafaf591849b98ba46eb91043c9800011c057cfa842119893592e4afc3b973b950000009c9c9c9d39f77cfa385a488babd45221053784b284b4d3d00e355439d6896e92e6c1800161f9e1f82086bc03654ca9ba372a812c0006683def3cb298ffd19f8c3799739e7efc0001363636368211ecb12769fb60b76657e80405ff99ff9d93d274d0d9731e8a5babdac0003fffffffeaef57e42f4f30e685da5b83016755555557a067e9f4eaca2d65250dba2000555555554c93d4406eeb84a2461df65c45816969697cc45cfcb81e8ac1848468d7000000000000159e2e16e3c7f31159199040001031ddb3073055e678ebbe0bd977ec000000000000116b1bbb6dd8ab35f56b6b0000000000002bfb13c2cdb1753c01430c0000000000003b68ba6b342a748ea71080000000000026bb9216186b94b33c2fc9000000000000c67896d0e1b7ee8ccea7a000000000058347fe0ae7826c7de4aa100000000001d7f2570953fecf5da41034000000000134dd5384aea10017df2ef4000000000192c64de6ed97780c2e948800000000003b8a204127fa89038234000000000033110f54debab5093937640000000003fd1bbd7dcfa3261fd0df600000000072d182e1212dccf547d21400000000365342ffe2f59ed9fb4bc2800000001efeca75c07fbd433c840b800000003fa60c07622ecc849d9776c0000000075743db8b38466958494f0000000045ca6ff3a6ea0556adfd82000000036d29df19af9744f9c354a0000000bba250f80e5c3b0b64d0db0000000513deb6cb9919eb714cd0e00000068a2d52efa3f93386b89a50000000881bb5061b45f408064dbc00000302e53fc0060288340c3b1c0000008e6732b9d13a0d312bff2000000dc396dc4a2376fa4e88ab80000019f26a87162c150cdb2f760000044a0be86e6726a6667e6ce000000b2c3c9b7f16a20a2abb1800000a44fdafd436bfc817875200000000000000000008109cb2c0001031c8081031c80811b59e400000000010000000100e22fb00000000000000000cb055735e0000000000000000002c110c3000000000000000308cd5db0b0000000000000000158091c3e00000000000000455f96337580000000080000198902091a0000000008000002dd1e4ec8c000000010000000119d06f480000000400000196c4b8e6600000000000000021eca12500000000000003d188a586c000000000000000630338180000000000005580ed88e30000000000000039236742c000000800001a987b38298000000000000052b3c76400000000000046bc7b88880000000000000102a6a4400000000000124c60b3b200000000000010f5555ca000010000056455ec4ce00000000001999cc241bc000080000008825f49b40000000000017ee836a800040000056b0788d9c00000000000097da3230002000003a06ca92b20000000000161ad810400000000135127ec79800000000039c8e4dd00001031d2809fe941800000000045540bc0800000004a4c3ef30000000000030830e33000000022c42bba7b00000000016979914000000460f03f7b38000001981669b1d00000002c40ba699c000000016213a5a8000001966b0f40a0000000230f720e000001b19c0c4fd0000000253ab488000016a795ab640000180033e6f00000183908de4d400000046fa33a8000482a159f36000001acc287b00011c0ec6de1000000998f432005368238af9800016171fa540006eb3f0b48000136b850480401f25a62c0003fe60da00165511f5c9000555e797a4581632dd1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                0x68f993dc68e12cb8b10655d95355b79a61b9d526581a3e64f71a384b2e2c41957654d56de6986e7549960d1f3af5fcdf7aa448380a729b53738e6a8e46fd090039a51c945df3546c27741356be31f928dd0b5d6b10bebceec216b960c796969fe524c7d2d1aa7cac1266c951ac47ce32fde71a198bd2eae879a40c2ee9131cef3b2e74b6878ad774b1094c7cbb1a05de137f00029a7815cfdba9e3562ed4e3005d0ccff58e9720ef921183c7092291346c3052de42524aa2e82da0007d9e5c27041412c68429a322ea1df9d0a11740005f961f755e8674a56ff1c98618649ba7e8272800a47670442a224fb8ea57ad8f543b0b9c487b6180c0216631bad74c5e04f7ef17fe3eb31d4a46400f1db92b9cb8adc8784d167409affe2f781b9e00dbba07fa54c955788deb0612661d23b60fc9e000007c01bd27dac32411fe8ef7ba296d01e84668786f7ae525a1cf4bcd2900c8c7fcd03aa9bd00085d3cbd578e6ee1d8818bf1305057468b2a0008ed05e7ded4e4a752fcd4384e6dceb2cfca8000361d3d5b5b7f0d5495d64c5143a4713756005d85261318757c3fd8962c8c84d9cdf2ba280010eaac3060f13af61434bf36e0cacf0828f003a5564aca86f019521cffea2542ba356a610008d890b490b24828e1a084eb761c89dfde06eebd4819e78330a4582fe3171013777b63c80535946b946a434152b9bf4d3d05b69f6fdc0546ab89ab88b422fbfaba10dfab93198b040ccdb7b7b7b2e4bbf857e01146820a13181988a6542a5429367309354d11a85b132ac7c063d27272726f18efb239115b5988863ee401244848484badb79710d623c1f81f6fd2100000000000008e969bd556391da2ba08d2000062bc68e14adfbc53775c6d3ac67d000000000000001c26e5f86bf4cee790edc04000000000006acee6ba019e10ce899309000000000000a8770a126cae48ad3a9ea1800000000001787223afdc77644d1886ea000000000005c592d901861c8a43a83e3000000000008a196664075c10fe68bf9e00000000001fa7eb24cbb270a4b740d04000000000020c71d3128994cf7eb75a4800000000037ded5a1325dc877824ce4800000000066bd5bf0726ddbb402fa920000000000dc554dcf5dc198ef0f60e48000000003a459b9acc7f0e9716f810e000000000141990d7f774782aae092b00000000055c02a01359e13ccc2a8e500000000133d6754f9362eabefbab3a68f99999ad648e376ef2e8a90520a78000000055a5223930a2d44ec65f50c000000003702a2925b17b2b3606dbc0000000308a866875e39e7249c6708000000196fe04db7d77f52cf66e960000001c5172088699d4cd50d0bd00000000e085bae738f197752307350000000268d70171b57c14fabf7a600000078e782ad02881c90c666308000007e2098eb6c80dd238d207a40000069b75f7bfd99a64cc86f42800000db48fd464b00a7835a9c6d000000fb8c57cfe6d0967dc36f6e00000a19dc4797dcdd77a8741890000046231d502b413bb8ea3c97000000000000000000042609f7868f993dc78e993dc78f9fc84e800000000000800005d1b5105f00000000000080000e08006e9278000000000100000292b98f06b8000000000000003b982db29420000000002000004fe6d2724200000000020000028043618c2000000000000000a7294f54ce0000000000006ef08111e101800000000000005ce35922ba80000000000000f8bd9a065140000000100000270753bc580000000040001971ab8b728600000002000013ae37501610000000000000ae556c63bb000000040000075f2459de8000000006891798ecfe2a80000000000005b8ff2a824800000080000ec809ef26d40000000000030d1d18bfe80000040001dac78fcc85e000000000010b20b3c6d700000000003a28a511488000004000008d6564517c000000006e9c7fafc45100000800005bf78630654000000000417167e3824000100000d5db3f95c20000400018a90d08a05800000000127655b3cfb000000000b936e755bb0000000004b8217405268f9fb25975af8744380000000068c43fd0d800000000c028f65168000000019e9f9f17000000002a44a9715da000000036f0d0a9d200000002eb79014fc0000000998cf37ede00000081223af00c0000005cfd0d66e7c0000041bcf45f30000000c294a52e22000000fad41e69680000136617206e400000a80620ea16000007c408ef01468f963acfe064880001574a0baed40006989602afe4000c6edfd218580027a987a06be0010eab0610440009665997f160008dc92dc53a00124d608eb480535138999c80546ad12db300cccba03358008a25b93172063d2d3ef8001244c2a782000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
      else
        if m < 183 then
          if m < 177 then
            if m < 173 then
              0x404b2614f4b734a7c9e412b57c84866da5a65fd4000404b2614f4b734a7c9e412b57c84866da5a65fd45402bc4763f9ff2b51924d1f6f2f0035628ae408d69819911c703c75adee37ef9046ac3d550ccc312b9dc100959c1a3917cb8cbe5c3192636ae7899f955851800011a0c5444d444d43815ca60648aa9bdf09511788aa0b8dc97cfd29b28cd4adaedb2d42ad8d9e85d600678f9e2c6224041efe9cc296bbc7d08c342d8730005944938b8d92211efbf72f0918f67d0a46e55100015e5d5da229a2e9e6e16ec0cb8c54f552f142800034e333d8ac8d8cba34fd16ca92e58e64979328002396dae9278f53bb51840293024cc87f2d110c0066c9d3a305a57dc09a52be174fb5eab444ec9c004024e5e81ee80c0268fa9b6cc9b7fdf8bc715001af66a07c15294f4477430e4c6e16888cf5fc6000006d6387e5e011c223035be7209d9c70aede000079dd5e5ce608f195b9181a04e05ab9d7b190000000577217739467ab9aaec51805664357e2001155286f553a86e53b26806d2153eeacfa990001864bf5659340f96f34a886b43ebbb09f9b40093b354c022a36ded50edf3ff469eaae2dbdc000144085d085c33dc00735c4e043ee6e6f91004e562f6b65c023efafe7b82274e8a2ca7f0e0060dc653603401e42e103e5c357034c8bd9f0013497c16cc0cf2cc98d6dbaf8846e2f2edb00000bce9bce88a632ad888d57e2a3fd0873400f7af57a757247ccfabeb324d373cfd36228065a535353544f60ae0349f3474878f833dc070644a4a4a62103e58ecdadf9eb8167623800406666666698e2d96975a251ad3a624c500fc83838383b7a515e3d41774895fddfefa00000000000015427a2be38528684b69c55000004b6614f4153bdb951ed0bb44dd45cf0000000000001578a240205c7bf98f40bd60000000000006a8327f0782f97bc7073cf800000000000241da99810d4bf0fc6e46a8000000000004e5892857c1748789f9613800000000000541905371190c1faddc1b4000000000002fd2bd0a60d6c1c175183be00000000001ccfcf88819b93e3f038d5d00000000001158d619056b838d149039500000000001fa79e9855dcf7ed9128b2c0000000000de824372400e436d8cde23000000000027dfddcdf43a0ee60c047340000000002e3474c96e819e5f7c1587000000000049ce076a843ca08ad73f9f8000000002c39f0fcc772666369c4918000000000a979384b1631689161490c000400001110e8bb8c92d19532f1f500000000010b94f024c11777741a56ce000000000acfce3784ac1f87bb9aa0800000001c16a88f3d4a71f214ca568000000069115955399f904912c19f800000004b212ef30a9882b8dafa81800000011bc32bb43f9968f42f2310000000121dca6ddb641cec53a3ea50000001415e2f0ae218dbe540d31e0000001473022fe1f6467f9b94f0c00000094026395f06ff16bab8f6d80000069d9b23af26d1c7d8d837780000068e73734816847d29b0eeec0000018da917b3adb377138864c000000afbf0177dada8b5392f9b6000000000000000000022edeae2000404b2604604b21839c48d8bb000000000004000000600b7a18a000000000000000145018dff5f8000000000080001864fe6680f40000000000800013a53a4eaf4800000000000000004a7efc46d8000000000400006a261e52400000000000000000704f346e3a00000000000000188b66ae80f000000000400000142111dc3e00000000100000e5509b173080000000080001860212f061400000000000013e8416670b40000000000000118fb2fdea00000000000004a7d03fd50400000000000001e39335c8a000000000004715d12de757000000000000003a62f99b60000001000014b40dc0c190000000000018421418f9c800000000001327b4d925d4000000000001087aa88a080000000000e046261706a000000000060defc4fec900000200001522857b3c800000000000001dbb14640000100000fdec74c0d0800000000064d93ced2f40000000007b4222a0b4000010000005244eac63800000000298ef69bb7c00000000077d7db0cc8000404b66c905ccc27800000000005a9e8302e000000000fd6d08465800000000272814737400000000963e20d5cc0000000144202487f000000002b6b5536fe000000019a58cd8080000001f720ed2f1a0000000147956c1c2000000e59a60143380000067c30b2b5b8000007210a01251800000101d2e3330800002c89e0214da000006b0328fd6b00040b18faf9db00000000567983d20000147924da8900007fb2108b318000525c4c7b34c0001440cef1b480029ae2bc67000006ba114dd0000174b680333d00000bdae8cd800f7bfc3a5d10065a55cece9c0706422ad074004167ebce200fc832c3c8c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              if m < 175 then
                0x1e9d2932f51e1c7b35efc0a12da0549a902901dac0007a74a4cbd47871ecd7bf0284b681526a40a4076b0003d1a70e3351d3d3762f8f239ea7b7b861a7c0e531803369906870aa8b43d4b73016bc13498d9b58fe6fe47980a91748373ce9893eec1d2da3875640686b2ef803a8fb3e44af92a23471e3e732b351c8a28cafc44c4dc56bfd4bc73e83033d2e3f301c827eb6cbaaea95c000e84efbefb886d797f4c8833e7b358249ccfc5280165d160f3e6ecfd789363e5a848e57985e4e46de0132142d9163015f3e33cfcc7bbe18a895bdc041e020130a7dc50e45f1ea602bf39f2c988c53a4cff103fe3dbb48e0ad453cbb9ca472790222e4f6e88e81ff16e0d2df562ba69f52e2b1ee2309232e29c1a8002fb2e849f6939f2ab60a7208fdd6eaed13aff0c05dac98fdb8be6ad40e59e404ef696c2d039b1800003eed99970f1dd610d664722725ed49a41ae81e9aedad38e3c611c5f4fef0242666fcaaa2118000297e7e60a25cc7ae8c2eee97ad4d7818f8d20000413396b8664064f46596c98c1077856b8a200077f852ef774cb2471bce460a7f813acb0b040001c7f01470a1632b2033afe39c054fe69acf000eb8e995869a885c1bc8d9777e57bf311e30800b53e24a24dc5794f4894ca009008d1dfba6400198e3b70cb866cd8bdf08aed8ff40a4fb0e01eeb217ffaf53b075c1460b064f975a610eae0126398fccbcebcb63938a8e0a0423826a4500223f4e892e8bc9d482ca973690a07af9ea9b03bce0605f9fc547d6c0b695262b9b3b4bec81e702295756b4f7cba10e47bc02415016be68017aea596a5ef9997f3abf4ffe9d5176b4b8c7803f407f4355399680e1419e237b5461400000000000000c47db08b7b3c9f0fe19c9c800001a82f51e1578385cf7aa27fbf469b56000000000000078361e2b48b2cb350031d8000000000000011b1ef5ad8491a2dd1078500000000000008086f3b92cc8eede7fbc8200000000000079b2cd60cf1aa68c3f993000000000000030b6455616c34b6203f599c000000000004644613abd3223b3e0317f400000000001e2247c7e939890d82970fa000000000006877513ff9709820f6b22ec000000000014582f1edd6c49ab11595b100000000002f318c1308aeb58bd37de1f00000000007b7b083b4357cec22d786ee0000000001ea4f1d3efeb67bfb834fde800000000001479457d21459ddd291a68000000000ed9903c38be6d8c47e1e6d800000000134b3e41aeab5ca45bf31cd01e9d2d2d579268fb83ef057736ef1e0000000000777d5f96cfd8df49fc7d5e00000000269d3f6efb4c514710d4378000000002f18c982847fce354242e3a0000000053faca18b5c85d45b89fd6800000005defd39c946ffe5971dcc24000000097b70f3fca055f27d93b2a400000007bc87439d4c96d0c791e90800000005aab2b1a202f03433d891800000002a3fd2df408a8f86c37a670000002982b40f26e5fef5681d6390000007eb98c5ad48d723dbc5e2b4000001e581e26b7e067817467e6a800000018ea2e1ff9ff26340e84d8000005bf1ee09c2b8947faca2504000000000000000000015391b8201e9d2932f4192932f41857b3ee00000000000020000932089179f60000000000000002409eb983a8000000000000000037b7594566ce0000000000000007d0224e643f8000000000000006ff3d1347280000000000080001a9d06cfd67c000000000000003ae1751af0e80000000004001f09a383a25720000000002000016f9c9acc380000000002000002bb8b53510000000000000005dd0895673800000000100019a56abd9a2900000000000006c0b62eedfa4000000000000dced687c494c000000000000261c9b896308000000001e83bf888826304000000020000937c79ad01d00000000000243793c40acb00000004000356a1c445de40000001000018d15c588a4000000080006baac68b6a70000000800035869711da5400000100001877d9b5ee20000004001ee40a559ae8c000002000127f3d31928f000002000221c9439fa910000000003bde0d8a83f6000010001e597635b65c000000000032fdc98bdec00000000c27c1b33a04c0000000018241faf50881e9d37afbb1a4bd393000000000062a916964100000000011bee846fc000000002e77e5d9a2a000000001453745a088000000002cd05af23400000003ce4e46a7580000000528229411e80000000e09c8e91240000001320644d518000000219db4348a10000006c8a149d882000001fed51bc1ab800000370df43d944000002d12841b7e8000019c5adf43f481e9d4c4421f361a000009b77f2fede00000e83ff977f8000038c646abb5000003e19be722480002e775ef91a400018a196db72400168033c34f580076085763f46001508be5d4ec0023f6c11272d00431fe11a636018fcc8f15568017aea4182b407803affa7e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                0x415423557b1169453d5faa85c92143fc81b595561000415423557b1169453d5faa85c92143fc81b59556100f8d68d62a949d9bf44e3a5ca067759cbaec58483b20003fe5342825a6fa59cf69380f02b7c08bfd40ebbf0156b3bd8d9ed0c2a55bb928f22b90e704586b492f4000554e6ba01157aeb13b3740207661e44f78e40eb055917e2a0bc4eaf72ace82b24d44b1ef823e1ea1e58000005c7b0a090df6f02835601c8ffda0b94113f18cc6c3f7ba3b8b5518aced4bf83d4b45c0ffa5cb958000058771e2dced230671dce5ba1af2782406a67d8459a6fdb6f04cbf416df5134e5f626887be3700480000440d6990d86f3193d369ac89e9fa03f5f08e731fdb14942b170094ee02acb55225ae14fc2e688e000018ae67f2040d6635eafb38b15ecfc76f4c63a500ef304133e3706d189685550d2b9fbb83e041d180000263402ebfd2cb07db5f1c8aa8354d2ef0f40040c550c5be46e9c72dca5a440a84034ed8639c000104073920c6dfd3f33964262ccf0c302df558004494159ea291e5e318c468f5104afd9fe8a3c000000ff71668e9d566fa24d4c6c3374e6366ab0033c8be29f9ae76cef77d0c44a7c2649a7368d0000148d4414115f04df2fe06bf4ab81ecc028e0000c72eb3d7dbae7a581a708da54dca8c07d0000024e97a197a18c992a318e740ac7742f45bc0c6e0489e0d6616547a7e2f699247df600ec7800053b60f960f88589612d8b96a9bc385e93a841ea3c6209fbdc38d8812b520961d05ac96ac0003bb7d7d7d77a529fbf3396e2601198fe9931daad296c169da54f2456e6e71014ed5a91300054c2828283e0ada383215e086e1ec09c7641a9ebc20bc3f0f63afcc18614439406003f8000000018001803124028122240eda62da2c00000137557b1482daef6425f3306b41dd7c00000000000005201a856ebbf39a748c61180000000000007801b7847745f61d1aafee80000000000000629e87b2befb0941e841340000000000003961cea359e3e6baf21114a0000000000000ade7a6e6158d29ab6f5e60000000000000ceb04af89e5aec81a860da0000000000002295628e44da9a9b99467bc00000000000a1c01ea6134c2dc9c2d6360000000000001658b6bdd4a8dbe2ea4b090000000000051792f7736e44f81c1a4db6000000000006b7f15f1ef464f98f3b9800000000000264fcc85d7f90ba7d438cc00000000000085e28d8324e016dfa8372e0000000001095e2e1254998bc7b89fbe00000000000c66e8f4d7365c05cf0e224004155555600bc41f90e52fada628cdc0000000004b3f6052e0907e4713850400000000003f03eba28139ab24bbd3840000000003fac82ba8742afcb62cc8f000000001e289c9ebe2a6ccf3995714000000000166ade91bb8fa1b4a58348000000006edfb06b59c8e07d5dc675000000000c2f3972a63b9a0bfded5980000000864eb3fd88a9739fca643b8000000070ad82f12d9e6d5929fc64000000003d1d15a405c74d3e34d4220000000398177d73213ef93c930d60000003f85993db56a08a3ecadf1d00000002020cb04179705e150b532000001b7ecc8df55557b7f61ca110000000000000000000019af13794004154235551d4235551f35210c8000000000001000000272621ef400000000000000044488f7e2063c000000000002000000bb614eef70000000000020031c81779eef10000000000000000010dcc07a0520000000000100000d61ae79fb3000000000000000026ee8ecb218000000000080008e5e40413414000000000100000459aea22d8800000000000000c5eeb9877240000000002000003f12bc46c3000000000200003bcda95b10d0000000004000010d53347c5800000000000042cc4d8c075e00000000080018287f17f78000000000000411ba28c4b032c000000000000056af0de65f8000000000040eee489d5820000000000000028a3f73e40000000000031c4c8a7cbdf000000004000001de932cee20000000000108936c787c80000000000002e0e49808d0000000800c6790d78e1124000001000004777d7a39200000040045a4e9b67ecbc00000200000396502fa6b0000000031fc30cfc2146000004000002499eb19b00000100051cf20a48b56000000001804a6609e084004154620a2d772949d000000000015182cd73b80000000038e0864d86e0000000002c9260cbc2000000002b59563dde5000000001680dfed180000000007ce1f78dcf0000000000606a29e5c00000002fa22277fd0000000003f574d72080000005709c980f78000000018a41edb650000000efe2b90e08000000173c8e241b6000001cc09943ed5000000160c3ea51a400415e0583d6a270000001023896300800003add33da97c000000ff729c4960000295fd601185000014894572b9e0000c72edd187b000024e976366ac00027c79f0205c00053a67f3bf500073a1f80439e0003b97ee5682002552e927b340005482a2a33801a9fa75b6d98000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
          else
            if m < 179 then
              0x173d36d04db2371116dc88df57f00b4047d7034cfd0005cf4db4136c8dc445b72237d5fc02d011f5c0d33f4002c78c9279676a6da4652fb8539236629876b40d3b600ccceae30b7d9e69786561e11cd270f0cb26cad51df00da034008cd1f37c4ec69f60a5497c413f42b436cf4065913cca701af5a1953f503ebe016f0acfbb4865820115a4d1d672d15676be93b7b46d99d795ed6c55057000988146c028a4ed68ba723517b7d48f9f6f1112103402a8f2f20fa0a5b0e1a9bfdd0315fac2bfe28864999044d4fdec06fcbf282081a10f3e3be0d2b31abc80d993a312a318a27c3a937ff15516bf4ce427103700395cc8d8c7453365f8958010ee13edfe00ff2a2310a163d952c5401f17791f1997d2832a1335f6c4be66c923c3a1fcd42d48db5469fd03c43453b1c2cb431fc1942510705f445d27bd4839903936a19fa4a0000009af02821ede2d9525e06c09edf0628fd33346113012095c130891ee10ca6b54df47b226defa30000421ce380eff5afc1d220538a0da04627dc0e800095ecc65657ff33b27639c7f5c8b6cf2e14688000f79bc2bdef02fc48b8c55690071d5ce1a6ae800fd1c3c71e3cc376abe44929e0099d79c9c1e20064203cb7fcffe36934fe911efc3086788ce990002bc3fbf917f2c74d3e291dd80cc4e1d26d100009f228d43b3323eab4d4e4409a07c2288ed286377ba1a4eee295d144b20919edd46e329395601915d3a24ea6df0ee05397f617036d9684d0980d920d109c09c801845dcca16f5d2f6f6dbddc03b64d5b37cdb7b5a0d52ae0b4dd203103b2288e7c0647bc5f0fba42b9db5504df4da79dda666fe76fdbc31142d193197a1175c9974a858e31cee3135fecb6f73ac72865f1e0ee45326e400000000000000551256c01f461990ea37776000000ac04bb428f54958459450622c0582b800000004800481c2b90b6a5fc48c4a663a800000000840084235ceadffd5cd74462207f40000000f000f06ab063fabe540b97526b3a8000001ff81ff534821f16369f9e201a834c000000000000663675bb524a64042475843000000330033114a07245ffc8f3df7098bc00000000000068e00bf2d0d30ebeb73360c00006666666729d609a51a121f77b15ba9800000000000f8966af414a21aadfc4ade400000000000d558d8f3303b845d671d460000000000036bec3497de79f6d5eb305900001818181ff102d836927d43163e223600000000000f40844b690005b19aad1bc00000000001166c7c08eaaa761c103d1c0000000000dcaf580b4f3d572ecbd48a60113d2b2b2c25843765ee4edc9f001ce8000000000e2bf811070a89d6c62659d8000000000b50fd3c3a2e4ee8ca3b9bb400000000323f04f6481b50c5b0b776f000000000d1a27546c4309f4f5e5f0ec0000000065afe0b7f4b558da103896c000000001a1e5523ebd2a48ee5aac130000000054a822a551f5f8f1e553fc260000001e13bb2c6761ac2ee58371c000000004d7a73f7caf8a1fa1eab30800000009e2232a1a0963414f647cec000000062e85b709e465a1d940594000000016633cfabe7e38d430ac6e000000009c242317e2283fd54679cb0000002e7fcc2ebc3a57bae8e017400000000000000000007389e74c8a0173d36d0469c36d1469e454d55d8000000000000800045ca53bd45100000000000000001011f43da5b7400000000000000019d5d4867e8e000000000000400e66db46b2f7e600000000000000706509301c92300000000000200095a2f25f6e55000000000000000a414fc31115a0000000000006752cd9b11f2f3800000000008001e2344e4438880000000000800021862a60ae3000000000000000ca233962aaa800000000040188a57818e8846000000000000030b18bea005800000000000001a5c167b1218000000000400096e8ef2b95c2000000000172a33b420054d08000000000004b3d67dc8fb94000000000009505a9aa7bf1800000000000e5fc29f57b7080000000001193c07b927a740000000200700149cf6bf3f00000000003b807e2ad95f8000000040009c3422283b520000000003035d8a288d44000000080190c282ae84ce0000000000797b3cffdb6f0000000000cb850285871f80000040094cf2c32d699a000000007286111ce4d36000000003b98ed034dc940000000000f3c83dd93d20173d21eb7825fd75a400000000049332bf55f010000000084e900754c9a40000000f26be608cbbe0000001ff002523f790a0000000056c46c48e310000003323a558f4310000000001122e17944000006667ea9cf2cbbe000000012cb4dfd8cd000000009baac39d56000000009d24761558000018170886ae4dee0000007dc812bbcf800000054443f4d4b5000000cbe33a5de6c0113d334b3f32d6d8000011b60659847400000d8abd7a0200000026ec46bff13000008baab6ce40e00001a04e81911b000061d1785a107000073ad011b04e60037fde0913230001157a20482e8000b544020e6240020dbcb83491800659bc8d2eac0032ba38c07d200311cc2e407500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              if m < 181 then
                0x546ffc1bebd755f88d3ff3f13439326db2d4f11c70000546ffc1bebd755f88d3ff3f13439326db2d4f11c70015fd2a74f8c3d2836cd9af0cc35c8d63470441d65ad007db8e48dddc4159c855d2a1f7a5613db4872270c5e007870cd8065a5dd8f9012ee9ae41de305fd984922108004066c7f2655f9b38960f9f83c6a4961e41f8b0e0200b2c7c8ccde6a577850250870ff6d6922647eb9a7a60006d1aa6a964e9d8ac666909b489a28b8e1621747700433d06b883a129f9fb1c5c6fac4d45b7e3588226100015118dff22d251e41b1b7d2f1d73b48a4c234f3c1182916b0f82511f531d4e1ff57d7720e3bd5e133218186a947a41b2e959546ef4f894d98a1f4a2c7c86c101fdb9a8377316dd1058812d777ef50f4b64238b000015e2bf171e91798a6168690e5ac1114528041808a6e59e162b4e55f206935f3039fef3dd05cf5af0000007dd0d5ff09a31161bd6ee3a08cb3efb46cad00057271d333803b0028b2dc0ea06eb80c233e4a80000050540695b5a0f83b0b2a0fb3011ac5e840a00000c74ba91f8eb1fe6fb65b392d1027ff78f40b8001e523189f41ee7e6411bbea132b886ed0f39b0001749e0ba87f6269242145721f50adb17b111c000011353bdecdb85599ca32246af009dcfb223680028b54186b66d06737164799a6d1937b4eb24e0060e117f79d45352915ad83b194c2d29dbd2c3004506e91a0939d45a53c176c1832533671da210001475819354c7c69738bd100b3726d97d62200192e2979972e4b57b582c5207ae24d060d30780187a8872c0124fd929dacb2f7a8964efc6ce8108dad51e81efdfa4306b3e3462ea31423d08c00156c76237624aa4baca4e12dc43a404cb3888e78363eaa58602c914643d76d5d062f37df80000000000000059b2a33e9daac826420eeea000000141bbecf631d71cfb8551a2026d6b6d000000000000006898e830ce65f2fcd026f6c00000001400141a0ff00d47fa623f5ccf05380000001f801f84b46661db528331516fbd7800000016801683112ba6e912d448c640d9d800000000000001e07dce8f8837092bce7158000000cc00cc36efc4a14559a858f31499e0000006600667a9d98e8d1105da379198380000000000001ed32e143305acd231acd740000000000000f315b2d7f88149a97e2cce000000000001e2d7f0dde3153de0c15560800000000001a2c7520beb3c9038b01e960000000000015d690e4a28730e173172920000000000009333e4933c8179c13554c90000000000022c77e0f3fda0de748261f400000000002ba26df78c2d9e6ffe85cfb000546eeeeaf0aef895b3e7c42558035e000000000009fef17d0861e57612c1f5000000000001cf1f0d50dc2933dc6d40080000000013a031adf346a24d379058b0000000001df9715bc9ef7a18619581640000000011fd7720957c0fb80d2fb010000000006d2a63c418ff6243756556000000000666978ff129e89b3653be6a0000000029296738a3ab1fa84929f13000000007778d97c226acd5db8e0fca00000001ba6db561c60991d1f98b1e80000000309c99560bdd8956102ebe800000007775e3f19b5fc4dd60f10ac0000000762c3e012466e5109480fe00000001484b5a1f123d1da73425120000000000000000006673732deaf000546ffc1a904ffc22f8d835bf7a00000000000004000066a6b6e6264000000000000000014b63253e21000000000000000001e2f5d2baa498000000000000000122cfd9059a280000000000000000058e77945c38000000000000006a8dafb029e9800000000000200612208cfd4df2000000000002004a7c1e0aa8b24000000000004000140c6521a1c20000000000100180a99c50c671000000000000001d3f60236ab8c00000000008000b8ea3cea154000000000010000165f7bf99b880000000000000b92f61a1d41400000000020007a08db5fcf2a0000000002057cfe5a2bbb190000000000400010f15230c638000000000000d651ac69e564000000000801e4430273d2614000000008017dcc4231ba2180000000100001989b59c8f980000000400a0d3b326cea5e000000020006d0f852ebc7f00000000004d3ffbaf95b020000000000015187c943186000000000182b13e21bace0000000001f98d3ca3adeec0000008004097457bf6d64000000000012d58d68222800000400ce6b2c3c11c7e00000000004d8df2257f7000546faf503fe2a8244e0000000000199fad0336200000001417c79ec4f5500000001f9775a1a7ca200000001691e18cb3a8a0000000000a0ced5932c0000000cc0a3be83487400000066578a7c22f1000000000086ca5330430000000065eec5db02400000000aff0dbdfc5000000001fedd12a37c000000099797553fc000000018f68c8708480000005c082c36b9e0000007c7ad520855000546b0a88e23d850000000d1968f9dc60000010dc745c6e08000017eb5f9029cc000010efbe66c34800001352ac11b0180000330f6d76630000053c1232607700003a3de7b9a7e0000120d3b19ec000006014a01e2400001ae823c49a00012a2d994567800156c7141b268001e544c86e540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                0x90a0ff7b797533c2a618ac5bee0f8139b7f0bef6da80024283fdede5d4cf0a9862b16fb83e04e6dfc2fbdb6a001096360685e4d3220a45f3ec28dd32f7bd73aada53d0047bb1f6abc079d87393a09faee091d44a659050811a01f61b43f06bda024aab4f632752ea013c1840df29cb801abcdb1d0717e69674e94c391ea51b676cf309e877807c2231725954e46abb3a0f7d0008d9382a7a7db162c002fbf207f84b51e1876f00e0bc8b4869e03d0e3f84006102204c6c3c39664f43b440d8eb6cbd83160209f6019af98e3f3134c00e90a7e6d1d0d29982104a283d502f7a7b29a6966950ee166ddbcbfebc902adfbd96490335db697d7f80189b6f602da565541b3c63179c2b679813565dfd5a84cf17bee83c94579de44766899e483ae6d6db5ff93edf5738592d9016220e53cab4000cdc626aa5b30494eecd40b1a46dbca76d3f0953371400002138cd660590325b4fd5368b7d4b38e73598b19ef1ebb09dc0934e4ee64899d4e53383515420e4e00002592b86d2bdf2a5a0ef50ce0102279c7ac3470000210e9cdb1e818fa34018e4401039b201272d70000259437ed31a18b69daddd61fb5c719b514fcc0007d1a55b8659e9c15468122336cbeddf49ce9580038c033e4b99f3be8ac8ccbc430f0272fabca98003ac1231e6274312cb3c38e15461e80c3d9e4f000209a1dbd723c4e0cebe78033b0289815563c499e93d825ef299a34337d00a19eea0ee3d73e2ea00abaea10df6cde6e01d65862ca7b6ce3d008d500f5a3644cf11340880ac345b6f385c0287990600cf89852508f6e99d86f13b5f8bfeb0266c7240678fe0b7a284e708d9abca1600ea31bacda9803a5e0ec879ae2c2eab02982b33d4a3d2a9589c1cf378de3a7cc52d6487914d7094f118098714000000002700275aa977de332af09c719a25d8000000b16f18e15abb261d16f6a4178e15f3400000001bffe4055d271b764fbddb4d2e132d000000005fffa03a128ea22d1fe29cda7b3dc0000000087ff783d98511148aea98985f5f6a0000007e0781f9562c0ad9eac526f98e60a680000006900690d951b8365b75061862e85b8000000f840f84afb117536f6582c5f5ef6580000000f000f58bb573f74b17ccb8fb1cb40000186798678bec417a1e5131edbf76851400000132013279e74be0298b15d722b076a000002020202219852223d3c3abb6723440000003fc03fc7f958be305f0022ef1962ba00007f807f82393f392eaf8becd7fac87f800000000000bc5be381b72ba1b83d11c780000c0c0c0e14d6af1552fde3878bdc0bc000000000034c64dfa770ab04a0f3a67a0010f5f20df3042a08a3e84cd9633b423c000000000053ece3381839e7823e1a4940000000000be832753edfad8458699fc70000000000b5e019988c763edb586ca9c00000000004b089b96f5fc89a627e9e20000000001ec1f9f767bcb9d0f2e0e1dc0000000022e886ae16140783006fe5240000000078ae381b385da994e4c6b1b19ffffffe615482d8910e4afa4997a0a0000000009010135fa8445b7f99c9dd000000003290f3f6d1d6175bbe1bb030000000009fdb441ccf80628e153418000000013b8e4958a9e6fc779f375c80000000aa2585107d372efbf8dd1a00000000cc705326952f69ed0c50df40000000000000000001d13a32e75100090a0ff7bc024ff7bd5c240343f40000000000000200032a6c6ab48a70000000000000000019abb8cd3734000000000000000006bbf1c03a7e000000000000010067c340f6c8265000000000000080040dfe787ff09800000000000000097b41975ac260000000000000000c63da8decd840000000000001868d2ae04ee046e00000000000200acaa8ad53d207000000000000027dea5df5b639d0000000000040372868b4fd80000000000000107e648f224c21bb800000000008001b4508f726580000000000000c1b01b6b72d738000000000100065344be2da540000000000491a523dcc34860a00000000020027e632571cf4100000000000023af57320dba000000000000008594d6efe3fe00000000107993ef0715e306800000000006c670be31a67ec0000000000f17d99c27aa98000000000000291ffd9507be000000004010ac5c04cdb82a00000000019bfd33f2d49c8000000000055bec27139f570000000000eff95fe861f3a000000000632631777592300000008007dc612b37029c000000002fda8990fbc00c000000002778391019d3800090a06e4f7d61a0a647000000001bfdfcb6a54afa000000005f570ec2d4bfe0000000086364285e85260000007e0613f82eb96280000006925613de9993c000000f87a20754204040000000f0eb8c2c97e38000186799617c0b9f3a00000132df3d5eb0726000002024d318f6ff50000003fc32932e2bc9600007f875b082bbb670000000098e8d44dcc80000c0c26ffd7d29240000006874fd82b540010f5ffb015d952720000005a8e092b0fb0000009153058ea97000001e304d01593c00000052c5bcb362000000c5a367debc0000023b91ee1b7580000285f779c0a519ffecbd21c858f600006facc461d5100000139dc69d5a0001a7ab02357e400064cb8f52284000386824ba72b800115af0f0b4840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
        else
          if m < 189 then
            if m < 185 then
              0x105750493367f024b054878f512e16bbb712317ef41000105750493367f024b054878f512e16bbb712317ef410006977151cc24903dd864c8050ac4df60eaf1795034620003bad2277e35ddef0b862b1b75a6da80a332055779f00244ee4eccd54399b08903b6191e0f9b3df9adfd64d300054cb3b4f245f56ffff5c68f0593764865584db4e6a01fa92164e21331e8399b159246afabfd329230a3e6a0000160f10e5e61675415795e1b88e8df3bcf3df3edc400066b0d411127d236d1e256ab520833515247e71f90000136b812f182e8fa933337a0270fa41a9bbeffd0c80405f6a4de0b5c7f306cde39a9ac6634162770c82700003fe6122e146f06bf2f72b922de59c941987b3d1201675069e197f656fa65f2a6712d4b50bb1de13545d000555f4e84dad67b2fc7fc04d09caa01b398a46c7a4581336fe74c2a34d22fb5f80c5320b19bf54a576580001828931ba63a5f4125119b489742ec8d1ef3dc800106bd75b9c99f6b6d3d709b5440a226ba15d57800000044abbf8ce7f5538a177e94f5f102153a2a9500000ad1961fe52a4731ee94f830479368600e0df000000391a09ce64e1486e0a042dec9ab07999e51000002fda780d520c11bec7603859a32b147705cfb000004fc7ac0e98bbd8f0e6b0e923cf80e83e538a00062e53d2ee72122607f20c2dbe6c6f34df259c00018f22192683ec429f8fcebc68ad8dbc1b69934003aa23bb38b935f8f567289134935b9679f8e2c0001292ee783d1a6d54805f6085b38bbcc30f38001994e1b1edc2830424f406230043189815bed80003e3c5b6924970500b453a577f24981f6acbe009a9734842dd08bb04b11a59cadcdb9b2cfd64000514551230472bf847d7acb82451f38688c720584a163743249557fc835a832b8caf673f061000000000028183190da9b70da6efd4b52105a40000001064334df49ac0a67351eda7a9bba2c400000000050005082e74b2f534677ce5c97538000000002bffd5be66b0df26a02dc7871927800000000000000133b792096a5d619676fb180000000331fcce30d47ce8c1599f9e1f85e7200000000000000607689d8414dfb6feebf98800000045404541acf31230392e0577734fdd000000199819983b14f49da168a72999b48240000002d002d168706a6d27c9b553265a4b4000000000000086487ba59135c1c7f6d81280000059c059df995c945f122e61369a518000000000000010510eed35c0c16051318ba000001fe01fe6af5e636f6994931a837ef70000000000002b9694a1333625feea5e9c20000505050527c8c2fb1e17fab311e62c680001818181858ca7a5cf3e9ebf523efc740010575050774d93148360c9514bd94b3c000000000009c992232124b7834492655800000000003ebe5200ae118708a64493800000000002eac0b60e85572d8ed4801f0000000000c8a15c005f779f4beb7eea2000000000014d2b0b0a140f696b5971ac00000000031dac85ba608c9ca44e43740000000000709899b5b10480cefb01854000000002081d1a5c71ce75bd8aebf44000000001a1a3f32951333320eb1265000000001a1dff4de6d90a81729088f80000000034241765377ef33948648cf000000000270e8ef15f63f2f48028d00000000063124cb0a2c234c155f494c00000000e5c19d0ff646998d4ae99f00000000000000000010d5ab8ba2ae4001057504922075049266df6b084a80000000000000000000db1643defc000000000000004000c0f17a2871c6000000000000000002931589a665e0000000000000200003004e8853560000000000000000018c5dad3548e000000000000100573727f8f427f00000000000008019f601dec778ac000000000000001fc120eb24a82c00000000000000014695ace21ba0000000000000016377390bec1240000000000000001e3a230dd7db00000000000202eae43bcd5db490000000000040013138552737fe000000000010433546bd039556000000000008180181313a7351c000000000090461de743a167c40000000000000043466d039ed0000000000400485b0afc2dd9e0000000000000181448bdfab800000000000013569404bb0310000000000001494befa363980000000010537fa4a589ddf60000000008180f0917da59a0000000000003215a9cb99adc80000000100013e140f4bf0f80000000404f14bf81a191c6000000000003c6febe3a55900000000033aadac2a8e51b000000000011703d0ee2a2e0000000016a6076f7637228000000000293117725e5f400105740344cab327dd3a000000000051f69a18c74f8000000002adfbe2acd588000000000037b0aadfb5500000003310c55f741461000000000064098928af800000045412f01b195d38000001998034a5a624e00000002d2cfc73ee018c00000000127555248bb00000059df916fa364f20000000034731468711000001fe7c1ca47c17e000000006e42758dc88000050570e82723fc2000018190e2263d9c140010575bc2794ff87c0000000931b28df128000001f44ed2715ea0000003e0f1de44e9000000ec370c502e200000060e648b36f60000034dbcbedff7800000a416c813e6c0000327e047dcc8000001f19cbaee4880001281eddf3ef800001c3a7d4a59800003d9e2fcd2be0000410024666ac0005c80aee3af2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              if m < 187 then
                0xa1a33793b82438261aa1f55461efc55c8257a44fb580002868cde4ee090e0986a87d55187bf1572095e913ed60001c96a09a123ea95723a63b328b9d57f82efe3a3829b0002cb519c2cb020779a9be10fa111d421bf59c603536f000423389b28b2b8df223f03456b290e13d750c74c71280022508c650e75fb38c4df91dd49d529f2bc259979a0d00387aaa8338e0410e7e5d865dfb47e2ae740b5faefe50008d8989354c2741c138ae7b23a12595856c4a27690a0012450c6fd7d1c269bf53d03f6f487b7177cef9a5c8005359649e720711ee39e4fe7f17ec8bd76e07d67881c0546a2d0b2006a1565924f0b2532ee3246cf10a4b3e40ccdb9b55e72bb836f03ef0eae7cc6d2d5243abbe0d008a649fd34f33498539def570c4eca6443f703adc20063d3e02b66dd1a86e5241a087daaa748478bd119310124462a0506830d5b8389aa4076d6233b1ae10d4b60000036d235c4a5a929ebb72a5518410f870f0ad33e08fb1c299b05cac8fa1226c47b2d5e571f6dc801dc80004e9ad392317d1eb0b224224ccb6fdebed8819a00008075e9683f9606a3c80891c395d30c28fcaa54c000f92849ee121802c8b4adb20dc2d5a16a4d3d5d001fc65384d407c4a794010db215de8c673ec41fd80000651e98e7e59539a662cd2bba5af2af2bf08840032e104827f1fb7cd0dfb7609a201531c4661b3700029e7bc51c9d6ec58ad8872ff35fe2c009b54080ef94f9ff0689e1c93459678af62d222e5cdec9d8007d1e5af4a54f8dcf6786fcfcb62d88c26fbd14005f9d9a3da67b8c37d8df426cde85f465ab2f5800a5793d0220b6f922b7eea6ab9925d084094e8980c5bd454de58b703430a2a87f51477152cbada00f1da28bbe0db6ebb8dc5741c09a417701712900dbbb40978f7e93228d2ece6d79d394f4a37210000000000a400a781b648d19a562c7a56fa93a00000008d7f498e57a3401b7c9dbc8f6e3efbc8000000013a368d8e0a27718ae59d238d986a1c00000006567d2d5f4195a8d0d4dec5758939480000000df2649bb24b3bbb23b295d18e812b58000001c59ddc040e909773bc98c3610ccacce0000000498c8541e66adb54831b16bb68a0bf00000031bdce42b9f4a62fcd8e121ba6c5d8a0000000a480a485d599d34586883bda7bb0a6000008608860803d8b1ef6d8c14518ac8a660000005c905c9165958ff84b745488b6ad91800000f9e8f9edb3be7732d065480febc1c6800000365036585023bb0edc3d1f01adfdd480000120b92092ba970849a10adbf80ac0d0000012de12de2f3c473e9ae85dade51fbb400000bc70bc7e07198a985a437c619099d7000000000000ff818d10ed0f8ee26ffdbe4000285ce57c9ae6f877bdc1db4c48d5ca700004848484ecaa0a5efb12592246e0b700000848484857b59c2ecd967f8cd27eb26c000f0f0f0f13a439fc692fc9592a51cfc001fffffffe2e446ccc8cc69aa29c76dcc0000000001aba7aecd2d1d82168338a200033333333410a7f23e879f63200cb7ba000000000099abab1d68a986351576d500ef9999998d5cee290bf7be6e0dbd2308000000007bccd702098a2a57b73f4150000000007d6523643b48a75282622a5400000000aff2c2187d54556bda272b41800000001fe26d2cfcc6ee5593e6260000000005f8edc022bc661d06ddfb45000000003bdd2ef4e37d1426e71f52a000000000000000003ee01151e57da2000a1a33793168236ee490b9f83f4f800000000000000800005a3f0590f04000000000000000000950edb70506c000000000000000000f6c79c8738980000000000000002d2ca9d2abb59c00000000000000003a9753c104e9a00000000000002007379c52683b1100000000000000003b092e33588fe000000000000187a1e8bf60d93a4000000000000080096a67c45470a000000000000081cc687f15efc25c000000000001018b8cf88a756a88000000000000075218f3f3554460000000000021529776372cf03b0000000000020ba2edcaf4bc34200000000000403f6ff65be2247800000000001a6933d2f40bd9550000000000004820a1bc8ab69380000000000881980524cdaa7c400000000000ff30a1d0d5f1ac00000000005d6f2cbdc011336000000000000323384ce5f98e30000000002319f530c7d5e1d80000000004099c0ad0303d340000000000004b373c630c7b600000000085c3cfd403e50144000000000e483775d4e9ba8c0000000102f8e66fdcbb73c8000000041475bfaab4b4582000000020694bad1135145a00000000014e8efb9dce27d0000000000a45fe953825a2000a1a397fc5acfbc55f6e8000000013a4bd4978a85a8000000065635c6c7a18f1c0000000df2bb014b12a210000001c59e34cac0d8bde0000000499f06b7917a2c00000031bc707a2f69b630000000a4a6a541952b9a000008608be50d3363be8000005c940e1ab5fc75400000f9eb34917e88d8c000003656d19140a173000001208e3c01475bae000012de3134ceefb0b00000bc6334aab4711f00000003d424273485a000285c9fdd770ff650000484a7d676673dbc0008483d7c04c452fc000f0fabb8bb39237001fffd6cccf5d6e760000013c27a113507003333e798136cd36000000a9375e5e6500ef99ae899ce8c0e800004279d6898a3c00006f4abc5beb580000a7e271f480a980000f0d743dc62000031c1091158a00000cf71aabe7600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                0x530878845105508d633ff2b8c98b441eca5bb5c14f00000530878845105508d633ff2b8c98b441eca5bb5c14f00005bc777ff72127f94ea9c88bb3af3eaf124d5ff1c2f50000655a4d78dd17218ca791f5b8bacf7d6c4327c879f6000178798e69975e8effc20ac20e47327fe3e0fe286b4c80014287de2f63938dfab7c8c4481a5c1ec488f3daf2c100037fec12df1a9cee38e32e5469a9a9cd3a7b5b22a9300006ba7078b5c647e9e7c9675af9486d8a0be4434700b00174974c570eb6cb985fd8e753d947439f7516ec492600000bdbb1976f7648765f0703ed6f06821f39374b96600f7af2cdfffba4ec4bb49aef22a5227fe9c85b92a470065a4dbbf846d600ff07b4ee2ea117126643efb16314070651af1393b9cb82e9bd0b0ff8246e2d36bdbbdd08004067f9225ed247f872c2bdbd600e972c0c44a322f80fc87cc7d6d2a6ac8e2030253bd5365590513387b12000001b1f2304910691fb7a2088c45663c3472f9530000424c9de9f4357344b7c3cac9c76b3d47dd040f9a0000004c1fc4969b1dce36cc1b87bc7c5ea5ed3972600014f90c7a6434511344e8ec3986fbfa0c367baa18001fa74b551d4ccc67f5777c9d9367a297ebd2b76c0016967904a3dd26bd8ae5509f35cb433a37f71014000044293282c0742989ef7865ae245e62332a4ee800ceaa99d2bc02b2c74a53f30ac5653dab5b9eafc00678f98e246ef77fc16fea0b8b5f194b6ba5bf890005964aaee297bdd13b70392c6491b8b40b2a2c800015e5d4a28fcb2a3f289d75113e64dbc6661c0c00035e33f72fe53fa051339dbbb73d359ea29dae0002388d85bf990c3f2f7d4ea822e442983427c900066dd173bd0f6229ce98597f402cf51ef647ec8004125e43e735806c7c20bd4cc37cc08213c816001af04cd92cfe424901ba6ef7db5963a0f49a560000000007660701c41ed17f0a6fe4ee7bc662c00000000559f704c871792691555112b55f67cb00000000004800488f7f18f177301875a78719c000000001b13f0fabfb67d64bb4b1a25ce7aa6800000007c3fe3a3158032d7a988f5be7adaf2400000005a525558df62387d091d5ff588039f000000000000000398292afe4657b479af3f448000000a7e8c18e49affd873ba455c2a24622a0000006154615448be9991bd5350c6c249fdd0000001ce45ce44162f487f43a9b68d629800000000015401547d75945a5ab27854f5b976c000000e540e540dbe2836b922724336c7ec980000187e187e3d7dc436c0336dfa9168e474000013e583e5ddadb0953b700bbc3fdb3d3c0000000000003a108c43d7fc7f44cb9a0a1000004ee44ee40c9966bf92cfc3ad169d1120000006600660604172c83339f7c8fdb1330000257a0e0e63ff77ecb4b9c087eef7384000000000001b358cc02fcb6446d17eb89a0001414141456bb9d1f3331d1f82eb33f08001f9f9f9f9e7101d479b372b689fe698c0016969696aac0c89008093159af893718000000000060c4978ca6bb03033e06ac3800cccccccd398cb27aba2639e1ebe1f48006666666684c43901d53fc2e296569150004000000ef513eabf460caa6c6a261e00000000001d9bfa7819228f60a6470d2000000000358b919ffb39b341566183b8000000002fb278a55db3bd3193a1f704000000007739979f1c7e3a54b5827bbc0000000053f35373a61ce791515e8d3800000001fb21f25cc79dcce148faa90000000000000000006fc45cecf1953c0000530878841e0a7b1f1eb7f8f8d7700000000000000040007d6bf842acb00000000000000010100a94411d7ed400000000000000000070fb02b2dc85c0000000000000080915d207c665c4400000000000001000758f3c005880800000000000000004d467f5d219c600000000000000003156a2c2a454800000000000000044a0cf6f0735d900000000000004001d1f85d0c52b4000000000000100ab81592effaaf80000000000000016e268d6889c7800000000000000a92e975489b7c8000000000000000bf5d13e4ebeb000000000000022138e5b9975528000000000000068609e5acccd8900000000000222b22395c59689d000000000000007428dd2306f3200000000001151c7761ae16796800000000009f8067448d4ca77800000000009603b2b49b69acc4000000000100080659c5f036380000000000cfb58c15e061b740000000000679c346c0e36a880000000002192140e7e9fed690000000004014a226d6dd3f7c0000000000fef723c3e7c2f5800000000986f452cee6e5c200000000013d2d1ef3cae12a800000000001273bb90285570000000006c26e7037777256000000000766685415ba89c0000530829e3cc6b4bb284700000000004934b95811cbc000000001b1aac4bbb2909800000007c3f520e809c5b400000005a561b99fbda29c00000000006e166b4233d0000000a7e8c9a67321b900000006155a0310e282b00000001ce5a781a47de1a00000001541d0a6209974000000e54b801a6b83b400000187e1d7042ebff74000013e5ecf2caa17840000000004f429f3968c000004ee6ce6a6b8d576000000679928448bbff0000257b3960f3ce4770000000074ad4edec00000141444a4ae0d1680001f9fa8400651fb70001696dea1d84b1084000000216eea51a95800cccd6ea8db27dec006666c887f5d32d300040043cba9818e9000000c680afe366000000580b73ae425000002272468e0198000069430b6f9e38000043820bf4033800015a925b9614e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
          else
            if m < 193 then
              if m < 191 then
                0x15f6aed0c902d70f54484a6e7b3c2e35428464446d80000057dabb43240b5c3d512129b9ecf0b8d50a119111b600000034d348fbea74114080b9a15d2e2713bf9d211a29b800019f69535e26852b148d9dadf7a2b0db0dd4d2e736e14000672b72a24bcec652f9a7ff4848166ec6a27077699ea8003a8f57230602d169954fe8db74f1c79153a582d93d7c0010d047d7d21c3b923834e59ffae2a12f094f3f9e8d70001681061dbef6c54ecc5455d65ab8cbfcee5d550a94e000760ca26cf01e405a8854e53353498cbe9261a49a7b000150b9a0851e3cb1e7d382d655f3868c22b9918397100023f6c0242338c12737106abdad97abd275ec87d78cc00431c441eebfa01735227dd2282acaa2ad723bad12ee018fdac6c12e0fe124829a142d6d5993fd96372d9e0a8017a868ecc4df6c24077797b16add2439776db3679ac078026e377b3cb42a8324ce5f699ba64d708f53e3298000027e5beab8fee42bffecaab40d2f5c47de7ce30400162fa13e14f86f8c27cd6b4e6057de9b25dd161ce400009f60cb64d67b7edfb329abfae48cf6bba566f2300024e4b3ee611cf9f21c663ee310a26c464013390d000341161d82367ca7c8bde34e112297ceb5adc32780001e21e9c003328758b35c7588be8bb6d3128a13e8006959ec3e80a012fa658e5deac3f1454f2c9c9840003427db11df81b3328e1ed9702dccc50a776c1590000e85d081091ed52fa075e89470969a5e906454f00165ca7bb45fa6cc78dd51c8c0ea8d31d5ddf3812013216281627c064527d830651c49e7e984a44aab02013284cbcb08d33e992b87f0577a9046413400b03fe3d8a05766cedaa672aaeb2726ce447586a1101ff16642ead3a4df48e6604851465801c197c0998002fdd4814739a430baf32ea6983237819037be4c05d72bc5e720a607e6a673ac27bb606aa93d0b4000000003f2b4d57a1e243f4bfaca7d2fdecd1b0000000006f39ecb7cd9dfe4faf8dab3fe16bc34000000000807995b615b6b8cb437d814b9647b1000000000d3bb27b9ffc080826fb0e4a18b1f3900000000119ef37c7371d3f64a8fd30d283d17c000000067bc8c97bc5f273119a40a7fed3d7da000000006549fcd73bc4f7711311ce6edaac3280000002e5f3382c7dfa128f4f23fee4f9e09c00000003517cae8870db727ff935c436e2e02d0000000f5540aaaa945d9a2e67b4c9005cb91800000124a524a4777bbd2f86e9b6f27fb2b2f000002008800891fa3ce93f5c0e1866f2106b000003a1c7a1c5b743402b5d14850ddd2abe8000006511a51188c3adcc79a601862cebdcf000006cd0ecd0d81b2223cfa85975840cbd9800001c355c3562797de078fbc0ba959ea5680000272827284f0ea1a29033fe4085f069880000285369bb81ae92abafb500216ce3e2800009e529e53bae3c740351190ac607739700024fb04fb1873311bea034bc753f8e8c5000347474744ab47297f94f4f8d2331680a0001f9f9f9fab3cc5720f0ec7b0d451665800696969692b545a3470dcce2163004fa00034b4b4b48e8538f72639de0783d4777c000f0f0f0fddc3c469b592d94419d036d00162d2d2d3989dd43108e905879a978d60133333332844ffea38db545add84d4d80200000000b6627a61dcbc10c27c0a2f903ffffffff1cb211d1a2edbad42c7c7021fffffffffefd7bdf365d614cbf5eb8b00000000078ceb6d1a7897c10ce09a7bcc000000054186c95a25e413af442581800000000000000003f2b16d41249a1c000015f6aed0da1ee9fbfd1791994c32000000000000000205c38527d19d5ba000000000000000002b84a76a0865af00000000000000040348b47cfc949ce000000000000001006b650281cf7880000000000000008085fda1d70302d0000000000000000094ce52a5b76ae400000000000001003a0160989d81300000000000000574acac2abdd99860000000000000200bd6f70a52a0d8000000000000000202d1448faa8f20000000000000006a7522e1deaed6000000000000103d6cd3c866726780000000000000264b21c4f6e71500000000000000555809939f2b5dc00000000000118147e6549847b880000000000013869a512b889e620000000000009bf6da85f5385760000000000004c08af7f8427139000000000007443b378b9a80330000000000011b0e2261d01d58e00000000000698abae9f625c8540000000000b773680912ef839800000000010bc83af49ec38c380000000001f37e871ddc1bece000000000122716c589edabe4000000000202627fb4df3c42a0000000007a4e59619d8e2a32000000000666486cbaddc6770000000006e026bdff6a65db40000000099a7849a0812a1dc000000003f2bafaf712a19f800015f6bc1bb5468ae5df1c000000000806405d76d776b000000000d3ae6ee46c47c500000000119a7acb030efea000000067bd2e7dc5647ee00000000654d2ec34ede7a80000002e5f3ca5718804dc0000003517f0485205cbf8000000f554639de62e19c00000124a4039f092f5e300000200886e0ab34b023000003a1c2a99446b9c6800000651074391dbf12e800006cd0d5ad45d7553800001c35b1395488025c000027297ecb56d525e00000285521be1995a1c00009e524417da727fe00024fb119dbbd7480d00034746de1bf87e4180001f9fd6a6674c150800696907b1b0683d200034b4d2ea32517af4000f0f11fae19096d00162d2150f4d01ec601333347f6ee1f758020001549caf5fd3703ffff348370bfc481ffff99ad48201e98000062443db310f4c00050213150d0d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                0x5d98fcf61e3a87a33871d123f1f5635ea0e7f581e29000005d98fcf61e3a87a33871d123f1f5635ea0e7f581e290000048552dfd9209e07a57fe0784409ad991a722564d4e200001cc50d9799b10adddc35740cf0e52d605fe8e1d6583000014c1dfb39b049bfbc729e57cceb7c56907d6fbbf5ce0000558d64421083914aafd5243c03668a2213a6ed59d0600051f24e483be9aee8393f7f83e4da209a1092c7c93f3800024e95043aa5dba102d2106f6310b55712edabcbfe940002b097e3dd5b733b89f33fd06586c2398c621df5f96c00053b63deaa1a0379f69858588be091657f5a916768500077e0e7b0e67dc53d4443f1a6b5d644294fd2df7b8a80003bb7db9948fb194990f2f4161fa06a9e766c4ed4830025631f617eeabe2dbf7a1e0120b4ca209413478ecdb00054c3b8a4953eb70a3cddb81664246fd6ac8ca68c1201a9f8ac756bdfb8e8a0a03ecc51cf5228f7bfd50bd80000002a8fd3e70388e3f829a61f20e2cd86e831319bc008147896962ebaf41bb73d49c6068b1e0d6bab8e50000000571cb2c37317b9a4762f716e39c9c90ed8531300440a80f8449fe4ebcc22035e7db0508dfaa7b69ac2000000339bd3083240ab8f180ee40a187374fc8bc010031e2913c67e3f989f953585ab67d5a9c36d1d88b1000001053f84753329ed65a7848ca9dd36cd8deccf610101d076b82a4399e75b8ea8d64597e65924b3ea90000005c5fd26f849eb6af855cb1a4703d9a0127a88cc6c3f76ffce2a7361983097e38db251c62489575000005973427ff0285e3f8e15ac5cb0acaf92edebd0459a6f485bd1b1182f7b23e33a7ab615bfd7420600000460f1dd756a9cb11a3788f0745f1bd7d038d731fdb17f7b560bb90917200dcf8193183388f0db400001ca81b72e1e1ad187f9e73f43b75227cf6688500eb05d93d634b38ec43d7c6d1fd40423804e548000000000248aa609ec060920d4826156f47cfecc000c0001993ba774a12e83060f8c7337685607c000000000472fe883b83b920285ee1076f4653580000000098ac0a5ceaf385accfbaa85472a47a00000000002cdfd323edb4564a65d2491b2540e00000000025e0bc7b5c840378f91cbbf211f886200000000059950cdda3cf54ada4cad6890c48cc00101000d861b1075c882558ef49081d4976cc0000000024b824b82c24f01edc4480848f935140000cc6ea611597329b4a4f90417b8125dd9b0000000046204622269af3e1ce428bbd80ea0480404451c3d1c389d9a75388448dc0efcd45fc00000003fc03fcfb365410c71337a296d6946000031f6c5f6c5636a7f2d426924cd271743c000000114411443106b7619c29c42732a4604100012c5cac5dfac01257f09ae94a91b21dd000000282828295d47e7f4ac2de215f3f810cc0c012eeea921f2a6c6128d2dd72729827e4000005050505540186ccc1e4a28f7927b0a80440aec8aec956f56693319de2e49d871160000000000000c62539ff0ece1cb0e91c4d0031e1e1e1e0135f0431e419a7a2a9aaaf9000000000000275a96e5cc5993b3f949312101000000008c318075fbd67ab893d82c90000000000009206eada59f35093347e440cc6c7878783963ce9919a2a9ffc4458cc800000000007d95464cfa4029ee22a58f004599999999429bfe3fd1e026ce79387a60000000000facc9b3d8c5b9a74044a77431ffffffffc56ccea3c1bae251e7e7c030000000001637ea30711ac24b1dd2329a500000000131e20680f6475e3ba02e4798000000000000000024dec6b29c377a800005d98fcf6410875d50035f4877a940000000000000001041d55dfadd703a000000000000000049f75bd2de045be4000000000000000202fa73ca0b535dc000000000000000033a2d5f5dab580f0000000000000004018abf910bc2dc2000000000000000001b4fb4c525f248000000000000000009d42034db5a4c00000000000000c54280b48abcdbe400000000000001007313e2e0c83630000000000400040e160c28cfe531600000000000002022034298969ff60000000000000014642b5bf4ceb4b000000000000040687a65c13d7482000000001000003d56f9effefa5c000000000000080cde944b236d26c00000000c0c05ac17ce7500d0740000000000000011cb2f47c999d3000000000044032f8aecbd2fc26c0000000000020247b04ebb52d6e000000000033c6e1cf9b1b273a4000000000004064e3ebf4b6545600000010100033f4cd55c7f72d0000000000000a8c92547a8d05000000000cc2e31ab8da9bd7cdc000000000000746849aa8cca1000000004418dfadae4c06e60a00000000000328e54204af4050000000031d25332af1ec7934000000000017da5db379452a60000000002e0a590f879a7a780000000002488316d6fdd04400009d98a8773d22244aa7d4000000000472b2f9c346e0b00000000098ad1e59f2309a80000000002cd43fdb8ed8230000000025e1249ae6641db0000000005994e14ee7be0a00101000d86576735169a38000000024badac8ec129bc0000cc6ea6aeb7a99d14bc000000046222f7c91014b80404411c3c1bc0b29b05c00000003fc21019d6c0d3000031f6c6d71d5fa133600000011442d294bddd7a100002c5de7e5f28ca6600000028296dbf3b94988c0c012ee180c9bfa126800000505197b4a81ec080440aecc4d0f0d383d400000000267b44422600031e1e36d4ffef62b200000001f619c8eadb810000015d2718453d000000001917f39a3900cc6c78bd17a16f5e4400000070d8018b77004199995e050c8b5500000008d9fac3023231ffff7b0b8547abf000001d5677b39b524000049094ca38dc800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              if m < 195 then
                0xc6384a5371d8b4b54bbcc423f2b5d9fe10992bcadc000000318e1294dc762d2d52ef3108fcad767f84264af2b700000032e9eb1bac485312abfb9f149f362b81ee7530e7a8e000008100dea912335f8e11a66979a68c2807a70df706cdd000008559ed7a87d1b125f6673e265c9f3ab9d08043b40f000002bc59964b0c5a64d5d6fd8ed67c5d8c632bc236be9900006d14e9842d2f13280badc63957b36e78a8321f609b3000073aaf5d640c818960ff7e89bd43e9119d3a572a688e00034daf5ecda28875b63e2c1f21958fce86f4167cdc0600010ce585f3281b99032410c16408225fd454cf79cad18000b59f60780cfb0f96fc1c077ca483356c3b25f410dc00020d8941daf4cacb12aa80de12b102cfd38fbed858f0000611c1ea731732f6ebe335fa890729253372b7aeaee00032df8e19832ecc9cb429997f504cc71b5b8c7217f8800312c92ebce3c2104ad39f6d59f2490861e69e056ff60000096dda93ef6c9631902e1cdd0a24912c8c74a7b980035c9851930c0cad3c5bc299f72b4e67a6d71626a80801803479ca9aefd55f8bbcf0761afd02365bd1c7142800011b7647765dba52dea0b331e3c3b8d8b582ea8e38000150efaf15a378c60cf6e86b187537e0782c09591805066e8ed2887c6cc122645d93415396223e802c1e200643e804cb959093c87312411a1688df141f8e25140031e8c1e82c535c35386cb6c89c7fa00c6de119fbb0009881a0801bf7280682d073e761290db212843a0c3402cfc67f414e1f71de892016a6af11604a6a7e9b199044c3fddf6b0a02ba850dd383a9001175c120f740d993019fc5b199bd25520cde1c1184bdff05147e80395c34eb577f59ba8a8a42405411234d7ae9e28890a17abc137fc0f76c4f9bdafba8a9da71a22bbcfa66c934b54f17b8a5db14976d0e21f5286e209cbdf31fc12b601b207a9f329bbccdc870914f382857620000000009945de1a027f8e3841038e13ab082b5e30004000095c54577282727fac08b94c398eebe59800180007e1aa70b80de397d6e0995eef0bb0b54000000001a93df42f41a353e4cf00e916a01482c00000000e82cfa3242bcaa98817d447d2012259800000005af539ce236432d9d5199d55b7356974000000007ec4c07e52e1f561ca7736c51769953000000018a916845225378f80a5d75cb694ea4c00000003fd219b45b8053ca145b818903698cfa0010541706f706e14c4ce3bad40b6f6e4d684000001997bc97bc88185994944235fb2e61e172400000db7e677e7c623a9aeaad13315ab4b34b40000035fe45fe5313cd47ade929ace852be1800405025301d2822c6658ffe103e3617d815fe000065b531b5325440c170503df20bee85234000030571f571904ec2579cff7010121f198500000964e564e4f7b26a4d47ae846b33a613e50401d7a898c42b9a5033d58fddc6efa95a59818034fcb4fde600363914b9466e824fda2400011b0e9b0f242b9277c3bf22442c861fa40001505f505f3e56ebcc9c24b5b0c0bc392805066869e86830925f80efaaa9de6e38c2200643a3a3a38602d954262d9d22055e80b00031eeddeedc3ba40bf67f55650d44d0725000981818181845fd967f6dceb200738ad65402c3a3a3a84e09624df5a0b1f9973b8099904848484fe948619bb6a00a2e27a99980d99595959172a6fd9a9a8278617cb3a600396969696e722cd7b5b028aa06db0e4010a19999998848d5241639abf05079a01a66cccccccd70d59e3adc266427e36e6f931ffffffff6aa1ef3e2e5b07d580048f80000000000000000099721bc34b0c129660000c63e4a53481f28037f330ba2c450000000000000000479700b124e2a0488000000000000000851b9247b63a72abc000000000000000fe72635f76d72392000000000000001fb6f3d4e49bef88a6000000000000000043de6c201646952000000000000003103938419c2063aa0000000000000004018df80ff26fea60000000000006662c630f75dde5a1d000000000000000816aeb2ab621e5d00000000000000002e47ca2028f47b800000000000000028625ee4ac3dd6000000000040185ae3425d05dcb4e4000000000000020bd401dd24bd6d500000000000002680534ef696ffe000000000000004f35f8c7d15ee7560000000030206ec7ad0f42d8943880000000181804c6128747f6916380000000000010be46c5098807658000000000001b69446331d97ccb8000000000506c736126258d87700000000000647c1ee023f048534000000000031f9805113d02c7ed000000000009afe6ba9937be73c000000103416013c4bda6cbebe8000000019917fba0a2b4673544000000000daa9e22525155bf040000000002b89049e75289b23800000005069c6614cd2117e6e0000000067fdd2759d0c1555900000000303b0c525be5e4800000000000994543b87989bbda60002c639ec95e649b59da280000180007e1aed1b4417c494000000001a929bee037ca41c00000000e82db0f70a49285000000005af550c38e3c3754000000007ec61f5871e4687000000018a9638d748fa04900000003fd2a16e58678de40010541706fd9d7d5113c580001997bc8733f3824a0f800000db7e7401d608347480000035fe57e5e0f9bcb600405065305eebaa9f5702000065b536f9b26d66e0f000030571975d0c173a8300000964ec694acc0cd8230400d7a84b8926ba56c9818034fdfaefcab3d3ac00011b0e46643e36c1a00001505de9027fbdfd280506686d7fa16b5348a00643a3ca125161c66b0031eedec6b45d0794e00098187020af8a5b3e5412c3ae96012e1fc49990485568df68e6e7c0d9958e5969ac68dec0396969802fef0c7090e199d5eb17f6b53066cccf6fa640514d531ffff65a4300ea3c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                0x11effcfb1616a39577e897ebd3e79a0bea03cf8fcc900000011effcfb1616a39577e897ebd3e79a0bea03cf8fcc900000001d273340853b001f5f1cedcc743c799597674a5d01000003587375b58eae83c3eea16725b2aa89b0a7ed5700710000079ba5e540d48cfaec801e10dc7e9561dd97195dfc770000050d1a9950190010d9e4c9fd0ee901b6b9dc4f869c20800016957f9ada193222dac7dffef079ba660c6b11eaa6d8000053a4e76991a3440e2c6d109fada1ddf87a0c08c9e4c0000383bf11533fbe7172049a2b83de2e13b01ce7ce41470000120d3fc889934886945a464e799bd683e5fae3844f20000700626a363907533275f48a8b9fe3e9618068b3066000002f578ce9d1a4c3c3c7ca78f6ba619fede5cdf1da140012b2ed193440c95f4e34feb878322f4b9f351d17d84800156c67af967ddcb2f90906ea72f767a181f932bb8bc8001ad1bdd4a131f92cd1b58c6235ae29c8d9639a4cd62000007c5f69be11f686e172aa22d8fd83ec956c942eac000301b93aa98af5bf7c134a866db3a6649fc7d4cc3e70000010f0330619a0b531a2581d3aa6769d107e0413c2000197100902f737dd0404a87386126839da98de3d6700181db99765054c63b71bfaeda8fd832a2c1ac76a8a800814ee5772a7ac13bc73ac643458164cf6fd2028adc0000012c387f1f385a7cf6152832a000f8f9968f53e804e44eede74311e67dc5afce9b7c38e5477fdf0d20a0006d1af2d75ec0bb46bd0aea40a40f3368279992f700433d4ce1b6ed1ec90ae48611a9f959cf665ac7e0300015119e80092fd6c1318768ced96d5f53ff1f32aa118290eb75df69090fd5be2eb39f5e687dd2a8612818186b695b36be2ebcf15c5b6e9110127f1bde0d9b4101fcfab04e6799c53454e41db0dec5eaf3962676000015e2422e25d0bc874c2070adfdff50d6769f0908a6e16289e8f1e69fb0edf7e7802583bd6c1f5fb80000000007eda55da213e418a06f22d44b519e8df0000000246c07b81823380577e8c20c39020ce9340000000001776a195533cb1fda17ef67da50d5b1210000001938f2db134836e7a2527d2876ba4d7981800180002f10fbda67196bc42ea20e7f1e5ee48400008000eb8fb1228d34d75f67a13ee698466b44000000000f676901e5896cc6cae3f7eb9956562000000002c897c352f7b8c4afa9b93b4e06a2d8000000001c26bc20a340fc2b8fd5ba2b37bd1195000202061515e62643d9802e2ed6c35a900b42c000000000618061c4aacdf3917cb9ff752b1f200010101295ad6a578c24c83cce887e26f6eb5c8000181d5f655f77d1d179c48de4b0338fec6b8008010b594d59440507871ad7d39cd02dfa4e400000017241724ae7092e0f3065e21d2602fd0040481f5bbf5b85f32c2779db94719a68f5cc000007c775c777c58391a4c597abe982bf9680002475235189ba41f28730d465b46801acfa000001085d085a579254f2f5af96b422ae1c4100197072f072f4fc5aca101901cf149817598181da45da4404ecd4867de850ea36fbbf6400814f990f9952836569fa4118847143c9540000000000010a44e62ae34be604f7b2473004e44a864a80d404e1bdf02f4bf42d5071e0006d4b2d4b2d4d6ab92e10c00e3b3653e900433cd4d4d5a4c546e3c299c3c7114d0f3000155555554078f516e3ff0b5b65e89ae811828282828105eac4e81c2daaaf3d3b351818606060653e612051bec322ad89ceec8101f0f0f0f08a89887b281a524632e783400000000006f07ac9a15dfd7c58c6751d88a6666666629bcc4b558b106d3cb238b6000000000000000007ebeeec9e12ffed30000011effcfb07c8b67acb2acf9ae08800000000000000000175766386d1370560000000000000000c35d00b6ee30e1520000000000000001fb1a4e09076472bfc00000000000000166c5606c46e954fc8000000000000000011ff9030a562c3e000000000000000ccea20a190524fc86000000000000006464416be4cf07b61000000000000000350a00d64531895e0000000000000004040052c9f4415140000000000000010124b56acab779d00000000000000001a38380daa0b5ac00000000000000800852f1138a49840000000000000107cba27a5bfbe61000000000040004d37016172ac4dbe000000000000004840d625fcc8bc800000000000000b8598808384c82d0000000000000079112e2671015f6000000001000047523bde2ab914180000000181816b9157a702d72b48000000000081268a35e4547a5e380000000000011013578a25d3b8c00000000004e0a53e7e5331441d8000000000006b443cf9704298fe00000002004255b5bdde9cb0fe1000000000001272c6c0da506a440000001011933b52ecc3a08f4d00000000181e59b876a55ee16e000000080104bcb4041e890c18c000000000101243fd8950ed2c80000000481a47485f712016b00000000007eda3b5fcaa30ebd0000011cb87c2f6fb5b396beb000000000177688bde67c51fe00000001838f231e816e9c238000180002f10b75bb43458d8000080006b8f3c0eb69385e0000000000f662781710a837800000002c892179f11c45e200000001c2683fbdd6049dd000202061512f927433e3b200000000061ef60d1debdfc0010101295a0428a84ee080000181d5f78119129720a0008010b5943ffeff03d1fc0000001724f3137da05650040485f5bc0a6abca5302000007c77022ea29175020002475230e63dd65a2a100000108586f7ad0fd86210018707381208e0c01018181da452714be2b4d140081cf98ae60cd39ce4c00000001afecf49ba8d004e44a820c7980ea73c0006d4b4b45415b9cfe00413cd4c70825e213b00015556e776bd2c68c1192829196d04b57da18186078c9ec4b3c160109f0f68eab6f4c02c0000016133c96fc8a08e6662bc5f92180de0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def spread (v : ℕ) : ℕ :=
  let v := (v ||| (v <<< 3968)) &&& 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff
  let v := (v ||| (v <<< 1984)) &&& 0xffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff
  let v := (v ||| (v <<< 992)) &&& 0xffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff
  let v := (v ||| (v <<< 496)) &&& 0xffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff
  let v := (v ||| (v <<< 248)) &&& 0xff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff
  let v := (v ||| (v <<< 124)) &&& 0xf0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f
  let v := (v ||| (v <<< 62)) &&& 0x30000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003
  let v := (v ||| (v <<< 31)) &&& 0x1000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001
  v

def suffixes (v : ℕ) : ℕ :=
  let v := v ^^^ (v >>> 1)
  let v := v ^^^ (v >>> 2)
  let v := v ^^^ (v >>> 4)
  let v := v ^^^ (v >>> 8)
  let v := v ^^^ (v >>> 16)
  let v := v ^^^ (v >>> 32)
  let v := v ^^^ (v >>> 64)
  let v := v ^^^ (v >>> 128)
  v

def db (n t : ℕ) : RowEntry :=
  let m := n+t
  if m = 0 then (1,1) else if m % 2 = 0 then (0,0) else
  let v := (data m >>> (n*(n+1)/2)) % (2^(n+1))
  (spread v,spread (suffixes v))

def cached (n t : ℕ) : RowEntry :=
  Nat.casesOn (1+n) (0,0) fun x =>
    Nat.casesOn (1+t) (0,0) fun y => db x y

def term (n t k j : ℕ) :=
  let a := (db k (j+1)).1
  if a == 0 then 0 else a * evalPair k (cached (n-k) (t-1-j))

def everyOther (p : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => if p%2 = 0 then f 0 else 0
  | t+2 => everyOther p f t + f (t+((p+t)%2))

def fast (n t : ℕ) :=
  if (n+t)%2 = 1 then 0 else
  let u := (db n (t+1)).1
  let v := addUp (fun k => everyOther k (term n t k) t) n
  (base * (u+v)) &&& brush (n+2)

lemma positive_even {a b : ℕ} (h : 0 < a+b) (he : (a+b)%2=0) : db a b = (0,0) := by
  simp [db,he]; omega

lemma cached_ok (a b : ℕ) : cached a b = db a b := by
  simp [cached,Nat.one_add]

lemma term_eq (n t k j : ℕ) :
    term n t k j = (db k (j+1)).1 * evalPair k (db (n-k) (t-1-j)) := by
  simp only [term,cached_ok,beq_iff_eq]
  split
  next he => rw [he,zero_mul]
  · rfl

lemma term_zero (n t k j : ℕ) (h : (k+j)%2=1) : term n t k j = 0 := by
  rw [term_eq,positive_even (a:=k) (b:=j+1) (by omega) (by omega)]
  simp

lemma everyOther_eq {p : ℕ} {f : ℕ → ℕ} (hf : ∀ i, (p+i)%2=1 → f i=0) :
    ∀ t, everyOther p f t = addUp f t
  | 0 => rfl
  | 1 => by
    rw [everyOther,addUp,addUp,zero_add]
    split
    · rfl
    · exact (hf 0 (by omega)).symm
  | t+2 => by
    rw [everyOther,everyOther_eq hf t,addUp,addUp]
    rcases show (p+t)%2=0 ∨ (p+t)%2=1 by omega with he|he
    · rw [he,Nat.add_zero,hf (t+1) (by omega),Nat.add_zero]
    · simp only [he,hf t he,Nat.add_zero]

lemma fast_eq (n t : ℕ) : fast n t = calculate n t db := by
  have ha (k : ℕ) : everyOther k (term n t k) t =
      addUp (fun j => (db k (j+1)).1 * evalPair k (db (n-k) (t-1-j))) t := by
    rw [everyOther_eq (term_zero n t k)]
    exact congrArg (fun g => addUp g t) (funext fun j => term_eq n t k j)
  simp only [fast,ha,calculate]
  split
  case isFalse => rfl
  next h =>
    have hz : addUp (fun k => addUp (fun j => (db k (j+1)).1 *
        evalPair k (db (n-k) (t-1-j))) t) n = 0 := by
      rw [addUp_eq]
      apply sum_eq_zero
      intro k hk
      rw [addUp_eq]
      apply sum_eq_zero
      intro j hj
      have := mem_range.mp hj
      have := mem_range.mp hk
      by_cases he : (k+(j+1))%2=0
      · rw [positive_even (by omega) he]
        simp
      · rw [positive_even (a:=n-k) (b:=t-1-j) (by omega) (by omega)]
        simp [evalPair]
    rw [hz,positive_even (a:=n) (b:=t+1) (by omega) (by omega)]
    simp

-- Use one base-R digit for each distribution of the number of cuts.
-- A diagonal lives in a single natural number. Multiplication then
-- accumulates every split on the two diagonals at once.
def radix : ℕ := base ^ 200

def pack (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  addUp (fun j => f j <<< (6400*j)) n

def lane (z i : ℕ) : ℕ := (z >>> (6400*i)) % radix

def firstRow (m : ℕ) : ℕ :=
  pack (fun k => (db k (m-k)).1) m

def positiveRow (m : ℕ) : ℕ :=
  pack (fun k => if k = 0 then 0 else (db k (m-k)).1) m

def rightRow (b m : ℕ) : ℕ :=
  pack (fun r => if r = 0 then 0 else evalPair b (db r (m-r))) (m+1)

def mixed (i j : ℕ) : ℕ :=
  if i%2 = 0 ∨ j%2 = 0 then 0 else
  Nat.casesOn (1+i) 0 fun a => Nat.casesOn (1+j) 0 fun b =>
  (if (db 0 a).1 = 0 then 0 else (db 0 a).1 * rightRow 0 b) + positiveRow a * rightRow 1 b

def joint (m : ℕ) : ℕ :=
  firstRow m + addUp (fun i => mixed (i+1) (m-2-i)) (m-1)

def piece (z n : ℕ) := (base * lane z n) &&& brush (n+2)

def testValue (m z n : ℕ) : Bool :=
  let t := m-n
  let v := db n t
  (v.1 == (match n with
    | 0 => catCheck db t
    | k+1 => if m % 2 = 0 then 0 else piece z k)) && (v.2 == cumulative n v.1)

def auditValue (m : ℕ) : Bool :=
  checkAll (testValue m (joint m)) (m+1)

def smallAt (m n : ℕ) : Bool :=
  let v := db n (m-n)
  decide (v.1 < base^(n+1) ∧ v.2 < base^(n+1))

def checkSizes (m : ℕ) : Bool :=
  checkAll (smallAt m) (m+1)

private lemma shift_radix (i : ℕ) : 2^(6400*i) = radix^i := by
  exact (Nat.pow_mul 2 6400 i).trans (congrArg (fun r : ℕ => r^i) (Nat.pow_mul 2 32 200))

private lemma pack_eq (f : ℕ → ℕ) (m : ℕ) :
    pack f m = ∑ k ∈ range m, f k * radix^k := by
  simp only [pack,addUp_eq,Nat.shiftLeft_eq,shift_radix]

private lemma unpack {m i : ℕ} (hi : i < m) (f : ℕ → ℕ)
    (h : ∀ k < m, f k < radix) :
    lane (∑ k ∈ range m, f k * radix^k) i = f i := by
  simp only [lane, Nat.shiftRight_eq_div_pow, shift_radix]
  induction m generalizing f i with
  | zero => omega
  | succ m ih =>
    let z := ∑ k ∈ range m, f (k+1) * radix^k
    have decomp : ∑ k ∈ range (m+1), f k * radix^k = f 0 + radix*z := by
      rw [sum_range_succ', pow_zero, mul_one, add_comm, show
        radix*z = ∑ k ∈ range m, radix*(f (k+1)*radix^k) from mul_sum ..]
      congr 1
      exact sum_congr rfl fun _ _ => by rw [pow_succ]; ring
    rw [decomp]
    have h0 := h 0 (by omega)
    cases i with
    | zero => rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt h0, zero_add]
      exact ih (by omega) (fun k => f (k+1)) (fun k hk => h _ (by omega))

-- Exchange the order of summation. The row product uses the index
-- (i,k,l) whereas the combinatorial recurrence uses (n,k,j).
private lemma exchange (m : ℕ) (F : ℕ → ℕ → ℕ → ℕ) :
    (∑ i ∈ range (m-1), ∑ k ∈ range (i+1), ∑ l ∈ range (m-2-i),
      F (k+(l+1)) k (i-k)) =
    ∑ n ∈ range m, ∑ k ∈ range n, ∑ j ∈ range (m-1-n), F n k j := by
  simp_rw [sum_sigma']
  apply sum_nbij'
    (fun a => ⟨a.2.1+(a.2.2+1), a.2.1, a.1-a.2.1⟩)
    (fun b => ⟨b.2.1+b.2.2, b.2.1, b.1-1-b.2.1⟩)
  · rintro ⟨i,k,l⟩ h
    simp only [mem_sigma,mem_range] at h ⊢
    omega
  · rintro ⟨n,k,j⟩ h
    simp only [mem_sigma,mem_range] at h ⊢
    omega
  · rintro ⟨i,k,l⟩ h
    simp only [mem_sigma,mem_range] at h
    dsimp only
    rw [show k+(i-k) = i by omega, show k+(l+1)-1-k=l by omega]
  · rintro ⟨n,k,j⟩ h
    simp only [mem_sigma,mem_range] at h
    dsimp only
    rw [show k+(n-1-k+1)=n by omega, show k+j-k=j by omega]
  · exact fun _ _ => rfl

private lemma rightRow_eq (b j : ℕ) :
    rightRow b j = ∑ l ∈ range j, evalPair b (db (l+1) (j-(l+1))) * radix^(l+1) := by
  rw [rightRow, pack_eq, sum_range_succ']
  simp

private lemma mixed_eq (i j : ℕ) :
    mixed (i+1) j = (db 0 (i+1)).1 * rightRow 0 j + positiveRow (i+1) * rightRow 1 j := by
  unfold mixed
  split
  next h =>
    rcases h with h|h
    · have p : positiveRow (i+1) = 0 := by
        rw [positiveRow, pack_eq]
        apply sum_eq_zero
        intro k hk
        have hk := mem_range.mp hk
        have he : k+(i+1-k) = i+1 := by omega
        rw [positive_even (by omega) (by rw [he]; exact h)]
        simp
      rw [positive_even (by omega) (by omega), p, zero_mul, zero_mul, zero_add]
    · have z (b : ℕ) : rightRow b j = 0 := by
        rw [rightRow_eq]
        apply sum_eq_zero
        intro l hl
        have hl := mem_range.mp hl
        have he : l+1+(j-(l+1)) = j := by omega
        rw [positive_even (by omega) (by rw [he]; exact h)]
        simp [evalPair]
      rw [z, z, mul_zero, mul_zero, zero_add]
  next =>
    by_cases e : (db 0 (i+1)).1 = 0 <;> simp [Nat.one_add,e]

private lemma mixed_sum (i j : ℕ) :
    mixed (i+1) j = ∑ k ∈ range (i+1), (db k (i+1-k)).1 * radix^k * rightRow k j := by
  rw [mixed_eq, positiveRow, pack_eq, sum_range_succ', sum_range_succ']
  simp only [Nat.succ_ne_zero, if_false, if_true, Nat.sub_zero,
    add_zero, pow_zero, mul_one]
  rw [sum_mul, add_comm]
  congr 1

private def raw (m n : ℕ) : ℕ :=
  (db n (m-n)).1 + ∑ k ∈ range n, ∑ j ∈ range (m-1-n),
    (db k (j+1)).1 * evalPair k (db (n-k) (m-1-n-1-j))

private lemma joint_sum (m : ℕ) :
    joint m = ∑ n ∈ range m, raw m n * radix^n := by
  rw [joint, firstRow, pack_eq, addUp_eq]
  simp only [raw,add_mul,sum_add_distrib,sum_mul]
  congr 1
  rw [← exchange m (fun n k j =>
    (db k (j+1)).1 * evalPair k (db (n-k) (m-1-n-1-j)) * radix^n)]
  apply sum_congr rfl
  intro i hi
  rw [mixed_sum]
  apply sum_congr rfl
  intro k hk
  have hk := mem_range.mp hk
  rw [rightRow_eq, mul_sum]
  apply sum_congr rfl
  intro l hl
  have hl := mem_range.mp hl
  rw [show i+1-k=i-k+1 by omega, show k+(l+1)-k=l+1 by omega,
      show m-1-(k+(l+1))-1-(i-k) = m-2-i-(l+1) by omega, pow_add]
  ring

-- Column n contributes at most one leading term and 196^2 products.
-- All entries in a product occupy at most n+2 ordinary base digits
-- together, so a sum cannot spill into the next column.
private def Fits : Prop := ∀ a b : ℕ, a+b < 196 →
    (db a b).1 < base^(a+1) ∧ (db a b).2 < base^(a+1)

private lemma below (bounds : Fits) (m : ℕ) (hm : m < 196) :
    ∀ n < m, raw m n < radix := by
  intro n hn
  have bp : 0 < base := by decide
  have small (a b : ℕ) (h : a+b < 196) : (db a b).1 ≤ base^(a+1) :=
    (bounds a b h).1.le
  have small' (a b k : ℕ) (h : a+b < 196) : evalPair k (db a b) ≤ base^(a+1) := by
    unfold evalPair
    split
    · exact (bounds a b h).1.le
    · exact (bounds a b h).2.le
  unfold raw
  have hl : (db n (m-n)).1 ≤ base^196 :=
    (small n _ (by omega)).trans (Nat.pow_le_pow_right bp (by omega))
  refine lt_of_le_of_lt (Nat.add_le_add hl
    (show _ ≤ ∑ _k ∈ range n, ∑ _j ∈ range (m-1-n), base^196 from ?_)) ?_
  · apply sum_le_sum
    intro k hk
    have hk := mem_range.mp hk
    apply sum_le_sum
    intro j hj
    have hj := mem_range.mp hj
    refine (Nat.mul_le_mul (small k (j+1) (by omega))
      (small' (n-k) (m-1-n-1-j) k (by omega))).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right bp (by omega)
  · simp only [sum_const,card_range,smul_eq_mul]
    rw [← mul_assoc, ← one_add_mul]
    calc
      _ < base * base^196 := by
        have h := Nat.mul_le_mul (show n ≤ 196 by omega) (show m-1-n ≤ 196 by omega)
        exact Nat.mul_lt_mul_of_pos_right (by unfold base; omega) (Nat.pow_pos bp)
      _ = base^197 := (pow_succ' base 196).symm
      _ ≤ radix := Nat.pow_le_pow_right bp (by decide : 197 ≤ 200)

private lemma piece_eq (bounds : Fits) (m n : ℕ) (hm : m < 196) (hn : n < m) :
    piece (joint m) n = calculate n (m-(n+1)) db := by
  rw [piece, joint_sum, unpack hn (raw m) (below bounds m hm)]
  simp only [calculate,raw,addUp_eq,show m-1-n+1=m-n by omega,
    show m-(n+1)=m-1-n by omega]

private lemma check_eq (bounds : Fits) (m n : ℕ) (hm : m < 196) (hn : n ≤ m) :
    testValue m (joint m) n = audit db n (m-n) := by
  cases n with
  | zero => rfl
  | succ k =>
    have h : (if m % 2 = 0 then 0 else piece (joint m) k) = calculate k (m-(k+1)) db := by
      split
      next he =>
        rw [← fast_eq, fast, if_pos (by omega)]
      next => exact piece_eq bounds m k hm (by omega)
    simp only [testValue, audit, h]

def groupCheck (m : ℕ) := checkSizes m && auditValue m

private lemma full_check (checks : ∀ m < 196, groupCheck m = true) :
    ∀ m < 196, diagonal db m = true := by
  have fits : Fits := by
    intro a b h
    have hs := checks (a+b) h
    rw [groupCheck,Bool.and_eq_true] at hs
    have hv : smallAt (a+b) a = true := checkAll_ok (p := smallAt (a+b)) (m := a+b+1) hs.1 (by omega)
    simpa only [smallAt, Nat.add_sub_cancel_left, decide_eq_true_eq] using hv
  intro m hm
  have hv := checks m hm
  rw [groupCheck, Bool.and_eq_true, auditValue] at hv
  have agree (l : ℕ) (hl : l ≤ m+1) : checkAll (fun n => audit db n (m-n)) l = true := by
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [checkAll, Bool.and_eq_true, ← check_eq fits m l hm (by omega)]
      exact ⟨checkAll_ok hv.2 (by omega), ih (by omega)⟩
  exact agree _ le_rfl

lemma A324918_mono : Monotone A324918 := by
  intro a b h
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right h) (by intros; omega)

lemma lower (h : ∀ m < 196, diagonal db m = true) {m n k : ℕ}
    (hm : 0 < m ∧ m < 196) (hn : m ≤ n) (hk : n < 2^k)
    (he : Nat.fib k ≤ readAnswer db m) :
    Nat.fib (Nat.log 2 n + 1) ≤ A324918 n := by
  have hl := Nat.log_lt_of_lt_pow (show n ≠ 0 by omega) hk
  rw [readAnswer_ok h hm.2] at he
  exact (Nat.fib_mono (show Nat.log 2 n+1 ≤ k by omega)).trans (he.trans (A324918_mono hn))


set_option maxRecDepth 30000 in
set_option maxHeartbeats 180000000 in
theorem extend (checked : ∀ m < 196, groupCheck m = true) (n : ℕ)
    (lo : 195 ≤ n) (hi : n ≤ 1023) :
    Nat.fib (Nat.log 2 n + 1) ≤ A324918 n := by
  exact lower (m:=195) (k:=10) (full_check checked) (by decide) lo
    (by norm_num; omega) (by decide +kernel)

private lemma blocks_ok
    (blocks : ∀ b : Fin 28, checkAll (fun i => groupCheck (b.val * 7 + i)) 7 = true) :
    ∀ m < 196, groupCheck m = true := by
  intro m hm
  have h : groupCheck (m/7 * 7 + m%7) = true :=
    checkAll_ok (blocks ⟨m/7, by omega⟩) (by omega)
  rwa [show m/7 * 7 + m%7 = m by omega] at h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 1600000000 in
private lemma checked_chunks (b : Fin 28) :
    checkAll (fun i => groupCheck (b.val * 7 + i)) 7 = true := by
  fin_cases b <;> decide +kernel

theorem complete : ∀ n : ℕ, 195 ≤ n → n ≤ 1023 →
    Nat.fib (Nat.log 2 n + 1) ≤ A324918 n :=
  extend (blocks_ok checked_chunks)

end StackParity

theorem OMA.solution : OMA.R_oeis_a324965_R1_H1_R1_H2_R1.H1 := by
  intro n lo hi
  exact StackParity.complete n (by omega) (by omega)
