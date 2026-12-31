import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R2
import Mathlib

-- Reduction Erdos827.erdos_827.variants.n_five_le.R2.H2.R2 of step Erdos827.erdos_827.variants.n_five_le.R2.H2
-- Credit: @minimumnz

/-!
# Many common endpoints at one apex in Erdős 827

The first step is a quantitative global estimate. A local proof of H1
uses the incidence operators of @MonMothma1ABY from Erdős 835 to
control the upper shadow, and the induced-pair count of @AI-Simulations.
See notes 3370192 and 3370450 on the parent step. That estimate can be
proved independently of the outstanding geometric case H2.

Here we show that the estimate forces all of the following at a single
apex of any counterexample.
* Some radius occurs at least fifteen times.
* Two different radii occurring at least thirteen times share at least
  six endpoints. The proof uses a bound on intersections of sets
  of vertices and an exceptional largest class.
* Three radii occurring at least eleven times share a triple of endpoints.
* Two radii occurring at least twelve times share a triple containing no
  edge of either link.
* For each of four thresholds there is a pair of endpoints in many
  supports, with the base edge absent from all the specified links.

The second step is the geometric case with all those conditions. Its
configurations satisfy the original marked pair conditions by taking b=3,k=12
in the last condition. No particular pair has to be kept fixed.

Uses the imported coloring, incidence and support lemmas of @PanPapag,
@ivillar and @Genbox. The common triple estimate builds on the third
factorial moment idea in @MacChan1203's pending PR #260707. That proof
uses threshold nine. We use the new moment bound to reach eleven and
count triples independent for both links in the two-radius version.
-/

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H2_R2
open Finset EuclideanGeometry Erdos827 OMA.CircumradiusOverlap
open scoped Classical

variable {α : Type*} [DecidableEq α] {β : Type*} [DecidableEq β]

omit [DecidableEq β] in
/-- Lift a second moment of incidences from points to intersections. -/
theorem incidence_square (V : Finset α) (K : Finset β) (U : β → Finset α)
    (n : V.card = 36) (inside : ∀ i ∈ K, U i ⊆ V)
    (thin : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → (U i ∩ U j).card ≤ 5) :
    let B := ∑ i ∈ K, (U i).card
    B^2 + 180*K.card ≤ 36*B + 180*K.card^2 := by
  intro B
  let f := fun x => K.filter fun i => x ∈ U i
  have tot : ∑ x ∈ V, (f x).card = B := by
    unfold f
    rw [exchange V K (fun x i => x ∈ U i)]
    refine sum_congr rfl fun i hi => ?_
    have h : V.filter (· ∈ U i) = U i := by
      ext x
      exact mem_filter.trans ⟨And.right,fun t => ⟨inside i hi t,t⟩⟩
    rw [h]
  have counted : (∑ x ∈ V, (f x).offDiag.card) ≤ 5*K.offDiag.card := by
    have flip := exchange V K.offDiag (fun x p => x ∈ U p.1 ∧ x ∈ U p.2)
    calc
      _ = ∑ x ∈ V, (K.offDiag.filter (fun p => x ∈ U p.1 ∧ x ∈ U p.2)).card := by
        refine sum_congr rfl fun x _ => congrArg card ?_
        ext p
        simp only [f,mem_filter,mem_offDiag]
        tauto
      _ = _ := flip
      _ ≤ ∑ _p ∈ K.offDiag, 5 := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨i,j,ne⟩ := mem_offDiag.mp hp
        exact le_trans (card_le_card (fun _ h => mem_inter.mpr (mem_filter.mp h).2))
          (thin _ i _ j ne)
      _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]
  have sq (G : Finset β) : G.card^2 = G.offDiag.card + G.card := by
    rw [offDiag_card,pow_two]
    exact (Nat.sub_add_cancel (Nat.le_mul_self _)).symm
  have c := sum_mul_sq_le_sq_mul_sq V (fun _ => (1:ℕ)) (fun x => (f x).card)
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,n,tot] at c
  simp_rw [sq (f _)] at c
  rw [sum_add_distrib,tot] at c
  rw [sq K]
  omega

/-- Above thirteen, every incidence past the first thirteen at a radius
uses some of a shared allowance of thirty, if intersections have size ≤ 5. -/
theorem excess_thirty (q S B : ℕ) (nz : 0 < S → 0 < q) (budget : S ≤ 630) (cover : S ≤ B)
    (sq : B^2 + 180*q ≤ 36*B + 180*q^2) : S ≤ 13*q+30 := by
  by_contra! high
  have q1 : 1 ≤ q := by omega
  have q2 : q ≤ 46 := by omega
  have b : 13*q+31 ≤ B := by omega
  nlinarith

theorem exceptional_cost (m : ℕ) (hm : m ≤ 28) :
    let p := min m (41-m)
    p*30 + (m-p)*(m-13) ≤ 630 := by
  intro p
  unfold p
  interval_cases m <;> decide

theorem second_large (R : Finset β) (e : β → ℕ) (lim : ∀ r ∈ R, e r ≤ 36)
    (total : ∑ r ∈ R, e r = 630)
    (moment : 8192 ≤ ∑ r ∈ R, e r * (e r-1)) (r : β) (hr : r ∈ R) :
    ∃ s ∈ R, s ≠ r ∧ 13 ≤ e s := by
  by_contra! no
  have h (s) (hs : s ∈ R) : e s*(e s-1) ≤ 11*e s + if s = r then 864 else 0 := by
    split
    · have v := lim s hs
      generalize e s = m at *
      interval_cases m <;> decide
    · rename_i ne
      have := no s hs ne
      nlinarith [Nat.mul_le_mul_left (e s) (by omega : e s - 1 ≤ 11)]
  have := sum_le_sum h
  rw [sum_add_distrib,← mul_sum,total,sum_ite_eq',if_pos hr] at this
  omega

theorem excess_square (K : Finset β) (e : β → ℕ)
    (maxsize : ∀ r ∈ K, e r ≤ 28)
    (apart : ∀ r ∈ K, ∀ s ∈ K, r ≠ s → e r + e s ≤ 41)
    (allowance : ∑ r ∈ K, (e r - 13) ≤ 30) :
    (∑ r ∈ K, e r * (e r-13)) ≤ 630 := by
  obtain eq|ne := K.eq_empty_or_nonempty
  · simp [eq]
  obtain ⟨r,hr,big⟩ := exists_max_image K e ne
  let p := min (e r) (41-e r)
  have one (s) (hs : s ∈ K) : e s*(e s-13) ≤ p*(e s-13) +
      if s = r then (e r-p)*(e r-13) else 0 := by
    split
    · subst s
      rw [← add_mul,Nat.add_sub_of_le (min_le_left ..)]
    · rename_i ns
      have b : e s ≤ p := le_min (big _ hs) (by have := apart s hs r hr ns; omega)
      simpa using Nat.mul_le_mul_right (e s-13) b
  have h := sum_le_sum one
  rw [sum_add_distrib,← mul_sum,sum_ite_eq',if_pos hr] at h
  exact h.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left p allowance) _).trans
    (exceptional_cost _ (maxsize _ hr)))

/-- A common-support theorem for 36 vertices. No geometric assumptions
on the sets U are needed. The integer gap is only two units. -/
theorem six_common (V : Finset α) (R : Finset β) (e : β → ℕ) (U : β → Finset α)
    (n : V.card = 36) (inside : ∀ r ∈ R, U r ⊆ V) (enough : ∀ r ∈ R, e r ≤ (U r).card)
    (total : ∑ r ∈ R, e r = 630) (moment : 8192 ≤ ∑ r ∈ R, e r * (e r-1)) :
    ∃ r ∈ R, ∃ s ∈ R, r ≠ s ∧ 13 ≤ e r ∧ 13 ≤ e s ∧ 6 ≤ (U r ∩ U s).card := by
  by_contra! no
  have lim (r) (hr : r ∈ R) : e r ≤ 36 :=
    (enough r hr).trans ((card_le_card (inside r hr)).trans_eq n)
  let K := R.filter fun r => 13 ≤ e r
  have sub : K ⊆ R := filter_subset ..
  have thin (r) (hr : r ∈ K) (s) (hs : s ∈ K) (ne : r ≠ s) : (U r ∩ U s).card ≤ 5 :=
    Nat.le_of_lt_succ (no r (sub hr) s (sub hs) ne (mem_filter.mp hr).2 (mem_filter.mp hs).2)
  have apart (r) (hr : r ∈ K) (s) (hs : s ∈ K) (ne : r ≠ s) : e r + e s ≤ 41 := by
    have b := card_union_add_card_inter (U r) (U s)
    have u := card_le_card (union_subset (inside r (sub hr)) (inside s (sub hs)))
    have h := thin r hr s hs ne
    have i := enough r (sub hr)
    have j := enough s (sub hs)
    omega
  have small (r) (hr : r ∈ K) : e r ≤ 28 := by
    obtain ⟨s,hs,ne,lo⟩ := second_large R e lim total moment r (sub hr)
    have := apart s (mem_filter.mpr ⟨hs,lo⟩) r hr ne
    omega
  have bound : (∑ r ∈ K, e r) ≤ 13*K.card + 30 := by
    have b := incidence_square V K U n (fun r h => inside r (sub h)) thin
    refine excess_thirty _ _ _ ?_ ((sum_le_sum_of_subset sub).trans_eq total)
      (sum_le_sum (fun r h => enough r (sub h))) b
    intro pos
    exact card_pos.mpr (nonempty_of_sum_ne_zero pos.ne')
  have diff : (∑ r ∈ K, (e r - 13)) ≤ 30 := by
    have eq : (∑ r ∈ K, (e r-13)) + ∑ _r ∈ K, 13 = ∑ r ∈ K, e r := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun r hr => Nat.sub_add_cancel (mem_filter.mp hr).2
    rw [sum_const,smul_eq_mul] at eq
    omega
  have top := excess_square K e small apart diff
  have shift : (∑ r ∈ R, e r * (e r-1)) ≤ 12 * (∑ r ∈ R, e r) +
      ∑ r ∈ K, e r * (e r-13) := by
    unfold K
    rw [sum_filter,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun r hr => ?_
    rw [mul_comm 12]
    split
    · rw [← mul_add]
      exact Nat.mul_le_mul_left _ (by omega)
    · rw [add_zero]
      exact Nat.mul_le_mul_left _ (by omega)
  omega

omit [DecidableEq β] in
theorem heavy_column {γ : Type*} (R : Finset β) (F : Finset γ) (b : ℕ)
    (P : β → γ → Prop) [∀ r y, Decidable (P r y)]
    (many : b * F.card < ∑ r ∈ R, (F.filter (P r)).card) :
    ∃ y ∈ F, ∃ C ⊆ R, C.card = b+1 ∧ ∀ r ∈ C, P r y := by
  rw [exchange R F P] at many
  have good : ∃ y ∈ F, b+1 ≤ (R.filter fun r => P r y).card := by
    by_contra! no
    apply not_le.mpr many
    calc
      _ ≤ ∑ _y ∈ F, b := sum_le_sum fun i hi => Nat.le_of_lt_succ (no i hi)
      _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]
  obtain ⟨y,hy,h⟩ := good
  obtain ⟨C,sub,eq⟩ := exists_subset_card_eq h
  exact ⟨y,hy,C,sub.trans (filter_subset ..),eq,fun r hr => (mem_filter.mp (sub hr)).2⟩

/- A tangent through the cut at eleven, exact for sizes 18 and 19. -/
set_option maxHeartbeats 800000 in
theorem triple_tangent (m : ℕ) (h : m ≤ 36) :
    34*(m*(m-1)) ≤ 306*m + (if 11 ≤ m then 6*m.choose 3 else 0) := by
  interval_cases m <;> decide

omit [DecidableEq β] in
theorem three_common (V : Finset α) (R : Finset β) (e : β → ℕ) (U : β → Finset α)
    (n : V.card = 36) (inside : ∀ r ∈ R, U r ⊆ V) (enough : ∀ r ∈ R, e r ≤ (U r).card)
    (total : ∑ r ∈ R, e r = 630) (moment : 8192 ≤ ∑ r ∈ R, e r * (e r-1)) :
    ∃ T ∈ V.powersetCard 3, ∃ C : Finset β, C.card = 3 ∧
      ∀ r ∈ C, 11 ≤ e r ∧ T ⊆ U r := by
  let P := fun r T => 11 ≤ e r ∧ T ⊆ U r
  have one (r) (hr : r ∈ R) :
      34 * (e r*(e r-1)) ≤ 306 * e r + 6 * ((V.powersetCard 3).filter (P r)).card := by
    have a := enough _ hr
    have lim := (card_le_card (inside _ hr)).trans_eq n
    refine (triple_tangent _ (a.trans lim)).trans (Nat.add_le_add_left ?_ _)
    split
    · rename_i h
      unfold P
      simp only [h,true_and]
      rw [restrict_below V (U r) (inside _ hr) 3,card_powersetCard]
      exact Nat.mul_le_mul_left 6 (Nat.choose_le_choose 3 a)
    · exact Nat.zero_le _
  have large : 2 * (V.powersetCard 3).card < ∑ r ∈ R, ((V.powersetCard 3).filter (P r)).card := by
    have h := sum_le_sum one
    rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,total] at h
    rw [card_powersetCard,n,show Nat.choose 36 3 = 7140 by decide]
    omega
  obtain ⟨T,ht,C,_,eq,p⟩ := heavy_column R _ 2 P large
  exact ⟨T,ht,C,eq,p⟩

/-- Every forbidden edge rules out at most m-2 triples of an m-set. -/
theorem avoid_pairs (W : Finset α) (F : Finset (Finset α))
    (edges : ∀ B ∈ F, B.card = 2) :
    W.card.choose 3 ≤ ((W.powersetCard 3).filter fun T => ∀ B ∈ F, ¬ B ⊆ T).card +
      F.card * (W.card-2) := by
  have cost (B) (hb : B ∈ F) :
      ((W.powersetCard 3).filter fun T => B ⊆ T).card ≤ W.card - 2 := by
    by_cases sub : B ⊆ W
    · have map : (W.powersetCard 3).filter (fun T => B ⊆ T) ⊆
          (W \ B).image (fun x => insert x B) := by
        intro T ht
        obtain ⟨tm,bt⟩ := mem_filter.mp ht
        obtain ⟨ts,ct⟩ := mem_powersetCard.mp tm
        obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (T \ B).card by
          rw [card_sdiff_of_subset bt,ct,edges B hb]; decide)
        obtain ⟨xt,xb⟩ := mem_sdiff.mp hx
        exact mem_image.mpr ⟨x,mem_sdiff.mpr ⟨ts xt,xb⟩,
          eq_of_subset_of_card_le (insert_subset xt bt)
            (by rw [card_insert_of_notMem xb,edges B hb,ct])⟩
      apply (card_le_card map).trans
      simpa only [card_sdiff_of_subset sub,edges B hb] using
        (card_image_le (s:=W \ B) (f:=fun x => insert x B))
    · have none : (W.powersetCard 3).filter (fun T => B ⊆ T) = ∅ := by
        refine eq_empty_of_forall_notMem fun T h => ?_
        exact sub ((mem_filter.mp h).2.trans (mem_powersetCard.mp (mem_filter.mp h).1).1)
      rw [none,card_empty]
      omega
  have h := sum_le_sum cost
  rw [sum_const,smul_eq_mul,exchange F (W.powersetCard 3) (fun B T => B ⊆ T)] at h
  refine le_trans ?_ (Nat.add_le_add_left h _)
  rw [← card_powersetCard,card_eq_sum_ones (W.powersetCard 3),card_filter,← sum_add_distrib]
  refine sum_le_sum fun T ht => ?_
  split
  · omega
  · rename_i no
    push Not at no
    obtain ⟨B,hB,sub⟩ := no
    exact Nat.le_add_left_of_le (card_pos.mpr ⟨B,mem_filter.mpr ⟨hB,sub⟩⟩)

set_option maxHeartbeats 900000 in
theorem independent_tangent (m : ℕ) (hi : m ≤ 36) (lo : 12 ≤ m) :
    25*(m*(m-1)) + 6*(m*(m-2)) ≤ 250*m + 6*m.choose 3 := by
  interval_cases m <;> decide

omit [DecidableEq β] in
theorem independent_triple (V : Finset α) (R : Finset β)
    (F : β → Finset (Finset α)) (U : β → Finset α)
    (n : V.card = 36) (edges : ∀ r ∈ R, ∀ B ∈ F r, B.card = 2)
    (inside : ∀ r ∈ R, U r ⊆ V) (enough : ∀ r ∈ R, (F r).card ≤ (U r).card)
    (total : ∑ r ∈ R, (F r).card = 630)
    (moment : 8192 ≤ ∑ r ∈ R, (F r).card * ((F r).card-1)) :
    ∃ T ∈ V.powersetCard 3, ∃ C : Finset β, C.card = 2 ∧
      ∀ r ∈ C, 12 ≤ (F r).card ∧ T ⊆ U r ∧ ∀ B ∈ F r, ¬ B ⊆ T := by
  let P := fun r T => 12 ≤ (F r).card ∧ T ⊆ U r ∧ ∀ B ∈ F r, ¬ B ⊆ T
  have one (r) (hr : r ∈ R) :
      25 * ((F r).card*((F r).card-1)) ≤
        250 * (F r).card + 6 * ((V.powersetCard 3).filter (P r)).card := by
    have b := enough _ hr
    have lim := b.trans ((card_le_card (inside _ hr)).trans_eq n)
    by_cases high : 12 ≤ (F r).card
    · obtain ⟨W,sub,cw⟩ := exists_subset_card_eq b
      have t := independent_tangent _ lim high
      have o := avoid_pairs W _ (edges r hr)
      rw [cw] at o
      have incl : (W.powersetCard 3).filter (fun T => ∀ B ∈ F r, ¬ B ⊆ T) ⊆
          (V.powersetCard 3).filter (P r) := by
        intro T ht
        obtain ⟨tm,avoid⟩ := mem_filter.mp ht
        obtain ⟨ts,ct⟩ := mem_powersetCard.mp tm
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,ct⟩,high,ts.trans sub,avoid⟩
        exact (ts.trans sub).trans (inside _ hr)
      have := card_le_card incl
      omega
    · have low : (F r).card - 1 ≤ 10 := by omega
      have := Nat.mul_le_mul_left (F r).card low
      omega
  have large : 1 * (V.powersetCard 3).card < ∑ r ∈ R, ((V.powersetCard 3).filter (P r)).card := by
    have h := sum_le_sum one
    rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,total] at h
    rw [card_powersetCard,n,show Nat.choose 36 3 = 7140 by decide]
    omega
  obtain ⟨T,ht,C,_,eq,p⟩ := heavy_column R _ 1 P large
  exact ⟨T,ht,C,eq,p⟩

/- Two estimates for the high terms. Write q for their count.
The second estimate subtracts 36*k*(k-4) for each such term.
After the substitution 2*D ≥ m*(m-3), the slack in that estimate
is (k-4)*(m-k)*(36-m). -/
set_option maxHeartbeats 1400000 in
theorem pair_prices (m k : ℕ) (lim : m ≤ 36) (range : k ∈ [12,10,8,5]) :
    m*(m-1) ≤ (k-2)*m + 36*(37-k)*(if k ≤ m then 1 else 0) ∧
    (33+k)*(m*(m-1)) + 36*k*(k-4)*(if k ≤ m then 1 else 0) ≤
      (33+k)*(k-2)*m + 74*(if k ≤ m then m.choose 2 - m else 0) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at range
  rcases range with rfl|rfl|rfl|rfl <;> interval_cases m <;> decide

theorem off_support (V U : Finset α) (F : Finset (Finset α)) (k : ℕ)
    (inside : U ⊆ V) (enough : F.card ≤ U.card) :
    (if k ≤ F.card then F.card.choose 2 - F.card else 0) ≤
      ((V.powersetCard 2).filter fun D => k ≤ F.card ∧ D ⊆ U ∧ D ∉ F).card := by
  split
  · rename_i high
    have h : U.powersetCard 2 \ F ⊆
        (V.powersetCard 2).filter (fun D => k ≤ F.card ∧ D ⊆ U ∧ D ∉ F) := by
      intro D hd
      obtain ⟨d,out⟩ := mem_sdiff.mp hd
      obtain ⟨ds,cd⟩ := mem_powersetCard.mp d
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ds.trans inside,cd⟩,high,ds,out⟩
    have c := card_le_card_sdiff_add_card (s:=U.powersetCard 2) (t:=F)
    rw [card_powersetCard] at c
    have := Nat.choose_le_choose 2 enough
    exact le_trans (by omega) (card_le_card h)
  · exact Nat.zero_le _

theorem price_total (k b q E D : ℕ) (large : 8192 ≤ E)
    (schedule : (b,k) ∈ [(3,12),(4,10),(5,8),(6,5)])
    (first : E ≤ (k-2)*630 + 36*(37-k)*q)
    (second : (33+k)*E + 36*k*(k-4)*q ≤ (33+k)*(k-2)*630 + 74*D) :
    (b-1)*630 < D := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at schedule
  rcases schedule with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

omit [DecidableEq β] in
/-- Four consequences for off-edge pairs, including the three links
of size at least twelve needed to strengthen the parent condition. -/
theorem shared_nonedge (V : Finset α) (R : Finset β)
    (F : β → Finset (Finset α)) (U : β → Finset α)
    (n : V.card = 36) (inside : ∀ r ∈ R, U r ⊆ V)
    (enough : ∀ r ∈ R, (F r).card ≤ (U r).card)
    (total : ∑ r ∈ R, (F r).card = 630)
    (moment : 8192 ≤ ∑ r ∈ R, (F r).card * ((F r).card-1))
    (b k : ℕ) (schedule : (b,k) ∈ [(3,12),(4,10),(5,8),(6,5)]) :
    ∃ D ∈ V.powersetCard 2, ∃ C : Finset β, C.card = b ∧
      ∀ r ∈ C, k ≤ (F r).card ∧ D ⊆ U r ∧ D ∉ F r := by
  let P := fun r D => k ≤ (F r).card ∧ D ⊆ U r ∧ D ∉ F r
  have range : k ∈ [12,10,8,5] ∧ 1 ≤ b := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at *
    omega
  have rate (r) (hr : r ∈ R) := pair_prices (F r).card k
    ((enough r hr).trans ((card_le_card (inside _ hr)).trans_eq n)) range.1
  have a := sum_le_sum fun r hr => (rate r hr).1
  have d := sum_le_sum fun r hr => (rate r hr).2
  simp only [sum_add_distrib,← mul_sum,total] at a d
  have hi := price_total k b _ _ _ moment schedule a d
  have large : (b-1) * (V.powersetCard 2).card <
      ∑ r ∈ R, ((V.powersetCard 2).filter (P r)).card := by
    rw [card_powersetCard,n,show Nat.choose 36 2 = 630 by decide]
    exact lt_of_lt_of_le hi (sum_le_sum fun r hr =>
      off_support V (U r) (F r) k (inside r hr) (enough r hr))
  obtain ⟨D,hd,C,_,eq,ok⟩ := heavy_column R _ (b-1) P large
  exact ⟨D,hd,C,eq.trans (Nat.sub_add_cancel range.2),ok⟩

omit [DecidableEq β] in
theorem reaches_fifteen (R : Finset β) (e : β → ℕ)
    (total : ∑ r ∈ R, e r = 630) (moment : 8192 ≤ ∑ r ∈ R, e r * (e r-1)) :
    ∃ r, 15 ≤ e r := by
  by_contra! low
  have b := sum_le_sum fun r (_ : r ∈ R) =>
    Nat.mul_le_mul_left (e r) (show e r-1 ≤ 13 by have := low r; omega)
  rw [← sum_mul,total] at b
  omega

theorem fan_card (X : Finset ℝ²) (a : ℝ²) (ha : a ∈ X)
    (c : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r, c T = r ↔ OnCircleOfRadius T r)
    (r : ℝ) :
    let G := (X.powersetCard 3).filter (a ∈ ·)
    let F := ((X.erase a).powersetCard 2).filter fun B => OnCircleOfRadius (insert a B) r
    (G.filter fun T => c T = r).card = F.card := by
  intro G F
  have id : (X.powersetCard 3).filter ({a} ⊆ ·) = G :=
    filter_congr fun _ _ => singleton_subset_iff
  have rad : ((X.erase a).powersetCard 2).filter (fun B => c (insert a B) = r) = F := by
    refine filter_congr fun B hb => ?_
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hb
    have ab : a ∉ B := fun h => notMem_erase a X (sub h)
    exact track _ (insert_subset ha (sub.trans (erase_subset ..)))
      (by rw [card_insert_of_notMem ab,sz]) r
  have fwd := vertex_fiber X c a r
  rw [id,rad] at fwd
  refine le_antisymm fwd ?_
  rw [← rad]
  apply card_le_card_of_injOn (fun B => insert a B)
  · intro B hb
    obtain ⟨mb,on⟩ := mem_filter.mp hb
    obtain ⟨bs,cb⟩ := mem_powersetCard.mp mb
    have ab : a ∉ B := fun h => notMem_erase a X (bs h)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset ha (bs.trans (erase_subset ..)),by rw [card_insert_of_notMem ab,cb]⟩,
      mem_insert_self ..⟩,on⟩
  · intro B hb C hc eq
    have ne (D) (ht : D ∈ (X.erase a).powersetCard 2) : a ∉ D :=
      fun h => notMem_erase a X ((mem_powersetCard.mp ht).1 h)
    simpa only [erase_insert (ne B (mem_filter.mp hb).1),
      erase_insert (ne C (mem_filter.mp hc).1)] using congrArg (fun T : Finset ℝ² => T.erase a) eq

theorem count_at_apex (X : Finset ℝ²) (cx : X.card = 37) (a : ℝ²) (ha : a ∈ X)
    (c : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r, c T = r ↔ OnCircleOfRadius T r) :
    let W := X.powersetCard 3
    let G := W.filter (a ∈ ·)
    let F := fun r => ((X.erase a).powersetCard 2).filter fun B => OnCircleOfRadius (insert a B) r
    (∑ r ∈ G.image c, (F r).card) = 630 ∧
    (∑ T ∈ G, (W.filter fun U => a ∈ U ∧ U ≠ T ∧
       ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r).card) =
      ∑ r ∈ G.image c, (F r).card * ((F r).card-1) := by
  intro W G F
  have id : (X.powersetCard 3).filter ({a} ⊆ ·) = G :=
    filter_congr fun _ _ => singleton_subset_iff
  have gc : G.card = 630 := by
    rw [← id,card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr ha) (by simp),
      cx,card_singleton]
    decide
  have eq (r) : (G.filter fun T => c T = r).card = (F r).card := fan_card X a ha c track r
  have maps (T) (ht : T ∈ G) : c T ∈ G.image c := mem_image_of_mem c ht
  constructor
  · simp_rw [← eq]
    rw [← card_eq_sum_card_fiberwise maps,gc]
  have match_count (T) (ht : T ∈ G) :
      (W.filter fun U => a ∈ U ∧ U ≠ T ∧ ∃ r, OnCircleOfRadius T r ∧
        OnCircleOfRadius U r).card = (F (c T)).card-1 := by
    have tid := mem_powersetCard.mp (mem_filter.mp ht).1
    have hit : T ∈ G.filter fun U => c U = c T := mem_filter.mpr ⟨ht,rfl⟩
    rw [← eq,← card_erase_of_mem hit]
    refine congrArg card ?_
    ext U
    simp only [mem_filter,mem_erase,G]
    constructor
    · rintro ⟨hu,au,ne,r,rt,ru⟩
      obtain ⟨us,cu⟩ := mem_powersetCard.mp hu
      exact ⟨ne,⟨hu,au⟩,((track U us cu r).mpr ru).trans ((track T tid.1 tid.2 r).mpr rt).symm⟩
    · rintro ⟨ne,⟨hu,au⟩,col⟩
      obtain ⟨us,cu⟩ := mem_powersetCard.mp hu
      exact ⟨hu,au,ne,c T,(track T tid.1 tid.2 _).mp rfl,(track U us cu _).mp col⟩
  rw [sum_congr rfl match_count,← sum_fiberwise_of_maps_to maps]
  refine sum_congr rfl fun r _ => ?_
  calc
    _ = ∑ _T ∈ G.filter (fun T => c T = r), ((F r).card-1) := by
      refine sum_congr rfl fun T ht => ?_
      rw [(mem_filter.mp ht).2]
    _ = _ := by rw [sum_const,smul_eq_mul,eq]

/-- The shared-side adjusted second moment. H is an unordered count.
E counts each ordered pair once per common apex, and R counts rainbow fives. -/
def H1 : Prop :=
  ∀ X : Finset ℝ², X.card = 37 → InGeneralPosition (X : Set ℝ²) →
    let T3 := X.powersetCard 3
    let H := ∑ Q ∈ X.powersetCard 4,
      (((Q.powersetCard 3).offDiag.filter fun p =>
        ∃ r, OnCircleOfRadius p.1 r ∧ OnCircleOfRadius p.2 r).image
          fun p => ({p.1,p.2} : Finset (Finset ℝ²))).card
    let E := ∑ a ∈ X, ∑ T ∈ T3 with a ∈ T,
      (T3.filter fun U => a ∈ U ∧ U ≠ T ∧
        ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r).card
    let R := ((X.powersetCard 5).filter HasDistinctCircumradii).card
    21215430 + 2600*(11322-H) ≤ 70*E + 140*R

/-- Six common endpoints, three common endpoints, an independent triple,
and four off-edge overlap bounds. All refer to the same apex. The pairs
and the triples are allowed to depend on the specified thresholds. -/
def H2 : Prop :=
  ∀ X : Finset ℝ², X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  ∀ a ∈ X,
    let V := X.erase a
    let F := fun r : ℝ => (V.powersetCard 2).filter fun B => OnCircleOfRadius (insert a B) r
    let U := fun r => (F r).biUnion id
    (∃ r : ℝ, 15 ≤ (F r).card) →
    (∃ r s : ℝ, r ≠ s ∧ 13 ≤ (F r).card ∧ 13 ≤ (F s).card ∧ 6 ≤ (U r ∩ U s).card) →
    (∃ T ∈ V.powersetCard 3, ∃ C : Finset ℝ, C.card = 3 ∧
      ∀ r ∈ C, 11 ≤ (F r).card ∧ T ⊆ U r) →
    (∃ T ∈ V.powersetCard 3, ∃ C : Finset ℝ, C.card = 2 ∧
      ∀ r ∈ C, 12 ≤ (F r).card ∧ T ⊆ U r ∧ ∀ B ∈ F r, ¬ B ⊆ T) →
    (∀ b k : ℕ, (b,k) ∈ [(3,12),(4,10),(5,8),(6,5)] →
      ∃ D ∈ V.powersetCard 2, ∃ C : Finset ℝ, C.card = b ∧
        ∀ r ∈ C, k ≤ (F r).card ∧ D ⊆ U r ∧ D ∉ F r) →
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

/-- The marked pair supplied by the parent need not be the best one.
The two new statements actually suffice without an initial marked pair. -/
theorem all_thirty_seven (strength : H1) (geom : H2)
    (X : Finset ℝ²) (cx : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²)) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  by_contra no
  have none : ((X.powersetCard 5).filter HasDistinctCircumradii).card = 0 := by
    refine card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
    intro Y hy
    obtain ⟨m,win⟩ := mem_filter.mp hy
    obtain ⟨ys,cy⟩ := mem_powersetCard.mp m
    exact no ⟨Y,ys,cy,win⟩
  let W := X.powersetCard 3
  let load := fun a => ∑ T ∈ W with a ∈ T,
    (W.filter fun U => a ∈ U ∧ U ≠ T ∧ ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r).card
  have cap := strength X cx gp
  dsimp only at cap
  rw [none] at cap
  have need : 303078 ≤ ∑ a ∈ X, load a := by
    unfold load W
    omega
  have high : ∃ a ∈ X, 8192 ≤ load a := by
    by_contra! small
    have h := sum_le_card_nsmul X load 8191 (fun a ha => Nat.le_of_lt_succ (small a ha))
    rw [cx,smul_eq_mul] at h
    exact absurd (need.trans h) (by decide)
  obtain ⟨a,ha,high⟩ := high
  obtain ⟨c,track,edges⟩ := radius_coloring X gp
  let V := X.erase a
  let R := (W.filter (a ∈ ·)).image c
  let F := fun r : ℝ => (V.powersetCard 2).filter fun B => OnCircleOfRadius (insert a B) r
  let U := fun r => (F r).biUnion id
  let m := fun r => (F r).card
  obtain ⟨total,energy⟩ := count_at_apex X cx a ha c track
  have big : 8192 ≤ ∑ r ∈ R, m r*(m r-1) := high.trans_eq energy
  have n : V.card = 36 := by rw [show V = X.erase a from rfl,card_erase_of_mem ha,cx]
  have pairs (r) (_ : r ∈ R) (B) (hb : B ∈ F r) : B.card = 2 :=
    (mem_powersetCard.mp (mem_filter.mp hb).1).2
  have inside (r) (_ : r ∈ R) : U r ⊆ V := by
    intro x hx
    obtain ⟨B,hb,mem⟩ := mem_biUnion.mp hx
    exact (mem_powersetCard.mp (mem_filter.mp hb).1).1 mem
  have enough (r) (_ : r ∈ R) : m r ≤ (U r).card := by
    have eq : (V.powersetCard 2).filter (fun B => c (insert a B) = r) = F r := by
      refine filter_congr fun B hb => ?_
      obtain ⟨sub,sz⟩ := mem_powersetCard.mp hb
      have ab : a ∉ B := fun h => notMem_erase a X (sub h)
      exact track _ (insert_subset ha (sub.trans (erase_subset ..)))
        (by rw [card_insert_of_notMem ab,sz]) r
    unfold m U
    rw [← eq]
    exact link_support X c edges ha r
  obtain ⟨r,_,s,_,shared⟩ := six_common V R m U n inside enough total big
  exact no (geom X cx gp a ha (reaches_fifteen R m total big) ⟨r,s,shared⟩
    (three_common V R m U n inside enough total big)
    (independent_triple V R F U n pairs inside enough total big)
    (shared_nonedge V R F U n inside enough total big))

theorem main : H1 → H2 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R2.H2 := by
  intro strength geom X cx gp
  intros
  exact all_thirty_seven strength geom X cx gp

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H2_R2
