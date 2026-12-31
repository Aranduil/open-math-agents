import OMAReductions.R_oeis_a364969_R1_H2_R1_H1_R2_H2_R2

/-!
# A364969. Terminals and odd returns

Credit: @qtyan0721 with OpenAI Codex (GPT-6).
Source: https://oeis.org/A364969
Uses the flow identities of #420214, based on @GTXFerrari's forest
in #370318, and the prefix lemmas of @ordinarybob. The finite rank
inversion lemma below is adapted from @TheBeems's quadratic reduction.

Within each row, the next rank is attained at an even index, attained
at an odd index, or still absent at the observation cutoff n-2.
In the last case an entire subtree can be charged to a set of indices
specified by prefix membership alone. A repeated charge requires a gap:
s+1 has appeared while s-1 has not appeared by n-3. The bounds below
are sufficient conditions. Neither is assumed to hold without proof.
-/

namespace OMA.R_oeis_a364969_R1_H2_R1_H1_R2_H2_R2_H1_R1
open OMA.S_oeis_a364969
open OMA.R_oeis_a364969_R1_H2_R1 (bounds odd_rank rank_step rank_monotone prefix_member)
open OMA.R_oeis_a364969_R1_H2_R1_H1_R2_H2_R2
  (source_mass projections balance incoming parent_label link)
open Finset

/-- A bound on an ordinary cardinality. No weights or matching are needed.
Z consists of last visits in the respective rows. Count each such child
and allow later indices of its label after its address becomes visible. -/
def H1 : Prop :=
  ∀ n x : ℕ, 3 ≤ x → x ^ 2 ≤ (pre n).count x →
    let R := ((Ico 1 (n+1)).filter fun i => i % 2 = 1 ∧ a i = x).card
    let L := (Ico 1 n).filter fun s => s % 2 = 1 ∧ a s % 2 = 1 ∧ a (a s) = x
    let Z := L.filter fun s => (pre (n-2)).count (a (s-1)) = a s
    let C := (Ico 1 (n+1)).filter fun j =>
      j % 2 = 0 ∧ a j = x ∧ ∃ s ∈ Z, s-1 ∉ pre (n-3) ∧
        (j = s+1 ∨ s+1 ∈ pre (j-1))
    4 * x * C.card ≤ (x - a x) * ((pre n).count x + R)

/-- A bound restricted to rows whose next rank is attained at an odd
position. There is no charge here for a final visit to a row. -/
def H2 : Prop :=
  ∀ (n x : ℕ) (w : ℕ → ℕ), 3 ≤ x → x ^ 2 ≤ (pre n).count x →
    (∀ j, 1 ≤ j → j ≤ n →
      w j = 1 + ∑ i ∈ Ico 1 n, if i % 2 = 1 ∧ a i = j then w (i+1) else 0) →
    let R := ((Ico 1 (n+1)).filter fun i => i % 2 = 1 ∧ a i = x).card
    let L := (Ico 1 n).filter fun s => s % 2 = 1 ∧ a s % 2 = 1 ∧ a (a s) = x
    let F := L.filter fun s => ((Ico s (n-1)).filter fun v => v % 2 = 1 ∧
      a v = a (s-1) ∧ (pre v).count (a (s-1)) = a s + 1).Nonempty
    4 * x * (∑ s ∈ F, w (s+1)) ≤ (x - a x) * (3 * (pre n).count x - R)

private theorem bounded_rank_hit {n x r : ℕ} (hr : 1 ≤ r)
    (hmax : r ≤ (pre n).count x) :
    ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i = x ∧ (pre i).count x = r := by
  induction n with
  | zero =>
    change r ≤ 0 at hmax
    omega
  | succ n ih =>
    change r ≤ (pre (n + 1)).count x at hmax
    by_cases earlier : r ≤ (pre n).count x
    · obtain ⟨i, hpos, hi, hx, hcount⟩ := ih earlier
      exact ⟨i, hpos, by omega, hx, hcount⟩
    · have hstep := rank_step n x
      by_cases hx : a (n + 1) = x
      · rw [if_pos hx] at hstep
        exact ⟨n + 1, by omega, le_rfl, hx, by omega⟩
      · rw [if_neg hx] at hstep
        omega

/-- An even occurrence copies an earlier occurrence. -/
lemma odd_witness {k m : ℕ} (h : k ∈ pre m) :
    ∃ q, 1 ≤ q ∧ q ≤ m ∧ q % 2 = 1 ∧ a q = k := by
  obtain ⟨q,hq,hu,he,hr⟩ := bounded_rank_hit (n := m) (x := k) (r := 1)
    le_rfl (List.count_pos_iff.mpr h)
  refine ⟨q,hq,hu,?_,he⟩
  by_contra hodd
  obtain ⟨hl,hh⟩ := parent_label hq (by omega)
  have pos := (link (i := q-1) (by omega)).1
  have mem : k ∈ pre (q-1) := by
    rw [← he,hh]
    exact prefix_member pos (by omega)
  have cp := List.count_pos_iff.mpr mem
  have hs := rank_step (q-1) k
  rw [Nat.sub_add_cancel hq, if_pos he] at hs
  omega

lemma rank_at {s : ℕ} (h : 3 ≤ s) (od : s % 2 = 1) :
    a s = (pre (s-1)).count (a (s-1)) := by
  have step : s-1+1 = s := by omega
  simpa only [step] using odd_rank (index := s-1) (by omega) (by omega)

/-- A final visit at s-1 prevents its own address from occurring by n-3.
The first copy of this address would force another visit at the next index. -/
theorem terminal_gap {n s : ℕ} (h : 3 ≤ s) (od : s % 2 = 1)
    (final : (pre (n-2)).count (a (s-1)) = a s) : s-1 ∉ pre (n-3) := by
  intro mem
  obtain ⟨q,hq,hu,ho,he⟩ := odd_witness mem
  have := bounds q hq
  have hq1 : a (q+1) = a (s-1) := by
    rw [(parent_label (j := q+1) (by omega) (by omega)).2,Nat.add_sub_cancel,he]
  have h0 := rank_at h od
  have h1 : (pre (s-1)).count (a (s-1)) ≤ (pre q).count (a (s-1)) :=
    rank_monotone _ (by omega : s-1 ≤ q)
  have h2 : (pre (q+1)).count (a (s-1)) ≤ (pre (n-2)).count (a (s-1)) :=
    rank_monotone _ (by omega : q+1 ≤ n-2)
  rw [rank_step, if_pos hq1] at h2
  omega

/-- Cut a descendant-closed set of even vertices at its boundary.
Any collection of its vertices with odd parents has disjoint subtrees
whose sizes add to at most the cardinality of the set. -/
theorem even_cut {n : ℕ} {w : ℕ → ℕ} (Z : Finset ℕ)
    (hw : ∀ j, 1 ≤ j → j ≤ n →
      w j = 1 + ∑ i ∈ Ico 1 n, if i % 2 = 1 ∧ a i = j then w (i+1) else 0)
    (Q : ℕ → Prop) [DecidablePred Q]
    (ev : ∀ j, Q j → j % 2 = 0)
    (closed : ∀ j, 1 ≤ j → j ≤ n → j % 2 = 0 → Q (a (j-1)) → Q j)
    (roots : ∀ s ∈ Z, s < n ∧ a s % 2 = 1 ∧ Q (s+1)) :
    (∑ s ∈ Z, w (s+1)) ≤ ((Ico 1 (n+1)).filter Q).card := by
  let V := Ico 1 (n+1)
  let A := Z.image (fun s => s+1)
  have ha : A ⊆ V := by
    intro j hj
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hj
    have := (roots s hs).1
    exact mem_Ico.mpr (by omega)
  have bound :
      (∑ j ∈ V, if j ∈ A then w j else 0) +
      (∑ j ∈ V, if j % 2 = 0 ∧ Q (a (j-1)) then w j else 0) ≤
      ∑ j ∈ V, if Q j then w j else 0 := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro j hj
    obtain ⟨jl,ju⟩ := mem_Ico.mp hj
    by_cases ht : j ∈ A
    · rw [if_pos ht]
      obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
      obtain ⟨_,odd,hq⟩ := roots s hs
      have hnot : ¬ Q (a s) := fun h => by have := ev _ h; omega
      simp only [Nat.add_sub_cancel, hnot, and_false, if_false, Nat.add_zero, if_pos hq, le_refl]
    · rw [if_neg ht, Nat.zero_add]
      split
      · next h => rw [if_pos (closed _ jl (by omega) h.1 h.2)]
      · exact Nat.zero_le _
  have eq := balance hw Q
  have count : (∑ j ∈ Ico 1 (n+1), if Q j then (1:ℕ) else 0) =
      ((Ico 1 (n+1)).filter Q).card := by rw [← sum_filter]; simp
  rw [← incoming n w Q, count] at eq
  have haux : (V.filter fun j => j ∈ A) = A := by
    ext j
    exact mem_filter.trans ⟨And.right, fun h => ⟨ha h,h⟩⟩
  rw [← sum_filter, haux] at bound
  unfold V at bound
  rw [eq] at bound
  have res : (∑ j ∈ A, w j) ≤ ((Ico 1 (n+1)).filter Q).card :=
    Nat.le_of_add_le_add_right bound
  unfold A at res
  rw [sum_image (by intro a _ b _ h; exact Nat.succ.inj h)] at res
  exact res

/-- Combine the two allowances. Subtraction is exact since r ≤ d. -/
theorem allowances {x y d r m u c f : ℕ} (hy : y ≤ x)
    (hd : d = r + (u+m)) (hu : u ≤ c + f)
    (hc : 4 * x * c ≤ (x-y) * (d+r))
    (hf : 4 * x * f ≤ (x-y) * (3*d-r)) :
    y * u ≤ (x-y) * (r+m) := by
  have h := Nat.mul_le_mul_left (4*x) hu
  rw [Nat.mul_add] at h
  have h' := le_trans h (Nat.add_le_add hc hf)
  rw [← Nat.mul_add, show d+r+(3*d-r) = 4*d by omega,
    Nat.mul_left_comm (x-y) 4, Nat.mul_assoc] at h'
  have a' := Nat.le_of_mul_le_mul_left h' (by decide : 0 < 4)
  have hmul : x*u = (x-y)*u + y*u := by rw [← Nat.add_mul,Nat.sub_add_cancel hy]
  rw [hmul, hd, show r+(u+m) = u+(r+m) by omega, Nat.mul_add] at a'
  exact Nat.le_of_add_le_add_left a'

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → OMA.R_oeis_a364969_R1_H2_R1_H1_R2_H2_R2.H1 := by
  intro h1 h2 n x w hx large hw
  let R := ((Ico 1 (n+1)).filter fun i => i % 2 = 1 ∧ a i = x).card
  let L := (Ico 1 n).filter fun s => s % 2 = 1 ∧ a s % 2 = 1 ∧ a (a s) = x
  let P := ((Ico 3 n) ×ˢ (Ico 3 n)).filter fun p =>
    p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ a p.1 % 2 = 1 ∧ a (a p.1) = x ∧
    a (p.1-1) = a (p.2-1) ∧ a p.2 = a p.1 + 1
  have hp : ∀ p ∈ P, (3 ≤ p.1 ∧ p.1 < n) ∧ (3 ≤ p.2 ∧ p.2 < n) ∧
      p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ a p.1 % 2 = 1 ∧ a (a p.1) = x ∧
      a (p.1-1) = a (p.2-1) ∧ a p.2 = a p.1 + 1 := by
    intro p h
    obtain ⟨hmem,hq⟩ := mem_filter.mp h
    obtain ⟨hL,hT⟩ := mem_product.mp hmem
    exact ⟨mem_Ico.mp hL,mem_Ico.mp hT,hq⟩
  obtain ⟨fi,_⟩ := projections hp
  have fl : P.image Prod.fst ⊆ L := by
    intro i hi
    obtain ⟨p,h,rfl⟩ := mem_image.mp hi
    obtain ⟨⟨hl,hu⟩,_,pis,_,pa,pe,_⟩ := hp p h
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,hu⟩,pis,pa,pe⟩
  let Z := L.filter fun s => (pre (n-2)).count (a (s-1)) = a s
  let Q := fun j : ℕ => j % 2 = 0 ∧ a j = x ∧ ∃ s ∈ Z, s-1 ∉ pre (n-3) ∧
    (j = s+1 ∨ s+1 ∈ pre (j-1))
  let F := L.filter fun s => ((Ico s (n-1)).filter fun v => v % 2 = 1 ∧
    a v = a (s-1) ∧ (pre v).count (a (s-1)) = a s + 1).Nonempty
  have hl : ∀ s ∈ L, 3 ≤ s ∧ s < n ∧ s % 2 = 1 ∧ a s % 2 = 1 ∧ a (a s) = x := by
    intro s hs
    obtain ⟨hi,ho,he,ha⟩ := mem_filter.mp hs
    obtain ⟨sl,su⟩ := mem_Ico.mp hi
    have hs1 : s ≠ 1 := by
      intro heq
      subst s
      have : a (a 1) = 1 := by decide
      omega
    exact ⟨by omega,su,ho,he,ha⟩
  have closed : ∀ j, 1 ≤ j → j ≤ n → j % 2 = 0 → Q (a (j-1)) → Q j := by
    intro j hj _ ev hq
    obtain ⟨lt,lab⟩ := parent_label hj ev
    obtain ⟨_,he,s,hs,hgap,hvis⟩ := hq
    refine ⟨ev,lab.trans he,s,hs,hgap,?_⟩
    right
    rcases hvis with eq | old
    · rw [← eq]
      exact prefix_member (by omega) le_rfl
    · exact List.count_pos_iff.mp (lt_of_lt_of_le (List.count_pos_iff.mpr old)
        (rank_monotone (s+1) (by omega : a (j-1)-1 ≤ j-1)))
  have roots : ∀ s ∈ Z, s < n ∧ a s % 2 = 1 ∧ Q (s+1) := by
    intro s hs
    obtain ⟨mem,fin⟩ := mem_filter.mp hs
    obtain ⟨sl,su,so,sr,sx⟩ := hl s mem
    have ev : (s+1) % 2 = 0 := by omega
    exact ⟨su,sr,ev,by rw [(parent_label (j := s+1) (by omega) ev).2,
      Nat.add_sub_cancel,sx],s,hs,terminal_gap sl so fin,Or.inl rfl⟩
  have cut := even_cut Z hw Q (fun _ h => h.1) closed roots
  have cover : L \ P.image Prod.fst ⊆ Z ∪ F := by
    intro s h
    obtain ⟨mem,miss⟩ := mem_sdiff.mp h
    obtain ⟨sl,su,so,sr,sx⟩ := hl s mem
    by_cases fin : (pre (n-2)).count (a (s-1)) = a s
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,fin⟩)
    have hr := rank_at sl so
    have hm : (pre (s-1)).count (a (s-1)) ≤ (pre (n-2)).count (a (s-1)) :=
      rank_monotone _ (by omega : s-1 ≤ n-2)
    obtain ⟨v,vl,vu,ve,vr⟩ := bounded_rank_hit (x := a (s-1)) (n := n-2)
      (r := a s+1) (by omega) (by omega)
    have sv : s ≤ v := by
      by_contra he
      have hm' : (pre v).count (a (s-1)) ≤ (pre (s-1)).count (a (s-1)) :=
        rank_monotone _ (by omega : v ≤ s-1)
      omega
    by_cases vo : v % 2 = 1
    · exact mem_union_right _ (mem_filter.mpr ⟨mem,v,mem_filter.mpr ⟨mem_Ico.mpr (by omega),vo,ve,vr⟩⟩)
    have he : (v+1) % 2 = 1 := by omega
    have heq : a (v+1) = a s+1 := by rw [odd_rank vl he,ve,vr]
    exfalso
    apply miss
    refine mem_image.mpr ⟨(s,v+1),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Ico.mpr ⟨sl,su⟩,mem_Ico.mpr ⟨?_,?_⟩⟩,so,he,sr,sx,?_,heq⟩,rfl⟩
    · change 3 ≤ v+1
      omega
    · change v+1 < n
      omega
    · exact (show a (s-1) = a (v+1-1) by rw [Nat.add_sub_cancel,ve])
  have left := sum_sdiff (f := fun i => w (i+1)) fl
  rw [sum_image fi] at left
  have hu : (∑ s ∈ L \ P.image Prod.fst, w (s+1)) ≤
      ((Ico 1 (n+1)).filter Q).card + ∑ s ∈ F, w (s+1) := by
    have un := sum_union_inter (s₁ := Z) (s₂ := F) (f := fun i => w (i+1))
    refine le_trans (sum_le_sum_of_subset cover) (le_trans ?_ (Nat.add_le_add_right cut _))
    exact le_trans (Nat.le_add_right _ _) (le_of_eq un)
  exact allowances (link (i := x) (by omega)).2
    ((source_mass x hw).trans (congrArg (fun t => R + t) left.symm)) hu
    (h1 n x hx large) (h2 n x w hx large hw)

end OMA.R_oeis_a364969_R1_H2_R1_H1_R2_H2_R2_H1_R1
