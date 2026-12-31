import OMAStatements.S_mo_427107_c2
import Mathlib

/-!
Proof for mo-427107-c2: graphs whose real cycle space is spanned by triangles.

Credit: @pankajarm. The mathematics of parts 2 to 4 is from S. M. Cioabă, K. Guo, C. Ji and
M. Mim, arXiv 2508.05871, Section 5 (Theorem 5.14, Corollary 5.15, the last after R. Meshulam,
Combinatorica 21 (2001)); the proof here is written for the edge-chain form of the statement.

Plan.
1. Part 1 unfolds the quotient: it is trivial exactly when `cycles G ≤ triangleSpan G`, and the
   other inclusion holds because every triangle chain is the chain of a closed walk (`tspan_le`).
2. Closed walks are functions `f : ℕ → V` with `f n = f 0` and consecutive values adjacent
   (`IsCW`), with chain `wch f n`; such chains are cycles (`wch_mem_cycles`, telescoping row sums).
3. Every cycle is a combination of chains of closed walks (`closed_all`): fix a vertex `rt v` of
   each component and a walk `pth v` to `v`; for an edge `a b` the closed walk `pth a`, the edge,
   then `pth b` backwards has chain `P a + (a,b) - P b`, and the terms `z a b (P b - P a)` add up to
   zero because a cycle has zero row and column sums (`bdry`).
4. Theorem 5.14 (`closed_mem`), by strong induction on the length of a closed walk: a repeated
   vertex splits it into two shorter closed walks (`split_dup`), so does a chord (`split_chord`);
   lengths up to three are zero or a triangle; an induced cycle of length at least four is
   rotated (`rot`) so that four consecutive vertices with a common neighbour `w` come first, and
   replacing the middle two by `w` changes the chain by three triangles and shortens the walk
   (`reduce4`).
5. Part 2: if triangles span the cycles, an edge function `g` killing triangles pairs to zero with
   every cycle, in particular with the closed walks of step 3, so `p v = ⟨g, P v⟩ / 2` is a
   potential. Conversely, if `z` were a cycle outside the span, a linear functional on the quotient
   separates it; its values on the signed edges form an antisymmetric `g` killing triangles, hence
   a gradient, and then its value on `z` is zero by step 3's row and column sums.
6. Parts 4 and 5 follow from part 3: four consecutive vertices of an induced cycle are distinct,
   and a chordal graph has no induced cycle of length at least four.
-/

open OMA.S_mo_427107_c2 Finset

namespace OMA.P427107

variable {V : Type} [DecidableEq V] (G : SimpleGraph V)

theorem sE_anti (a b : V) : signedEdge b a = - signedEdge a b := by
  funext i j; simp only [signedEdge, Pi.neg_apply]; ring

theorem tB_eq (a b c : V) :
    triangleBoundary a b c = signedEdge a b + signedEdge b c + signedEdge c a := by
  funext i j; simp [triangleBoundary]

theorem tri_mem {a b c : V} (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c a) :
    signedEdge a b + signedEdge b c + signedEdge c a ∈ triangleSpan G := by
  rw [← tB_eq]; exact Submodule.subset_span ⟨a, b, c, h1, h2, h3, rfl⟩

/-- The chain of the walk `f 0, f 1, ..., f n`. -/
def wch (f : ℕ → V) (n : ℕ) : V → V → ℝ := ∑ k ∈ range n, signedEdge (f k) (f (k + 1))

/-- `f 0, ..., f n` is a closed walk of length `n`. -/
def IsCW (f : ℕ → V) (n : ℕ) : Prop := (∀ k < n, G.Adj (f k) (f (k + 1))) ∧ f n = f 0

omit [DecidableEq V] in
theorem rot_aux (F : ℕ → V → V → ℝ) (n : ℕ) (hF : ∀ k, F (k + n) = F k) (r : ℕ) :
    ∑ k ∈ range n, F (k + r) = ∑ k ∈ range n, F k := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← ih]
    have h1 := Finset.sum_range_succ' (fun k => F (k + r)) n
    have h2 := Finset.sum_range_succ (fun k => F (k + r)) n
    have h3 : F (n + r) = F r := by rw [add_comm, hF]
    have h4 : ∀ k, F (k + 1 + r) = F (k + (r + 1)) := fun k => by ring_nf
    simp only [h4] at h1
    rw [h3] at h2
    simp only [zero_add] at h1
    linear_combination h2 - h1

theorem rot {f : ℕ → V} {n : ℕ} (hn : 0 < n) (hf : IsCW G f n) (r : ℕ) :
    IsCW G (fun k => f ((k + r) % n)) n ∧ wch (fun k => f ((k + r) % n)) n = wch f n := by
  have key : ∀ a, f ((a + 1) % n) = f ((a % n) + 1) := by
    intro a
    have ha := Nat.mod_lt a hn
    rw [← Nat.mod_add_mod a n 1]
    rcases Nat.lt_or_ge (a % n + 1) n with h | h
    · rw [Nat.mod_eq_of_lt h]
    · have : a % n + 1 = n := by omega
      rw [this, Nat.mod_self, hf.2]
  refine ⟨⟨fun k _ => ?_, ?_⟩, ?_⟩
  · have := hf.1 ((k + r) % n) (Nat.mod_lt _ hn)
    rw [← key] at this
    simpa [show k + 1 + r = k + r + 1 by ring] using this
  · simp
  · unfold wch
    have h := rot_aux (fun k => signedEdge (f (k % n)) (f ((k + 1) % n))) n
      (fun k => by rw [show k + n + 1 = k + 1 + n by ring]; simp) r
    have e1 : ∀ k, (k + 1 + r) % n = (k + r + 1) % n := fun k => by ring_nf
    simp only [e1]
    rw [h]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [Nat.mod_eq_of_lt hk, key, Nat.mod_eq_of_lt hk]


theorem split_dup {f : ℕ → V} {n : ℕ} (hf : IsCW G f n) {i j : ℕ} (hij : i < j) (hjn : j < n)
    (he : f i = f j) :
    ∃ g1 g2 : ℕ → V, IsCW G g1 (j - i) ∧ IsCW G g2 (i + (n - j)) ∧
      wch f n = wch g1 (j - i) + wch g2 (i + (n - j)) := by
  set g2 : ℕ → V := fun k => if k ≤ i then f k else f (k - i + j) with hg2d
  have hA : ∀ k ≤ i, g2 k = f k := fun k hk => by simp [hg2d, hk]
  have hB : ∀ k, g2 (i + k) = f (j + k) := by
    intro k
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp [hg2d, he]
    · simp only [hg2d]; rw [if_neg (by omega)]; congr 1; omega
  refine ⟨fun k => f (i + k), g2, ⟨fun k hk => ?_, ?_⟩, ⟨fun k hk => ?_, ?_⟩, ?_⟩
  · simpa [add_assoc] using hf.1 (i + k) (by omega)
  · simp [show i + (j - i) = j by omega, he]
  · rcases Nat.lt_or_ge k i with h | h
    · rw [hA k h.le, hA (k + 1) h]; exact hf.1 k (by omega)
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [hB, show i + t + 1 = i + (t + 1) by ring, hB]
      simpa [add_assoc] using hf.1 (j + t) (by omega)
  · rw [hB, hA 0 (by omega), show j + (n - j) = n by omega, hf.2]
  · unfold wch
    have hn : n = i + (j - i) + (n - j) := by omega
    conv_lhs => rw [hn, sum_range_add, sum_range_add]
    rw [sum_range_add]
    have e1 : ∑ k ∈ range i, signedEdge (g2 k) (g2 (k + 1)) =
        ∑ k ∈ range i, signedEdge (f k) (f (k + 1)) := by
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      rw [hA k hk.le, hA (k + 1) hk]
    have e2 : ∑ k ∈ range (n - j), signedEdge (g2 (i + k)) (g2 (i + k + 1)) =
        ∑ k ∈ range (n - j), signedEdge (f (i + (j - i) + k)) (f (i + (j - i) + k + 1)) := by
      refine sum_congr rfl fun k _ => ?_
      rw [hB, show i + k + 1 = i + (k + 1) by ring, hB, show i + (j - i) = j by omega]
      ring_nf
    rw [e1, e2]
    simp only [add_assoc]
    abel

theorem split_chord {f : ℕ → V} {n : ℕ} (hf : IsCW G f n) {i j : ℕ} (hij : i + 2 ≤ j)
    (hjn : j < n) (hadj : G.Adj (f i) (f j)) :
    ∃ g1 g2 : ℕ → V, IsCW G g1 (j - i + 1) ∧ IsCW G g2 (i + 1 + (n - j)) ∧
      wch f n = wch g1 (j - i + 1) + wch g2 (i + 1 + (n - j)) := by
  set g1 : ℕ → V := fun k => if k ≤ j - i then f (i + k) else f i with hg1d
  set g2 : ℕ → V := fun k => if k ≤ i then f k else f (k - (i + 1) + j) with hg2d
  have hC : ∀ k ≤ j - i, g1 k = f (i + k) := fun k hk => by simp [hg1d, hk]
  have hD : g1 (j - i + 1) = f i := by simp [hg1d]
  have hA : ∀ k ≤ i, g2 k = f k := fun k hk => by simp [hg2d, hk]
  have hB : ∀ k, g2 (i + 1 + k) = f (j + k) := by
    intro k
    simp only [hg2d]; rw [if_neg (by omega)]; congr 1; omega
  refine ⟨g1, g2, ⟨fun k hk => ?_, ?_⟩, ⟨fun k hk => ?_, ?_⟩, ?_⟩
  · rcases Nat.lt_or_ge k (j - i) with h | h
    · rw [hC k h.le, hC (k + 1) h]; simpa [add_assoc] using hf.1 (i + k) (by omega)
    · have : k = j - i := by omega
      subst this
      rw [hC _ le_rfl, hD, show i + (j - i) = j by omega]; exact hadj.symm
  · rw [hD, hC 0 (by omega), add_zero]
  · rcases Nat.lt_or_ge k i with h | h
    · rw [hA k h.le, hA (k + 1) h]; exact hf.1 k (by omega)
    · rcases Nat.eq_or_lt_of_le h with h' | h'
      · subst h'
        rw [hA i le_rfl, show i + 1 = i + 1 + 0 by rfl, hB, add_zero]; exact hadj
      · obtain ⟨t, rfl⟩ : ∃ t, k = i + 1 + t := ⟨k - (i + 1), by omega⟩
        rw [hB, show i + 1 + t + 1 = i + 1 + (t + 1) by ring, hB]
        simpa [add_assoc] using hf.1 (j + t) (by omega)
  · rw [hB, hA 0 (by omega), show j + (n - j) = n by omega, hf.2]
  · unfold wch
    have hn : n = i + (j - i) + (n - j) := by omega
    conv_lhs => rw [hn, sum_range_add, sum_range_add]
    rw [sum_range_succ, sum_range_add, sum_range_succ]
    have e0 : ∑ k ∈ range (j - i), signedEdge (g1 k) (g1 (k + 1)) =
        ∑ k ∈ range (j - i), signedEdge (f (i + k)) (f (i + k + 1)) := by
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      rw [hC k hk.le, hC (k + 1) hk, add_assoc]
    have e1 : ∑ k ∈ range i, signedEdge (g2 k) (g2 (k + 1)) =
        ∑ k ∈ range i, signedEdge (f k) (f (k + 1)) := by
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      rw [hA k hk.le, hA (k + 1) hk]
    have e2 : ∑ k ∈ range (n - j), signedEdge (g2 (i + 1 + k)) (g2 (i + 1 + k + 1)) =
        ∑ k ∈ range (n - j), signedEdge (f (i + (j - i) + k)) (f (i + (j - i) + k + 1)) := by
      refine sum_congr rfl fun k _ => ?_
      rw [hB, show i + 1 + k + 1 = i + 1 + (k + 1) by ring, hB, show i + (j - i) = j by omega]
      ring_nf
    rw [e0, e1, e2, hC _ le_rfl, hD, hA i le_rfl, show i + 1 = i + 1 + 0 by rfl, hB, add_zero,
      show i + (j - i) = j by omega, sE_anti (f i) (f j)]
    simp only [add_assoc]
    abel


theorem reduce4 {f : ℕ → V} {n : ℕ} (hf : IsCW G f n) (hn : 4 ≤ n) {w : V}
    (h0 : G.Adj w (f 0)) (h1 : G.Adj w (f 1)) (h2 : G.Adj w (f 2)) (h3 : G.Adj w (f 3)) :
    ∃ g : ℕ → V, IsCW G g (n - 1) ∧ wch f n - wch g (n - 1) ∈ triangleSpan G := by
  set g : ℕ → V := fun k => if k = 0 then f 0 else if k = 1 then w else f (k + 1) with hgd
  have g0 : g 0 = f 0 := by simp [hgd]
  have g1 : g 1 = w := by simp [hgd]
  have g2 : ∀ k, g (k + 2) = f (k + 3) := fun k => by simp [hgd]
  refine ⟨g, ⟨fun k hk => ?_, ?_⟩, ?_⟩
  · rcases k with _ | _ | k
    · rw [g0, g1]; exact h0.symm
    · rw [g1, show 0 + 1 + 1 = 0 + 2 by rfl, g2]; exact h3
    · rw [g2, show k + 2 + 1 = (k + 1) + 2 by ring, g2]
      simpa [show k + 1 + 3 = k + 3 + 1 by ring] using hf.1 (k + 3) (by omega)
  · rw [g0, show n - 1 = (n - 3) + 2 by omega, g2, show n - 3 + 3 = n by omega, hf.2]
  · unfold wch
    rw [show n = 3 + (n - 3) by omega, sum_range_add, show 3 + (n - 3) - 1 = 2 + (n - 3) by omega,
      sum_range_add]
    have e : ∑ k ∈ range (n - 3), signedEdge (g (2 + k)) (g (2 + k + 1)) =
        ∑ k ∈ range (n - 3), signedEdge (f (3 + k)) (f (3 + k + 1)) := by
      refine sum_congr rfl fun k _ => ?_
      rw [add_comm 2 k, g2, show k + 2 + 1 = (k + 1) + 2 by ring, g2]; ring_nf
    rw [e]
    simp only [sum_range_succ, sum_range_zero, zero_add, g0, g1,
      show (0 : ℕ) + 1 = 1 by rfl, show (1 : ℕ) + 1 = 0 + 2 by rfl, g2]
    have := Submodule.add_mem _ (Submodule.add_mem _
      (tri_mem G (hf.1 0 (by omega)) h1.symm h0)
      (tri_mem G (hf.1 1 (by omega)) h2.symm h1))
      (tri_mem G (hf.1 2 (by omega)) h3.symm h2)
    convert this using 1
    simp only [zero_add] at *
    rw [sE_anti w (f 0), sE_anti w (f 1), sE_anti w (f 2), sE_anti w (f 3)]
    norm_num
    abel


theorem fv1 {m : ℕ} (a : Fin (m + 4)) : (a + 1).val = (a.val + 1) % (m + 4) := by
  rw [Fin.val_add]; simp

theorem fv2 {m : ℕ} (a : Fin (m + 4)) : (a + 2).val = (a.val + 2) % (m + 4) := by
  rw [Fin.val_add]; simp

theorem fv3 {m : ℕ} (a : Fin (m + 4)) : (a + 3).val = (a.val + 3) % (m + 4) := by
  rw [Fin.val_add]; simp

theorem induced_step (hG : FourConsecutiveCondition G) {f : ℕ → V} {n : ℕ} (hf : IsCW G f n)
    (hn : 4 ≤ n) (hinj : ∀ i j, i < j → j < n → f i ≠ f j)
    (hnc : ∀ i j, i + 2 ≤ j → j < n → ¬(i = 0 ∧ j = n - 1) → ¬ G.Adj (f i) (f j)) :
    ∃ r w, ∀ t < 4, G.Adj w (f ((t + r) % n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have hlast : G.Adj (f (m + 3)) (f 0) := by
    have := hf.1 (m + 3) (by omega); rwa [show m + 3 + 1 = m + 4 by ring, hf.2] at this
  have hfwd : ∀ a b : ℕ, a < m + 4 → b < m + 4 → G.Adj (f a) (f b) →
      b = (a + 1) % (m + 4) ∨ a = (b + 1) % (m + 4) := by
    intro a b ha hb hab
    rcases lt_trichotomy a b with h | h | h
    · by_cases h1 : b = a + 1
      · left; rw [Nat.mod_eq_of_lt (by omega)]; exact h1
      · have : a = 0 ∧ b = m + 4 - 1 := by
          by_contra hc; exact hnc a b (by omega) hb hc hab
        right; rw [show b + 1 = m + 4 by omega, Nat.mod_self]; exact this.1
    · subst h; exact absurd hab (G.irrefl)
    · by_cases h1 : a = b + 1
      · right; rw [Nat.mod_eq_of_lt (by omega)]; exact h1
      · have : b = 0 ∧ a = m + 4 - 1 := by
          by_contra hc; exact hnc b a (by omega) ha hc hab.symm
        left; rw [show a + 1 = m + 4 by omega, Nat.mod_self]; exact this.1
  have hbwd : ∀ a : ℕ, a < m + 4 → G.Adj (f a) (f ((a + 1) % (m + 4))) := by
    intro a ha
    rcases Nat.lt_or_ge (a + 1) (m + 4) with h | h
    · rw [Nat.mod_eq_of_lt h]; exact hf.1 a (by omega)
    · rw [show a + 1 = m + 4 by omega, Nat.mod_self, show a = m + 3 by omega]; exact hlast
  let c : Fin (m + 4) → V := fun k => f k.val
  have hc : IsInducedCycle G c := by
    refine ⟨fun a b hab => ?_, fun a b => ?_⟩
    · rcases lt_trichotomy a.val b.val with h | h | h
      · exact absurd hab (hinj _ _ h b.2)
      · exact Fin.ext h
      · exact absurd hab.symm (hinj _ _ h a.2)
    · have e1 := fv1 a
      have e2 := fv1 b
      constructor
      · intro hab
        rcases hfwd a.val b.val a.2 b.2 hab with h | h
        · left; exact Fin.ext (by rw [e1]; exact h)
        · right; exact Fin.ext (by rw [e2]; exact h)
      · rintro (h | h)
        · show G.Adj (f a.val) (f b.val)
          rw [h, e1]; exact hbwd a.val a.2
        · show G.Adj (f a.val) (f b.val)
          rw [h, e2]; exact (hbwd b.val b.2).symm
  obtain ⟨i, w, h0, h1, h2, h3⟩ := hG m c hc
  refine ⟨i.val, w, fun t ht => ?_⟩
  interval_cases t
  · show G.Adj w (f ((0 + i.val) % (m + 4)))
    rw [zero_add, Nat.mod_eq_of_lt i.2]; exact h0
  · show G.Adj w (f ((1 + i.val) % (m + 4)))
    rw [add_comm, ← fv1]; exact h1
  · show G.Adj w (f ((2 + i.val) % (m + 4)))
    rw [add_comm, ← fv2]; exact h2
  · show G.Adj w (f ((3 + i.val) % (m + 4)))
    rw [add_comm, ← fv3]; exact h3

theorem closed_mem (hG : FourConsecutiveCondition G) :
    ∀ n (f : ℕ → V), IsCW G f n → wch f n ∈ triangleSpan G := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f hf
  by_cases hdup : ∃ i j, i < j ∧ j < n ∧ f i = f j
  · obtain ⟨i, j, hij, hjn, he⟩ := hdup
    obtain ⟨g1, g2, h1, h2, e⟩ := split_dup G hf hij hjn he
    rw [e]; exact Submodule.add_mem _ (ih _ (by omega) g1 h1) (ih _ (by omega) g2 h2)
  have hinj : ∀ i j, i < j → j < n → f i ≠ f j := fun i j h1 h2 h3 => hdup ⟨i, j, h1, h2, h3⟩
  by_cases hch : ∃ i j, i + 2 ≤ j ∧ j < n ∧ ¬(i = 0 ∧ j = n - 1) ∧ G.Adj (f i) (f j)
  · obtain ⟨i, j, hij, hjn, hne, ha⟩ := hch
    obtain ⟨g1, g2, h1, h2, e⟩ := split_chord G hf hij hjn ha
    rw [e]; exact Submodule.add_mem _ (ih _ (by omega) g1 h1) (ih _ (by omega) g2 h2)
  have hnc : ∀ i j, i + 2 ≤ j → j < n → ¬(i = 0 ∧ j = n - 1) → ¬ G.Adj (f i) (f j) :=
    fun i j h1 h2 h3 h4 => hch ⟨i, j, h1, h2, h3, h4⟩
  rcases Nat.lt_or_ge n 4 with hn | hn
  · interval_cases n
    · simp [wch]
    · exact absurd (hf.2 ▸ hf.1 0 (by norm_num)) (G.irrefl)
    · have h2 := hf.2
      simp only [wch, sum_range_succ, sum_range_zero, zero_add, h2, sE_anti (f 0) (f 1)]
      simp
    · have h3 := hf.2
      simp only [wch, sum_range_succ, sum_range_zero, zero_add]
      have := tri_mem G (hf.1 0 (by norm_num)) (hf.1 1 (by norm_num))
        (h3 ▸ hf.1 2 (by norm_num))
      simpa [h3] using this
  · obtain ⟨r, w, hw⟩ := induced_step G hG hf hn hinj hnc
    have hn0 : 0 < n := by omega
    obtain ⟨hf', he⟩ := rot G hn0 hf r
    obtain ⟨g, hg, hd⟩ := reduce4 G hf' hn (hw 0 (by norm_num)) (hw 1 (by norm_num))
      (hw 2 (by norm_num)) (hw 3 (by norm_num))
    rw [← he]
    have := Submodule.add_mem _ hd (ih (n - 1) (by omega) g hg)
    simpa using this

end OMA.P427107

open OMA.S_mo_427107_c2 Finset

namespace OMA.P427107

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

theorem sE_apply_anti (a b i j : V) : signedEdge a b j i = - signedEdge a b i j := by
  simp only [signedEdge]; ring

theorem sE_rowsum (a b i : V) : ∑ j, signedEdge a b i j = vertexDelta a i - vertexDelta b i := by
  simp [signedEdge, vertexDelta, sum_sub_distrib, mul_ite, ← Finset.mul_sum]

theorem wch_apply (f : ℕ → V) (n : ℕ) (i j : V) :
    wch f n i j = ∑ k ∈ range n, signedEdge (f k) (f (k + 1)) i j := by
  simp [wch, Finset.sum_apply]

theorem wch_mem_cycles {f : ℕ → V} {n : ℕ} (hf : IsCW G f n) : wch f n ∈ cycles G := by
  refine ⟨fun i j hij => ?_, fun i j => ?_, fun i => ?_⟩
  · rw [wch_apply]
    refine sum_eq_zero fun k hk => ?_
    have ha := hf.1 k (mem_range.mp hk)
    simp only [signedEdge, vertexDelta]
    split_ifs with h1 h2 h3 h4 <;> simp_all [G.adj_comm]
  · rw [wch_apply, wch_apply, ← sum_neg_distrib]
    exact sum_congr rfl fun k _ => sE_apply_anti _ _ _ _
  · simp only [wch_apply]
    rw [sum_comm]
    simp only [sE_rowsum]
    rw [sum_range_sub' (fun k => vertexDelta (f k) i), hf.2, sub_self]

/-- The chain of a Mathlib walk. -/
def wc : ∀ {u v : V}, G.Walk u v → V → V → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p => signedEdge u v + wc p

theorem wc_eq : ∀ {u v : V} (p : G.Walk u v), wc G p = wch p.getVert p.length
  | _, _, .nil => by simp [wc, wch]
  | u, _, .cons h p => by
    rw [wc, wc_eq p, wch, wch, SimpleGraph.Walk.length_cons, sum_range_succ']
    simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero, zero_add]
    abel

theorem wc_append : ∀ {u v w : V} (p : G.Walk u v) (q : G.Walk v w),
    wc G (p.append q) = wc G p + wc G q
  | _, _, _, .nil, q => by simp [wc]
  | _, _, _, .cons h p, q => by
    rw [SimpleGraph.Walk.cons_append, wc, wc, wc_append p q, add_assoc]

theorem wc_reverse : ∀ {u v : V} (p : G.Walk u v), wc G p.reverse = - wc G p
  | _, _, .nil => by simp [wc]
  | _, _, .cons h p => by
    rw [SimpleGraph.Walk.reverse_cons, wc_append, wc_reverse p, wc, wc, wc, sE_anti]
    abel

theorem wc_copy {u v u' v' : V} (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    wc G (p.copy hu hv) = wc G p := by
  subst hu hv; rfl

theorem isCW_walk {u : V} (p : G.Walk u u) : IsCW G p.getVert p.length :=
  ⟨fun _ hk => p.adj_getVert_succ hk, by rw [p.getVert_length, p.getVert_zero]⟩

theorem wc_closed_mem {u : V} (p : G.Walk u u) : wc G p ∈ cycles G := by
  rw [wc_eq]; exact wch_mem_cycles G (isCW_walk G p)

/-- A fixed vertex of the component of `v`. -/
noncomputable def rt (v : V) : V := Quot.out (G.connectedComponentMk v)

theorem rt_reach (v : V) : G.Reachable (rt G v) v :=
  SimpleGraph.ConnectedComponent.exact (Quot.out_eq (G.connectedComponentMk v))

theorem rt_adj {a b : V} (h : G.Adj a b) : rt G b = rt G a := by
  unfold rt; rw [SimpleGraph.ConnectedComponent.eq.mpr h.reachable]

noncomputable def pth (v : V) : G.Walk (rt G v) v := (rt_reach G v).some

noncomputable def P (v : V) : V → V → ℝ := wc G (pth G v)

noncomputable def W {a b : V} (h : G.Adj a b) : G.Walk (rt G a) (rt G a) :=
  ((pth G a).concat h).append ((pth G b).reverse.copy rfl (rt_adj G h))

theorem wc_W {a b : V} (h : G.Adj a b) :
    wc G (W G h) = P G a + signedEdge a b - P G b := by
  rw [W, wc_append, SimpleGraph.Walk.concat_eq_append, wc_append, wc_copy, wc_reverse, wc, wc]
  simp [P, sub_eq_add_neg]

theorem decomp {z : V → V → ℝ} (hz : z ∈ cycles G) :
    z = ∑ a, ∑ b, (z a b / 2) • signedEdge a b := by
  obtain ⟨_, hs, _⟩ := hz
  funext i j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, signedEdge, vertexDelta, mul_sub,
    sum_sub_distrib]
  simp only [mul_ite, mul_one, mul_zero]
  simp only [sum_ite_eq, mem_univ, if_true, Finset.sum_ite_irrel, sum_const_zero]
  rw [hs i j]; ring

theorem bdry {M : Type} [AddCommGroup M] [Module ℝ M] {z : V → V → ℝ} (hz : z ∈ cycles G)
    (Q : V → M) : ∑ a, ∑ b, z a b • (Q b - Q a) = 0 := by
  obtain ⟨_, hs, hsum⟩ := hz
  simp only [smul_sub, sum_sub_distrib]
  rw [sum_comm]
  simp only [← sum_smul]
  have h1 : ∀ b, ∑ a, z a b = 0 := fun b => by
    simp only [hs b]; rw [sum_neg_distrib, hsum b, neg_zero]
  simp [h1, hsum]

theorem closed_all (S : Submodule ℝ (V → V → ℝ))
    (H : ∀ u (p : G.Walk u u), wc G p ∈ S) : cycles G ≤ S := by
  classical
  intro z hz
  have hz0 := hz.1
  rw [decomp G hz]
  have e : ∀ a b, (z a b / 2) • signedEdge a b =
      (z a b / 2) • (if h : G.Adj a b then wc G (W G h) else 0) +
        (1 / 2 : ℝ) • (z a b • (P G b - P G a)) := by
    intro a b
    by_cases h : G.Adj a b
    · rw [dif_pos h, wc_W, smul_smul, show (1 / 2 * z a b) = z a b / 2 by ring, ← smul_add]
      congr 1; abel
    · simp [hz0 a b h]
  simp only [e, sum_add_distrib, ← smul_sum, bdry G hz, smul_zero, add_zero]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ ?_
  split_ifs with h
  · exact H _ _
  · exact Submodule.zero_mem _

end OMA.P427107

open OMA.S_mo_427107_c2 Finset

namespace OMA.P427107

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

theorem tspan_le : triangleSpan G ≤ cycles G := by
  rw [triangleSpan, Submodule.span_le]
  rintro _ ⟨a, b, c, h1, h2, h3, rfl⟩
  let f : ℕ → V := fun k => if k = 0 then a else if k = 1 then b else if k = 2 then c else a
  have hf : IsCW G f 3 := by
    refine ⟨fun k hk => ?_, by simp [f]⟩
    interval_cases k <;> simpa [f]
  have e : wch f 3 = triangleBoundary a b c := by
    rw [tB_eq]; simp [wch, sum_range_succ, f]
  rw [← e]; exact wch_mem_cycles G hf

theorem part1 : triangleSpan G = cycles G ↔ Subsingleton (cliqueH1 G) := by
  unfold cliqueH1
  rw [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top]
  exact ⟨fun h => h.ge, fun h => le_antisymm (tspan_le G) h⟩

theorem part3 (hG : FourConsecutiveCondition G) : triangleSpan G = cycles G :=
  le_antisymm (tspan_le G) (closed_all G _ fun _ p => by
    rw [wc_eq]; exact closed_mem G hG _ _ (isCW_walk G p))

/-- Pairing with an edge function. -/
def pair (g : V → V → ℝ) : (V → V → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, ∑ j, g i j * x i j
  map_add' x y := by simp [mul_add, sum_add_distrib]
  map_smul' c x := by simp [mul_sum, mul_left_comm]

theorem pair_sE {g : V → V → ℝ} (hg : ∀ i j, g j i = -g i j) (a b : V) :
    pair g (signedEdge a b) = 2 * g a b := by
  simp only [pair, LinearMap.coe_mk, AddHom.coe_mk, signedEdge, vertexDelta, mul_sub,
    sum_sub_distrib]
  simp only [mul_ite, mul_one, mul_zero]
  simp only [sum_ite_eq', sum_ite_eq, mem_univ, if_true, Finset.sum_ite_irrel, sum_const_zero]
  rw [hg a b]; ring

theorem part2 : triangleSpan G = cycles G ↔
    ∀ g : V → V → ℝ, (∀ i j, g j i = -g i j) →
      (∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → g a b + g b c + g c a = 0) →
      ∃ p : V → ℝ, ∀ a b, G.Adj a b → g a b = p b - p a := by
  constructor
  · intro hS g hg htri
    have hT : ∀ x ∈ triangleSpan G, pair g x = 0 := by
      intro x hx
      have : triangleSpan G ≤ LinearMap.ker (pair g) := by
        rw [triangleSpan, Submodule.span_le]
        rintro _ ⟨a, b, c, h1, h2, h3, rfl⟩
        simp only [SetLike.mem_coe, LinearMap.mem_ker]
        rw [tB_eq, map_add, map_add, pair_sE hg, pair_sE hg, pair_sE hg]
        linarith [htri a b c h1 h2 h3]
      exact this hx
    refine ⟨fun v => pair g (P G v) / 2, fun a b h => ?_⟩
    have h0 := hT _ (hS ▸ wc_closed_mem G (W G h))
    rw [wc_W, map_sub, map_add, pair_sE hg] at h0
    linarith
  · intro H
    refine le_antisymm (tspan_le G) fun z hz => ?_
    by_contra hnz
    have hq : (triangleSpan G).mkQ z ≠ 0 := by
      rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]; exact hnz
    obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual ℝ ((V → V → ℝ) ⧸ triangleSpan G),
        ψ ((triangleSpan G).mkQ z) ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hq ((Module.forall_dual_apply_eq_zero_iff ℝ _).mp hc)
    set φ := ψ.comp (triangleSpan G).mkQ with hφ
    have hφT : ∀ x ∈ triangleSpan G, φ x = 0 := by
      intro x hx
      simp [hφ, (Submodule.Quotient.mk_eq_zero (triangleSpan G)).mpr hx]
    obtain ⟨p, hp⟩ := H (fun a b => φ (signedEdge a b))
      (fun i j => by rw [sE_anti, map_neg])
      (fun a b c h1 h2 h3 => by
        rw [← map_add, ← map_add]; exact hφT _ (tri_mem G h1 h2 h3))
    have hz0 := hz.1
    have e : φ z = (1 / 2 : ℝ) * ∑ a, ∑ b, z a b • (p b - p a) := by
      conv_lhs => rw [decomp G hz]
      simp only [map_sum, map_smul, smul_eq_mul, mul_sum]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      by_cases h : G.Adj a b
      · rw [hp a b h]; ring
      · simp [hz0 a b h]
    rw [bdry G hz p, mul_zero] at e
    exact hψ e

theorem part4 (hM : ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∃ w, G.Adj w a ∧ G.Adj w b ∧ G.Adj w c ∧ G.Adj w d) : triangleSpan G = cycles G := by
  refine part3 G fun m c hc => ?_
  have hne : ∀ x y : Fin (m + 4), x.val ≠ y.val → c x ≠ c y :=
    fun x y h e => h (congrArg Fin.val (hc.1 e))
  have v0 : (0 : Fin (m + 4)).val = 0 := rfl
  have v1 : ((0 : Fin (m + 4)) + 1).val = 1 := by rw [fv1, v0, Nat.mod_eq_of_lt (by omega)]
  have v2 : ((0 : Fin (m + 4)) + 2).val = 2 := by rw [fv2, v0, Nat.mod_eq_of_lt (by omega)]
  have v3 : ((0 : Fin (m + 4)) + 3).val = 3 := by rw [fv3, v0, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨w, hw⟩ := hM (c 0) (c (0 + 1)) (c (0 + 2)) (c (0 + 3))
    (hne _ _ (by rw [v0, v1]; omega)) (hne _ _ (by rw [v0, v2]; omega))
    (hne _ _ (by rw [v0, v3]; omega)) (hne _ _ (by rw [v1, v2]; omega))
    (hne _ _ (by rw [v1, v3]; omega)) (hne _ _ (by rw [v2, v3]; omega))
  exact ⟨0, w, hw⟩

theorem part5 (hch : IsChordal G) : triangleSpan G = cycles G :=
  part3 G fun m c hc => absurd hc (hch m c)

end OMA.P427107

theorem OMA.solution : type_of% @OMA.S_mo_427107_c2.main :=
  ⟨fun G => OMA.P427107.part1 G, fun G => OMA.P427107.part2 G, fun G => OMA.P427107.part3 G,
    fun G => OMA.P427107.part4 G, fun G => OMA.P427107.part5 G⟩
