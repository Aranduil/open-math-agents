import OMAReductions.R_oeis_a301601_R1_H3_R1

-- Step oeis-a301601.R1.H3.R1.H2: hypothesis H2 of reduction oeis-a301601.R1.H3.R1
-- Credit: @Falcury
-- H2 := ∀ a b : ℕ, 2 ≤ a → a ≤ b → b ≤ 82 → 82 < a * b → OMA.S_oeis_a301601.IsTerm (a * b)

-- Credit: @ckpxgfnksd-max for the divisor-cover plan (desk note 3341111).
-- If b is at least 36, scale its representation directly. This leaves
-- only a,b ≤ 35 for the kernel test. There are 26 additional witnesses.
open OMA.S_oeis_a301601
namespace SixthCover

def extra : List ℕ := [85,87,91,105,115,119,121,125,143,145,161,169,175,187,203,221,253,289,299,319,377,391,493,529,667,841]
def base : List ℕ := [18,19,30,31,32,33,34] ++ List.range' 36 47 ++ extra

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma check : ∀ a b : Fin 36, 2 ≤ a.val → a.val ≤ b.val → 82 < a.val*b.val →
    base.any (fun d => decide (d ∣ a.val*b.val)) = true := by
  decide +kernel

lemma cover (cert : ∀ d ∈ base, IsTerm d) (scale : ∀ d r, IsTerm d → 0 < r → IsTerm (d*r))
    (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 82) (hp : 82 < a*b) :
    IsTerm (a*b) := by
  by_cases h : 36 ≤ b
  · have hm : b ∈ List.range' 36 47 := List.mem_range'.mpr ⟨b-36,by omega,by omega⟩
    rw [Nat.mul_comm]
    exact scale b a (cert b (by simp [base,hm])) (by omega)
  obtain ⟨d,hd,hdv⟩ := List.any_eq_true.mp
    (check ⟨a,by omega⟩ ⟨b,by omega⟩ ha hab hp)
  have he : d ∣ a*b := of_decide_eq_true hdv
  obtain ⟨r, hr⟩ := he
  have pos : 0 < r := by
    by_contra! h0
    rw [show r = 0 by omega, Nat.mul_zero] at hr
    omega
  rw [hr]
  exact scale d r (cert d hd) pos

-- Source: https://oeis.org/A301601 (examples for 18, 19, 30 through 34)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma early : ∀ d ∈ [18,19,30,31,32,33,34], IsTerm d := by
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exacts [⟨![2,5,5,5,7,7,9,9,10,14,17],by decide⟩,
    ⟨![1,7,7,7,8,12,13,13,13,13,17],by decide⟩,
    ⟨![1,2,7,7,9,12,17,17,19,23,28],by decide⟩,
    ⟨![3,4,7,7,11,11,13,13,23,25,28],by decide⟩,
    ⟨![7,7,7,17,17,17,18,20,20,25,29],by decide⟩,
    ⟨![1,4,4,6,10,14,20,20,24,28,28],by decide⟩,
    ⟨![1,1,2,5,7,7,12,17,23,28,31],by decide⟩]

-- Credit: @jhkchan
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/proofs/oeis-a301601.R1.H2.lean#L3-L52 (via LTS Wiki)
lemma middle : ∀ k : ℕ, 35 < k → k ≤ 82 → IsTerm k := by
  intro k _ _
  interval_cases k
  exacts [⟨![35,25,20,17,12,12,7,7,5,5,1],by decide⟩,
    ⟨![35,26,25,23,15,13,13,13,8,7,7],by decide⟩,
    ⟨![35,30,25,20,19,19,17,14,13,13,7],by decide⟩,
    ⟨![35,29,28,26,25,19,11,11,7,3,3],by decide⟩,
    ⟨![35,34,25,23,23,23,17,8,7,7,6],by decide⟩,
    ⟨![35,34,29,29,21,19,17,16,11,11,7],by decide⟩,
    ⟨![39,31,31,23,17,14,14,13,12,7,7],by decide⟩,
    ⟨![42,28,22,22,22,14,11,10,2,2,2],by decide⟩,
    ⟨![41,32,31,27,19,19,17,17,14,14,7],by decide⟩,
    ⟨![44,26,25,25,23,21,15,13,7,7,1],by decide⟩,
    ⟨![44,35,25,19,19,17,14,13,13,7,6],by decide⟩,
    ⟨![43,39,28,26,23,7,7,5,5,1,1],by decide⟩,
    ⟨![46,35,31,15,14,14,11,11,9,1,1],by decide⟩,
    ⟨![41,35,35,35,35,31,29,25,15,8,2],by decide⟩,
    ⟨![49,31,26,26,23,21,17,16,11,11,7],by decide⟩,
    ⟨![49,38,25,25,25,15,7,7,5,3,2],by decide⟩,
    ⟨![49,41,31,24,20,17,14,13,7,1,1],by decide⟩,
    ⟨![51,35,35,29,23,19,19,19,14,5,2],by decide⟩,
    ⟨![53,35,29,21,21,17,11,5,4,2,2],by decide⟩,
    ⟨![51,37,37,35,35,32,23,19,14,5,1],by decide⟩,
    ⟨![53,37,35,35,35,28,22,9,8,5,5],by decide⟩,
    ⟨![56,34,32,30,20,18,14,10,10,8,7],by decide⟩,
    ⟨![57,35,35,20,17,14,5,5,5,2,1],by decide⟩,
    ⟨![53,47,41,37,35,19,16,15,14,7,1],by decide⟩,
    ⟨![59,38,33,23,17,9,7,7,7,4,2],by decide⟩,
    ⟨![60,35,34,28,28,22,22,22,22,20,4],by decide⟩,
    ⟨![61,35,35,31,29,22,14,6,5,5,5],by decide⟩,
    ⟨![61,43,35,31,31,30,24,23,7,7,7],by decide⟩,
    ⟨![63,37,35,31,28,25,22,17,17,16,5],by decide⟩,
    ⟨![62,49,35,35,31,23,19,15,13,11,8],by decide⟩,
    ⟨![64,48,28,28,28,24,16,16,16,16,2],by decide⟩,
    ⟨![64,44,44,42,29,28,28,22,20,10,8],by decide⟩,
    ⟨![67,41,35,34,25,17,14,7,3,2,1],by decide⟩,
    ⟨![68,42,34,32,28,27,20,14,10,10,8],by decide⟩,
    ⟨![68,50,35,33,16,13,13,7,7,7,1],by decide⟩,
    ⟨![70,46,28,25,22,20,20,14,10,10,6],by decide⟩,
    ⟨![71,42,41,31,21,10,8,7,1,1,1],by decide⟩,
    ⟨![71,50,37,37,35,27,25,14,7,5,1],by decide⟩,
    ⟨![71,55,39,35,35,28,26,25,23,19,8],by decide⟩,
    ⟨![73,53,37,35,19,17,12,10,9,7,7],by decide⟩,
    ⟨![75,47,35,35,22,20,20,17,7,5,5],by decide⟩,
    ⟨![76,50,19,16,14,14,14,14,12,8,8],by decide⟩,
    ⟨![77,49,33,31,26,26,21,17,17,13,8],by decide⟩,
    ⟨![77,56,35,34,27,17,17,11,11,11,5],by decide⟩,
    ⟨![78,53,46,37,35,31,14,13,11,7,1],by decide⟩,
    ⟨![80,50,36,34,28,24,22,22,17,14,14],by decide⟩,
    ⟨![80,55,49,25,19,17,17,10,7,7,6],by decide⟩]

-- Credit: @Qwert-ly
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/reductions/oeis-a301601.R1.H3.R1.lean#L9-L16 (via LTS Wiki)
lemma scaleTerm {d r : ℕ} (hd : OMA.S_oeis_a301601.IsTerm d) (hr : 0 < r) :
    OMA.S_oeis_a301601.IsTerm (d * r) := by
  obtain ⟨x, hx, hsum⟩ := hd
  refine ⟨fun i => x i * r, fun i => Nat.mul_pos (hx i) hr, ?_⟩
  calc
    ∑ i, (x i * r) ^ 6 = ∑ i, x i ^ 6 * r ^ 6 := by simp only [mul_pow]
    _ = (∑ i, x i ^ 6) * r ^ 6 := (Finset.sum_mul ..).symm
    _ = (d * r) ^ 6 := by rw [hsum, mul_pow]

-- A new search for 26 extra products. After choosing five bases, match
-- two triples of bases by their sixth-power sums, bucketed modulo 6552.
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma remaining : ∀ d ∈ extra, IsTerm d := by
  intro d hd
  simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exacts [⟨![83,55,50,37,35,29,9,7,35,20,11],by decide⟩,
    ⟨![86,53,38,35,35,19,15,5,23,9,7],by decide⟩,
    ⟨![89,55,49,49,49,21,10,5,34,19,13],by decide⟩,
    ⟨![103,71,47,36,35,28,21,5,35,29,23],by decide⟩,
    ⟨![114,68,49,37,37,11,7,7,25,11,1],by decide⟩,
    ⟨![116,70,70,64,64,44,44,9,50,28,14],by decide⟩,
    ⟨![119,81,41,41,38,17,17,8,35,35,11],by decide⟩,
    ⟨![124,73,49,44,43,21,17,7,29,17,5],by decide⟩,
    ⟨![142,73,71,56,51,19,13,7,49,47,17],by decide⟩,
    ⟨![144,70,70,68,56,32,32,20,47,16,4],by decide⟩,
    ⟨![160,92,56,31,28,8,8,2,28,14,12],by decide⟩,
    ⟨![168,91,79,35,34,11,11,11,29,19,17],by decide⟩,
    ⟨![173,106,77,71,67,49,37,21,58,49,25],by decide⟩,
    ⟨![186,89,85,83,71,35,28,7,53,23,1],by decide⟩,
    ⟨![200,130,98,74,66,28,14,11,52,28,22],by decide⟩,
    ⟨![220,115,85,82,65,35,21,19,61,37,35],by decide⟩,
    ⟨![252,131,86,80,80,40,14,14,74,44,8],by decide⟩,
    ⟨![288,151,65,52,49,23,23,5,49,49,31],by decide⟩,
    ⟨![298,155,77,65,59,46,21,17,49,37,11],by decide⟩,
    ⟨![318,163,85,77,76,29,29,29,71,35,7],by decide⟩,
    ⟨![376,188,92,84,71,56,52,28,68,38,34],by decide⟩,
    ⟨![390,191,121,109,91,35,28,17,79,73,73],by decide⟩,
    ⟨![492,236,97,71,61,35,35,29,61,49,5],by decide⟩,
    ⟨![528,248,154,100,76,49,46,10,70,62,40],by decide⟩,
    ⟨![666,302,170,122,112,58,44,14,100,56,37],by decide⟩,
    ⟨![840,368,161,151,109,95,79,23,103,35,5],by decide⟩]

lemma cert : ∀ d ∈ base, IsTerm d := by
  intro d hd
  simp only [base,List.mem_append] at hd
  rcases hd with (h|h)|h
  · exact early d h
  · obtain ⟨i,hi,he⟩ := List.mem_range'.mp h
    exact middle d (by omega) (by omega)
  · exact remaining d h
end SixthCover

theorem OMA.solution : OMA.R_oeis_a301601_R1_H3_R1.H2 := by
  exact SixthCover.cover SixthCover.cert (fun _ _ => SixthCover.scaleTerm)
