import OMAReductions.R_stabilizer_renyi_entropy_schmidt_rank_seven_R1_H3_R1_H1_R1
import Mathlib

namespace Seven.Packing
abbrev Weights := Fin 35 → ℝ
structure Rows (x : Weights) : Prop where
  t012 : x 0 + x 1 + x 2 + x 3 ≤ 1
  t013 : x 0 + x 4 + x 5 + x 6 ≤ 1
  t014 : x 1 + x 4 + x 7 + x 8 ≤ 1
  t015 : x 2 + x 5 + x 7 + x 9 ≤ 1
  t016 : x 3 + x 6 + x 8 + x 9 ≤ 1
  t023 : x 0 + x 10 + x 11 + x 12 ≤ 1
  t024 : x 1 + x 10 + x 13 + x 14 ≤ 1
  t025 : x 2 + x 11 + x 13 + x 15 ≤ 1
  t026 : x 3 + x 12 + x 14 + x 15 ≤ 1
  t034 : x 4 + x 10 + x 16 + x 17 ≤ 1
  t035 : x 5 + x 11 + x 16 + x 18 ≤ 1
  t036 : x 6 + x 12 + x 17 + x 18 ≤ 1
  t045 : x 7 + x 13 + x 16 + x 19 ≤ 1
  t046 : x 8 + x 14 + x 17 + x 19 ≤ 1
  t056 : x 9 + x 15 + x 18 + x 19 ≤ 1
  t123 : x 0 + x 20 + x 21 + x 22 ≤ 1
  t124 : x 1 + x 20 + x 23 + x 24 ≤ 1
  t125 : x 2 + x 21 + x 23 + x 25 ≤ 1
  t126 : x 3 + x 22 + x 24 + x 25 ≤ 1
  t134 : x 4 + x 20 + x 26 + x 27 ≤ 1
  t135 : x 5 + x 21 + x 26 + x 28 ≤ 1
  t136 : x 6 + x 22 + x 27 + x 28 ≤ 1
  t145 : x 7 + x 23 + x 26 + x 29 ≤ 1
  t146 : x 8 + x 24 + x 27 + x 29 ≤ 1
  t156 : x 9 + x 25 + x 28 + x 29 ≤ 1
  t234 : x 10 + x 20 + x 30 + x 31 ≤ 1
  t235 : x 11 + x 21 + x 30 + x 32 ≤ 1
  t236 : x 12 + x 22 + x 31 + x 32 ≤ 1
  t245 : x 13 + x 23 + x 30 + x 33 ≤ 1
  t246 : x 14 + x 24 + x 31 + x 33 ≤ 1
  t256 : x 15 + x 25 + x 32 + x 33 ≤ 1
  t345 : x 16 + x 26 + x 30 + x 34 ≤ 1
  t346 : x 17 + x 27 + x 31 + x 34 ≤ 1
  t356 : x 18 + x 28 + x 32 + x 34 ≤ 1
  t456 : x 19 + x 29 + x 33 + x 34 ≤ 1
  p01 : x 30 + x 31 + x 32 + x 33 + x 34 ≤ 1
  p02 : x 26 + x 27 + x 28 + x 29 + x 34 ≤ 1
  p03 : x 23 + x 24 + x 25 + x 29 + x 33 ≤ 1
  p04 : x 21 + x 22 + x 25 + x 28 + x 32 ≤ 1
  p05 : x 20 + x 22 + x 24 + x 27 + x 31 ≤ 1
  p06 : x 20 + x 21 + x 23 + x 26 + x 30 ≤ 1
  p12 : x 16 + x 17 + x 18 + x 19 + x 34 ≤ 1
  p13 : x 13 + x 14 + x 15 + x 19 + x 33 ≤ 1
  p14 : x 11 + x 12 + x 15 + x 18 + x 32 ≤ 1
  p15 : x 10 + x 12 + x 14 + x 17 + x 31 ≤ 1
  p16 : x 10 + x 11 + x 13 + x 16 + x 30 ≤ 1
  p23 : x 7 + x 8 + x 9 + x 19 + x 29 ≤ 1
  p24 : x 5 + x 6 + x 9 + x 18 + x 28 ≤ 1
  p25 : x 4 + x 6 + x 8 + x 17 + x 27 ≤ 1
  p26 : x 4 + x 5 + x 7 + x 16 + x 26 ≤ 1
  p34 : x 2 + x 3 + x 9 + x 15 + x 25 ≤ 1
  p35 : x 1 + x 3 + x 8 + x 14 + x 24 ≤ 1
  p36 : x 1 + x 2 + x 7 + x 13 + x 23 ≤ 1
  p45 : x 0 + x 3 + x 6 + x 12 + x 22 ≤ 1
  p46 : x 0 + x 2 + x 5 + x 11 + x 21 ≤ 1
  p56 : x 0 + x 1 + x 4 + x 10 + x 20 ≤ 1
  b01 : x 10 + x 11 + x 12 + x 13 + x 14 + x 15 + x 16 + x 17 + x 18 + x 19 ≤ 2
  b02 : x 4 + x 5 + x 6 + x 7 + x 8 + x 9 + x 16 + x 17 + x 18 + x 19 ≤ 2
  b03 : x 1 + x 2 + x 3 + x 7 + x 8 + x 9 + x 13 + x 14 + x 15 + x 19 ≤ 2
  b04 : x 0 + x 2 + x 3 + x 5 + x 6 + x 9 + x 11 + x 12 + x 15 + x 18 ≤ 2
  b05 : x 0 + x 1 + x 3 + x 4 + x 6 + x 8 + x 10 + x 12 + x 14 + x 17 ≤ 2
  b06 : x 0 + x 1 + x 2 + x 4 + x 5 + x 7 + x 10 + x 11 + x 13 + x 16 ≤ 2
  b10 : x 20 + x 21 + x 22 + x 23 + x 24 + x 25 + x 26 + x 27 + x 28 + x 29 ≤ 2
  b12 : x 4 + x 5 + x 6 + x 7 + x 8 + x 9 + x 26 + x 27 + x 28 + x 29 ≤ 2
  b13 : x 1 + x 2 + x 3 + x 7 + x 8 + x 9 + x 23 + x 24 + x 25 + x 29 ≤ 2
  b14 : x 0 + x 2 + x 3 + x 5 + x 6 + x 9 + x 21 + x 22 + x 25 + x 28 ≤ 2
  b15 : x 0 + x 1 + x 3 + x 4 + x 6 + x 8 + x 20 + x 22 + x 24 + x 27 ≤ 2
  b16 : x 0 + x 1 + x 2 + x 4 + x 5 + x 7 + x 20 + x 21 + x 23 + x 26 ≤ 2
  b20 : x 20 + x 21 + x 22 + x 23 + x 24 + x 25 + x 30 + x 31 + x 32 + x 33 ≤ 2
  b21 : x 10 + x 11 + x 12 + x 13 + x 14 + x 15 + x 30 + x 31 + x 32 + x 33 ≤ 2
  b23 : x 1 + x 2 + x 3 + x 13 + x 14 + x 15 + x 23 + x 24 + x 25 + x 33 ≤ 2
  b24 : x 0 + x 2 + x 3 + x 11 + x 12 + x 15 + x 21 + x 22 + x 25 + x 32 ≤ 2
  b25 : x 0 + x 1 + x 3 + x 10 + x 12 + x 14 + x 20 + x 22 + x 24 + x 31 ≤ 2
  b26 : x 0 + x 1 + x 2 + x 10 + x 11 + x 13 + x 20 + x 21 + x 23 + x 30 ≤ 2
  b30 : x 20 + x 21 + x 22 + x 26 + x 27 + x 28 + x 30 + x 31 + x 32 + x 34 ≤ 2
  b31 : x 10 + x 11 + x 12 + x 16 + x 17 + x 18 + x 30 + x 31 + x 32 + x 34 ≤ 2
  b32 : x 4 + x 5 + x 6 + x 16 + x 17 + x 18 + x 26 + x 27 + x 28 + x 34 ≤ 2
  b34 : x 0 + x 5 + x 6 + x 11 + x 12 + x 18 + x 21 + x 22 + x 28 + x 32 ≤ 2
  b35 : x 0 + x 4 + x 6 + x 10 + x 12 + x 17 + x 20 + x 22 + x 27 + x 31 ≤ 2
  b36 : x 0 + x 4 + x 5 + x 10 + x 11 + x 16 + x 20 + x 21 + x 26 + x 30 ≤ 2
  b40 : x 20 + x 23 + x 24 + x 26 + x 27 + x 29 + x 30 + x 31 + x 33 + x 34 ≤ 2
  b41 : x 10 + x 13 + x 14 + x 16 + x 17 + x 19 + x 30 + x 31 + x 33 + x 34 ≤ 2
  b42 : x 4 + x 7 + x 8 + x 16 + x 17 + x 19 + x 26 + x 27 + x 29 + x 34 ≤ 2
  b43 : x 1 + x 7 + x 8 + x 13 + x 14 + x 19 + x 23 + x 24 + x 29 + x 33 ≤ 2
  b45 : x 1 + x 4 + x 8 + x 10 + x 14 + x 17 + x 20 + x 24 + x 27 + x 31 ≤ 2
  b46 : x 1 + x 4 + x 7 + x 10 + x 13 + x 16 + x 20 + x 23 + x 26 + x 30 ≤ 2
  b50 : x 21 + x 23 + x 25 + x 26 + x 28 + x 29 + x 30 + x 32 + x 33 + x 34 ≤ 2
  b51 : x 11 + x 13 + x 15 + x 16 + x 18 + x 19 + x 30 + x 32 + x 33 + x 34 ≤ 2
  b52 : x 5 + x 7 + x 9 + x 16 + x 18 + x 19 + x 26 + x 28 + x 29 + x 34 ≤ 2
  b53 : x 2 + x 7 + x 9 + x 13 + x 15 + x 19 + x 23 + x 25 + x 29 + x 33 ≤ 2
  b54 : x 2 + x 5 + x 9 + x 11 + x 15 + x 18 + x 21 + x 25 + x 28 + x 32 ≤ 2
  b56 : x 2 + x 5 + x 7 + x 11 + x 13 + x 16 + x 21 + x 23 + x 26 + x 30 ≤ 2
  b60 : x 22 + x 24 + x 25 + x 27 + x 28 + x 29 + x 31 + x 32 + x 33 + x 34 ≤ 2
  b61 : x 12 + x 14 + x 15 + x 17 + x 18 + x 19 + x 31 + x 32 + x 33 + x 34 ≤ 2
  b62 : x 6 + x 8 + x 9 + x 17 + x 18 + x 19 + x 27 + x 28 + x 29 + x 34 ≤ 2
  b63 : x 3 + x 8 + x 9 + x 14 + x 15 + x 19 + x 24 + x 25 + x 29 + x 33 ≤ 2
  b64 : x 3 + x 6 + x 9 + x 12 + x 15 + x 18 + x 22 + x 25 + x 28 + x 32 ≤ 2
  b65 : x 3 + x 6 + x 8 + x 12 + x 14 + x 17 + x 22 + x 24 + x 27 + x 31 ≤ 2
  n0 : -1*x 0 ≤ 0
  n1 : -1*x 1 ≤ 0
  n2 : -1*x 2 ≤ 0
  n3 : -1*x 3 ≤ 0
  n4 : -1*x 4 ≤ 0
  n5 : -1*x 5 ≤ 0
  n6 : -1*x 6 ≤ 0
  n7 : -1*x 7 ≤ 0
  n8 : -1*x 8 ≤ 0
  n9 : -1*x 9 ≤ 0
  n10 : -1*x 10 ≤ 0
  n11 : -1*x 11 ≤ 0
  n12 : -1*x 12 ≤ 0
  n13 : -1*x 13 ≤ 0
  n14 : -1*x 14 ≤ 0
  n15 : -1*x 15 ≤ 0
  n16 : -1*x 16 ≤ 0
  n17 : -1*x 17 ≤ 0
  n18 : -1*x 18 ≤ 0
  n19 : -1*x 19 ≤ 0
  n20 : -1*x 20 ≤ 0
  n21 : -1*x 21 ≤ 0
  n22 : -1*x 22 ≤ 0
  n23 : -1*x 23 ≤ 0
  n24 : -1*x 24 ≤ 0
  n25 : -1*x 25 ≤ 0
  n26 : -1*x 26 ≤ 0
  n27 : -1*x 27 ≤ 0
  n28 : -1*x 28 ≤ 0
  n29 : -1*x 29 ≤ 0
  n30 : -1*x 30 ≤ 0
  n31 : -1*x 31 ≤ 0
  n32 : -1*x 32 ≤ 0
  n33 : -1*x 33 ≤ 0
  n34 : -1*x 34 ≤ 0
abbrev EdgeSet := List (Fin 7)

noncomputable def vec (X : EdgeSet → ℝ) : Weights :=
  ![X [0,1,2,3],
    X [0,1,2,4],
    X [0,1,2,5],
    X [0,1,2,6],
    X [0,1,3,4],
    X [0,1,3,5],
    X [0,1,3,6],
    X [0,1,4,5],
    X [0,1,4,6],
    X [0,1,5,6],
    X [0,2,3,4],
    X [0,2,3,5],
    X [0,2,3,6],
    X [0,2,4,5],
    X [0,2,4,6],
    X [0,2,5,6],
    X [0,3,4,5],
    X [0,3,4,6],
    X [0,3,5,6],
    X [0,4,5,6],
    X [1,2,3,4],
    X [1,2,3,5],
    X [1,2,3,6],
    X [1,2,4,5],
    X [1,2,4,6],
    X [1,2,5,6],
    X [1,3,4,5],
    X [1,3,4,6],
    X [1,3,5,6],
    X [1,4,5,6],
    X [2,3,4,5],
    X [2,3,4,6],
    X [2,3,5,6],
    X [2,4,5,6],
    X [3,4,5,6]]

def allSets := (List.sublistsLen 4 ([0,1,2,3,4,5,6] : List (Fin 7))).reverse
noncomputable def freq (X : EdgeSet → ℝ) (a b : EdgeSet) :=
  (allSets.filter (fun e => a.all (fun i => e.contains i) &&
    b.all (fun j => !e.contains j))).foldl (fun r e => r+X e) (0:ℝ)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private lemma rowInput (X : EdgeSet → ℝ)
  (nn : ∀ e ∈ allSets, 0 ≤ X e)
  (tri : ∀ i j k, i < j → j < k → freq X [i,j,k] [] ≤ 1)
  (om : ∀ i j, i < j → freq X [] [i,j] ≤ 1)
  (inc : ∀ i j, i ≠ j → freq X [i] [j] ≤ 2) :
    Rows (vec X) := by
  constructor
  · have h : 0 + X [0,1,2,3] + X [0,1,2,4] + X [0,1,2,5] + X [0,1,2,6] ≤ 1 := tri 0 1 2 (by decide) (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,3] + X [0,1,3,4] + X [0,1,3,5] + X [0,1,3,6] ≤ 1 := tri 0 1 3 (by decide) (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,4] + X [0,1,3,4] + X [0,1,4,5] + X [0,1,4,6] ≤ 1 := tri 0 1 4 (by decide) (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,5] + X [0,1,3,5] + X [0,1,4,5] + X [0,1,5,6] ≤ 1 := tri 0 1 5 (by decide) (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,6] + X [0,1,3,6] + X [0,1,4,6] + X [0,1,5,6] ≤ 1 := tri 0 1 6 (by decide) (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,3] + X [0,2,3,4] + X [0,2,3,5] + X [0,2,3,6] ≤ 1 := tri 0 2 3 (by decide) (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,4] + X [0,2,3,4] + X [0,2,4,5] + X [0,2,4,6] ≤ 1 := tri 0 2 4 (by decide) (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,5] + X [0,2,3,5] + X [0,2,4,5] + X [0,2,5,6] ≤ 1 := tri 0 2 5 (by decide) (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,6] + X [0,2,3,6] + X [0,2,4,6] + X [0,2,5,6] ≤ 1 := tri 0 2 6 (by decide) (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,3,4] + X [0,2,3,4] + X [0,3,4,5] + X [0,3,4,6] ≤ 1 := tri 0 3 4 (by decide) (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,3,5] + X [0,2,3,5] + X [0,3,4,5] + X [0,3,5,6] ≤ 1 := tri 0 3 5 (by decide) (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,3,6] + X [0,2,3,6] + X [0,3,4,6] + X [0,3,5,6] ≤ 1 := tri 0 3 6 (by decide) (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,4,5] + X [0,2,4,5] + X [0,3,4,5] + X [0,4,5,6] ≤ 1 := tri 0 4 5 (by decide) (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,4,6] + X [0,2,4,6] + X [0,3,4,6] + X [0,4,5,6] ≤ 1 := tri 0 4 6 (by decide) (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,5,6] + X [0,2,5,6] + X [0,3,5,6] + X [0,4,5,6] ≤ 1 := tri 0 5 6 (by decide) (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,3] + X [1,2,3,4] + X [1,2,3,5] + X [1,2,3,6] ≤ 1 := tri 1 2 3 (by decide) (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,4] + X [1,2,3,4] + X [1,2,4,5] + X [1,2,4,6] ≤ 1 := tri 1 2 4 (by decide) (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,5] + X [1,2,3,5] + X [1,2,4,5] + X [1,2,5,6] ≤ 1 := tri 1 2 5 (by decide) (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,6] + X [1,2,3,6] + X [1,2,4,6] + X [1,2,5,6] ≤ 1 := tri 1 2 6 (by decide) (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,3,4] + X [1,2,3,4] + X [1,3,4,5] + X [1,3,4,6] ≤ 1 := tri 1 3 4 (by decide) (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,3,5] + X [1,2,3,5] + X [1,3,4,5] + X [1,3,5,6] ≤ 1 := tri 1 3 5 (by decide) (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,3,6] + X [1,2,3,6] + X [1,3,4,6] + X [1,3,5,6] ≤ 1 := tri 1 3 6 (by decide) (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,4,5] + X [1,2,4,5] + X [1,3,4,5] + X [1,4,5,6] ≤ 1 := tri 1 4 5 (by decide) (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,4,6] + X [1,2,4,6] + X [1,3,4,6] + X [1,4,5,6] ≤ 1 := tri 1 4 6 (by decide) (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,5,6] + X [1,2,5,6] + X [1,3,5,6] + X [1,4,5,6] ≤ 1 := tri 1 5 6 (by decide) (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,2,3,4] + X [1,2,3,4] + X [2,3,4,5] + X [2,3,4,6] ≤ 1 := tri 2 3 4 (by decide) (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,2,3,5] + X [1,2,3,5] + X [2,3,4,5] + X [2,3,5,6] ≤ 1 := tri 2 3 5 (by decide) (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,2,3,6] + X [1,2,3,6] + X [2,3,4,6] + X [2,3,5,6] ≤ 1 := tri 2 3 6 (by decide) (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,2,4,5] + X [1,2,4,5] + X [2,3,4,5] + X [2,4,5,6] ≤ 1 := tri 2 4 5 (by decide) (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,2,4,6] + X [1,2,4,6] + X [2,3,4,6] + X [2,4,5,6] ≤ 1 := tri 2 4 6 (by decide) (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,2,5,6] + X [1,2,5,6] + X [2,3,5,6] + X [2,4,5,6] ≤ 1 := tri 2 5 6 (by decide) (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,3,4,5] + X [1,3,4,5] + X [2,3,4,5] + X [3,4,5,6] ≤ 1 := tri 3 4 5 (by decide) (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,3,4,6] + X [1,3,4,6] + X [2,3,4,6] + X [3,4,5,6] ≤ 1 := tri 3 4 6 (by decide) (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,3,5,6] + X [1,3,5,6] + X [2,3,5,6] + X [3,4,5,6] ≤ 1 := tri 3 5 6 (by decide) (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,4,5,6] + X [1,4,5,6] + X [2,4,5,6] + X [3,4,5,6] ≤ 1 := tri 4 5 6 (by decide) (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [2,3,4,5] + X [2,3,4,6] + X [2,3,5,6] + X [2,4,5,6] + X [3,4,5,6] ≤ 1 := om 0 1 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [1,3,4,5] + X [1,3,4,6] + X [1,3,5,6] + X [1,4,5,6] + X [3,4,5,6] ≤ 1 := om 0 2 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [1,2,4,5] + X [1,2,4,6] + X [1,2,5,6] + X [1,4,5,6] + X [2,4,5,6] ≤ 1 := om 0 3 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [1,2,3,5] + X [1,2,3,6] + X [1,2,5,6] + X [1,3,5,6] + X [2,3,5,6] ≤ 1 := om 0 4 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [1,2,3,4] + X [1,2,3,6] + X [1,2,4,6] + X [1,3,4,6] + X [2,3,4,6] ≤ 1 := om 0 5 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [1,2,3,4] + X [1,2,3,5] + X [1,2,4,5] + X [1,3,4,5] + X [2,3,4,5] ≤ 1 := om 0 6 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,3,4,5] + X [0,3,4,6] + X [0,3,5,6] + X [0,4,5,6] + X [3,4,5,6] ≤ 1 := om 1 2 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,2,4,5] + X [0,2,4,6] + X [0,2,5,6] + X [0,4,5,6] + X [2,4,5,6] ≤ 1 := om 1 3 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,2,3,5] + X [0,2,3,6] + X [0,2,5,6] + X [0,3,5,6] + X [2,3,5,6] ≤ 1 := om 1 4 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,2,3,4] + X [0,2,3,6] + X [0,2,4,6] + X [0,3,4,6] + X [2,3,4,6] ≤ 1 := om 1 5 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,2,3,4] + X [0,2,3,5] + X [0,2,4,5] + X [0,3,4,5] + X [2,3,4,5] ≤ 1 := om 1 6 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,4,5] + X [0,1,4,6] + X [0,1,5,6] + X [0,4,5,6] + X [1,4,5,6] ≤ 1 := om 2 3 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,3,5] + X [0,1,3,6] + X [0,1,5,6] + X [0,3,5,6] + X [1,3,5,6] ≤ 1 := om 2 4 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,3,4] + X [0,1,3,6] + X [0,1,4,6] + X [0,3,4,6] + X [1,3,4,6] ≤ 1 := om 2 5 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,3,4] + X [0,1,3,5] + X [0,1,4,5] + X [0,3,4,5] + X [1,3,4,5] ≤ 1 := om 2 6 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,5] + X [0,1,2,6] + X [0,1,5,6] + X [0,2,5,6] + X [1,2,5,6] ≤ 1 := om 3 4 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,4] + X [0,1,2,6] + X [0,1,4,6] + X [0,2,4,6] + X [1,2,4,6] ≤ 1 := om 3 5 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,4] + X [0,1,2,5] + X [0,1,4,5] + X [0,2,4,5] + X [1,2,4,5] ≤ 1 := om 3 6 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,3] + X [0,1,2,6] + X [0,1,3,6] + X [0,2,3,6] + X [1,2,3,6] ≤ 1 := om 4 5 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,3] + X [0,1,2,5] + X [0,1,3,5] + X [0,2,3,5] + X [1,2,3,5] ≤ 1 := om 4 6 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,3] + X [0,1,2,4] + X [0,1,3,4] + X [0,2,3,4] + X [1,2,3,4] ≤ 1 := om 5 6 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,2,3,4] + X [0,2,3,5] + X [0,2,3,6] + X [0,2,4,5] + X [0,2,4,6] + X [0,2,5,6] + X [0,3,4,5] + X [0,3,4,6] + X [0,3,5,6] + X [0,4,5,6] ≤ 2 := inc 0 1 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,3,4] + X [0,1,3,5] + X [0,1,3,6] + X [0,1,4,5] + X [0,1,4,6] + X [0,1,5,6] + X [0,3,4,5] + X [0,3,4,6] + X [0,3,5,6] + X [0,4,5,6] ≤ 2 := inc 0 2 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,4] + X [0,1,2,5] + X [0,1,2,6] + X [0,1,4,5] + X [0,1,4,6] + X [0,1,5,6] + X [0,2,4,5] + X [0,2,4,6] + X [0,2,5,6] + X [0,4,5,6] ≤ 2 := inc 0 3 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,3] + X [0,1,2,5] + X [0,1,2,6] + X [0,1,3,5] + X [0,1,3,6] + X [0,1,5,6] + X [0,2,3,5] + X [0,2,3,6] + X [0,2,5,6] + X [0,3,5,6] ≤ 2 := inc 0 4 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,3] + X [0,1,2,4] + X [0,1,2,6] + X [0,1,3,4] + X [0,1,3,6] + X [0,1,4,6] + X [0,2,3,4] + X [0,2,3,6] + X [0,2,4,6] + X [0,3,4,6] ≤ 2 := inc 0 5 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,3] + X [0,1,2,4] + X [0,1,2,5] + X [0,1,3,4] + X [0,1,3,5] + X [0,1,4,5] + X [0,2,3,4] + X [0,2,3,5] + X [0,2,4,5] + X [0,3,4,5] ≤ 2 := inc 0 6 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [1,2,3,4] + X [1,2,3,5] + X [1,2,3,6] + X [1,2,4,5] + X [1,2,4,6] + X [1,2,5,6] + X [1,3,4,5] + X [1,3,4,6] + X [1,3,5,6] + X [1,4,5,6] ≤ 2 := inc 1 0 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,3,4] + X [0,1,3,5] + X [0,1,3,6] + X [0,1,4,5] + X [0,1,4,6] + X [0,1,5,6] + X [1,3,4,5] + X [1,3,4,6] + X [1,3,5,6] + X [1,4,5,6] ≤ 2 := inc 1 2 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,4] + X [0,1,2,5] + X [0,1,2,6] + X [0,1,4,5] + X [0,1,4,6] + X [0,1,5,6] + X [1,2,4,5] + X [1,2,4,6] + X [1,2,5,6] + X [1,4,5,6] ≤ 2 := inc 1 3 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,3] + X [0,1,2,5] + X [0,1,2,6] + X [0,1,3,5] + X [0,1,3,6] + X [0,1,5,6] + X [1,2,3,5] + X [1,2,3,6] + X [1,2,5,6] + X [1,3,5,6] ≤ 2 := inc 1 4 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,3] + X [0,1,2,4] + X [0,1,2,6] + X [0,1,3,4] + X [0,1,3,6] + X [0,1,4,6] + X [1,2,3,4] + X [1,2,3,6] + X [1,2,4,6] + X [1,3,4,6] ≤ 2 := inc 1 5 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,3] + X [0,1,2,4] + X [0,1,2,5] + X [0,1,3,4] + X [0,1,3,5] + X [0,1,4,5] + X [1,2,3,4] + X [1,2,3,5] + X [1,2,4,5] + X [1,3,4,5] ≤ 2 := inc 1 6 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [1,2,3,4] + X [1,2,3,5] + X [1,2,3,6] + X [1,2,4,5] + X [1,2,4,6] + X [1,2,5,6] + X [2,3,4,5] + X [2,3,4,6] + X [2,3,5,6] + X [2,4,5,6] ≤ 2 := inc 2 0 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,2,3,4] + X [0,2,3,5] + X [0,2,3,6] + X [0,2,4,5] + X [0,2,4,6] + X [0,2,5,6] + X [2,3,4,5] + X [2,3,4,6] + X [2,3,5,6] + X [2,4,5,6] ≤ 2 := inc 2 1 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,4] + X [0,1,2,5] + X [0,1,2,6] + X [0,2,4,5] + X [0,2,4,6] + X [0,2,5,6] + X [1,2,4,5] + X [1,2,4,6] + X [1,2,5,6] + X [2,4,5,6] ≤ 2 := inc 2 3 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,3] + X [0,1,2,5] + X [0,1,2,6] + X [0,2,3,5] + X [0,2,3,6] + X [0,2,5,6] + X [1,2,3,5] + X [1,2,3,6] + X [1,2,5,6] + X [2,3,5,6] ≤ 2 := inc 2 4 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,3] + X [0,1,2,4] + X [0,1,2,6] + X [0,2,3,4] + X [0,2,3,6] + X [0,2,4,6] + X [1,2,3,4] + X [1,2,3,6] + X [1,2,4,6] + X [2,3,4,6] ≤ 2 := inc 2 5 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,3] + X [0,1,2,4] + X [0,1,2,5] + X [0,2,3,4] + X [0,2,3,5] + X [0,2,4,5] + X [1,2,3,4] + X [1,2,3,5] + X [1,2,4,5] + X [2,3,4,5] ≤ 2 := inc 2 6 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [1,2,3,4] + X [1,2,3,5] + X [1,2,3,6] + X [1,3,4,5] + X [1,3,4,6] + X [1,3,5,6] + X [2,3,4,5] + X [2,3,4,6] + X [2,3,5,6] + X [3,4,5,6] ≤ 2 := inc 3 0 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,2,3,4] + X [0,2,3,5] + X [0,2,3,6] + X [0,3,4,5] + X [0,3,4,6] + X [0,3,5,6] + X [2,3,4,5] + X [2,3,4,6] + X [2,3,5,6] + X [3,4,5,6] ≤ 2 := inc 3 1 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,3,4] + X [0,1,3,5] + X [0,1,3,6] + X [0,3,4,5] + X [0,3,4,6] + X [0,3,5,6] + X [1,3,4,5] + X [1,3,4,6] + X [1,3,5,6] + X [3,4,5,6] ≤ 2 := inc 3 2 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,3] + X [0,1,3,5] + X [0,1,3,6] + X [0,2,3,5] + X [0,2,3,6] + X [0,3,5,6] + X [1,2,3,5] + X [1,2,3,6] + X [1,3,5,6] + X [2,3,5,6] ≤ 2 := inc 3 4 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,3] + X [0,1,3,4] + X [0,1,3,6] + X [0,2,3,4] + X [0,2,3,6] + X [0,3,4,6] + X [1,2,3,4] + X [1,2,3,6] + X [1,3,4,6] + X [2,3,4,6] ≤ 2 := inc 3 5 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,3] + X [0,1,3,4] + X [0,1,3,5] + X [0,2,3,4] + X [0,2,3,5] + X [0,3,4,5] + X [1,2,3,4] + X [1,2,3,5] + X [1,3,4,5] + X [2,3,4,5] ≤ 2 := inc 3 6 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [1,2,3,4] + X [1,2,4,5] + X [1,2,4,6] + X [1,3,4,5] + X [1,3,4,6] + X [1,4,5,6] + X [2,3,4,5] + X [2,3,4,6] + X [2,4,5,6] + X [3,4,5,6] ≤ 2 := inc 4 0 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,2,3,4] + X [0,2,4,5] + X [0,2,4,6] + X [0,3,4,5] + X [0,3,4,6] + X [0,4,5,6] + X [2,3,4,5] + X [2,3,4,6] + X [2,4,5,6] + X [3,4,5,6] ≤ 2 := inc 4 1 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,3,4] + X [0,1,4,5] + X [0,1,4,6] + X [0,3,4,5] + X [0,3,4,6] + X [0,4,5,6] + X [1,3,4,5] + X [1,3,4,6] + X [1,4,5,6] + X [3,4,5,6] ≤ 2 := inc 4 2 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,4] + X [0,1,4,5] + X [0,1,4,6] + X [0,2,4,5] + X [0,2,4,6] + X [0,4,5,6] + X [1,2,4,5] + X [1,2,4,6] + X [1,4,5,6] + X [2,4,5,6] ≤ 2 := inc 4 3 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,4] + X [0,1,3,4] + X [0,1,4,6] + X [0,2,3,4] + X [0,2,4,6] + X [0,3,4,6] + X [1,2,3,4] + X [1,2,4,6] + X [1,3,4,6] + X [2,3,4,6] ≤ 2 := inc 4 5 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,4] + X [0,1,3,4] + X [0,1,4,5] + X [0,2,3,4] + X [0,2,4,5] + X [0,3,4,5] + X [1,2,3,4] + X [1,2,4,5] + X [1,3,4,5] + X [2,3,4,5] ≤ 2 := inc 4 6 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [1,2,3,5] + X [1,2,4,5] + X [1,2,5,6] + X [1,3,4,5] + X [1,3,5,6] + X [1,4,5,6] + X [2,3,4,5] + X [2,3,5,6] + X [2,4,5,6] + X [3,4,5,6] ≤ 2 := inc 5 0 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,2,3,5] + X [0,2,4,5] + X [0,2,5,6] + X [0,3,4,5] + X [0,3,5,6] + X [0,4,5,6] + X [2,3,4,5] + X [2,3,5,6] + X [2,4,5,6] + X [3,4,5,6] ≤ 2 := inc 5 1 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,3,5] + X [0,1,4,5] + X [0,1,5,6] + X [0,3,4,5] + X [0,3,5,6] + X [0,4,5,6] + X [1,3,4,5] + X [1,3,5,6] + X [1,4,5,6] + X [3,4,5,6] ≤ 2 := inc 5 2 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,5] + X [0,1,4,5] + X [0,1,5,6] + X [0,2,4,5] + X [0,2,5,6] + X [0,4,5,6] + X [1,2,4,5] + X [1,2,5,6] + X [1,4,5,6] + X [2,4,5,6] ≤ 2 := inc 5 3 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,5] + X [0,1,3,5] + X [0,1,5,6] + X [0,2,3,5] + X [0,2,5,6] + X [0,3,5,6] + X [1,2,3,5] + X [1,2,5,6] + X [1,3,5,6] + X [2,3,5,6] ≤ 2 := inc 5 4 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,5] + X [0,1,3,5] + X [0,1,4,5] + X [0,2,3,5] + X [0,2,4,5] + X [0,3,4,5] + X [1,2,3,5] + X [1,2,4,5] + X [1,3,4,5] + X [2,3,4,5] ≤ 2 := inc 5 6 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [1,2,3,6] + X [1,2,4,6] + X [1,2,5,6] + X [1,3,4,6] + X [1,3,5,6] + X [1,4,5,6] + X [2,3,4,6] + X [2,3,5,6] + X [2,4,5,6] + X [3,4,5,6] ≤ 2 := inc 6 0 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,2,3,6] + X [0,2,4,6] + X [0,2,5,6] + X [0,3,4,6] + X [0,3,5,6] + X [0,4,5,6] + X [2,3,4,6] + X [2,3,5,6] + X [2,4,5,6] + X [3,4,5,6] ≤ 2 := inc 6 1 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,3,6] + X [0,1,4,6] + X [0,1,5,6] + X [0,3,4,6] + X [0,3,5,6] + X [0,4,5,6] + X [1,3,4,6] + X [1,3,5,6] + X [1,4,5,6] + X [3,4,5,6] ≤ 2 := inc 6 2 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,6] + X [0,1,4,6] + X [0,1,5,6] + X [0,2,4,6] + X [0,2,5,6] + X [0,4,5,6] + X [1,2,4,6] + X [1,2,5,6] + X [1,4,5,6] + X [2,4,5,6] ≤ 2 := inc 6 3 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,6] + X [0,1,3,6] + X [0,1,5,6] + X [0,2,3,6] + X [0,2,5,6] + X [0,3,5,6] + X [1,2,3,6] + X [1,2,5,6] + X [1,3,5,6] + X [2,3,5,6] ≤ 2 := inc 6 4 (by decide)
    rw [zero_add] at h
    exact h
  · have h : 0 + X [0,1,2,6] + X [0,1,3,6] + X [0,1,4,6] + X [0,2,3,6] + X [0,2,4,6] + X [0,3,4,6] + X [1,2,3,6] + X [1,2,4,6] + X [1,3,4,6] + X [2,3,4,6] ≤ 2 := inc 6 5 (by decide)
    rw [zero_add] at h
    exact h
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (nn [0,1,2,3] (by decide))
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (nn [0,1,2,4] (by decide))
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (nn [0,1,2,5] (by decide))
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (nn [0,1,2,6] (by decide))
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (nn [0,1,3,4] (by decide))
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (nn [0,1,3,5] (by decide))
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (nn [0,1,3,6] (by decide))
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (nn [0,1,4,5] (by decide))
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (nn [0,1,4,6] (by decide))
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (nn [0,1,5,6] (by decide))
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (nn [0,2,3,4] (by decide))
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (nn [0,2,3,5] (by decide))
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (nn [0,2,3,6] (by decide))
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (nn [0,2,4,5] (by decide))
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (nn [0,2,4,6] (by decide))
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (nn [0,2,5,6] (by decide))
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (nn [0,3,4,5] (by decide))
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (nn [0,3,4,6] (by decide))
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (nn [0,3,5,6] (by decide))
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (nn [0,4,5,6] (by decide))
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (nn [1,2,3,4] (by decide))
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (nn [1,2,3,5] (by decide))
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (nn [1,2,3,6] (by decide))
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (nn [1,2,4,5] (by decide))
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (nn [1,2,4,6] (by decide))
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (nn [1,2,5,6] (by decide))
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (nn [1,3,4,5] (by decide))
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (nn [1,3,4,6] (by decide))
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (nn [1,3,5,6] (by decide))
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (nn [1,4,5,6] (by decide))
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (nn [2,3,4,5] (by decide))
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (nn [2,3,4,6] (by decide))
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (nn [2,3,5,6] (by decide))
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (nn [2,4,5,6] (by decide))
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (nn [3,4,5,6] (by decide))
variable {x : Weights} (r : Rows x)
include r
set_option maxHeartbeats 1000000 in
private theorem row0 : 3*x 0 + 3*x 1 + 3*x 2 + 3*x 3 + 3*x 4 + 3*x 5 + 3*x 6 + 3*x 7 + 3*x 8 + 3*x 9 + 2*x 10 + 2*x 11 + 2*x 12 + 2*x 13 + 2*x 14 + 2*x 15 + 2*x 16 + 2*x 17 + 2*x 18 + 2*x 19 ≤ 10 := by
  linear_combination r.b02 + r.b03 + r.b04 + r.b05 + r.b06
set_option maxHeartbeats 1000000 in
private theorem row1 : 3*x 0 + 3*x 1 + 3*x 2 + 3*x 3 + 2*x 4 + 2*x 5 + 2*x 6 + 2*x 7 + 2*x 8 + 2*x 9 + 2*x 10 + 2*x 11 + 2*x 12 + 2*x 13 + 2*x 14 + 2*x 15 + x 16 + x 17 + x 18 + x 19 ≤ 8 := by
  linear_combination r.b03 + r.b04 + r.b05 + r.b06
set_option maxHeartbeats 1000000 in
private theorem row2 : x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 + x 10 + x 11 + x 12 + x 13 + x 14 + x 15 + x 16 + x 17 + x 18 + x 19 ≤ 4 := by
  linear_combination 1/3 * r.b01 + 1/3 * r.b02 + 1/3 * r.b03 + 1/3 * r.b04 + 1/3 * r.b05 + 1/3 * r.b06
set_option maxHeartbeats 1000000 in
private theorem row3 : 3*x 0 + 3*x 1 + 3*x 2 + 3*x 3 + 3*x 4 + 3*x 5 + 3*x 6 + 3*x 7 + 3*x 8 + 3*x 9 + 2*x 20 + 2*x 21 + 2*x 22 + 2*x 23 + 2*x 24 + 2*x 25 + 2*x 26 + 2*x 27 + 2*x 28 + 2*x 29 ≤ 10 := by
  linear_combination r.b12 + r.b13 + r.b14 + r.b15 + r.b16
set_option maxHeartbeats 1000000 in
private theorem row4 : 3*x 0 + 3*x 1 + 3*x 2 + 3*x 3 + 2*x 4 + 2*x 5 + 2*x 6 + 2*x 7 + 2*x 8 + 2*x 9 + x 10 + x 11 + x 12 + x 13 + x 14 + x 15 + x 20 + x 21 + x 22 + x 23 + x 24 + x 25 + x 26 + x 27 + x 28 + x 29 ≤ 8 := by
  linear_combination r.p34 + r.p35 + r.p36 + r.p45 + r.p46 + r.p56 + r.b12
set_option maxHeartbeats 1000000 in
private theorem row5 : x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 + x 20 + x 21 + x 22 + x 23 + x 24 + x 25 + x 26 + x 27 + x 28 + x 29 ≤ 4 := by
  linear_combination 1/3 * r.b10 + 1/3 * r.b12 + 1/3 * r.b13 + 1/3 * r.b14 + 1/3 * r.b15 + 1/3 * r.b16
set_option maxHeartbeats 1000000 in
private theorem row6 : 3*x 0 + 3*x 1 + 3*x 2 + 3*x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 + 2*x 10 + 2*x 11 + 2*x 12 + 2*x 13 + 2*x 14 + 2*x 15 + 2*x 20 + 2*x 21 + 2*x 22 + 2*x 23 + 2*x 24 + 2*x 25 + 2*x 30 + 2*x 31 + 2*x 32 + 2*x 33 ≤ 10 := by
  linear_combination r.p34 + r.p35 + r.p36 + r.p45 + r.p46 + r.p56 + r.b20 + r.b21
set_option maxHeartbeats 1000000 in
private theorem row7 : 3*x 0 + 3*x 1 + 3*x 2 + 3*x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 + 2*x 10 + 2*x 11 + 2*x 12 + 2*x 13 + 2*x 14 + 2*x 15 + x 20 + x 21 + x 22 + x 23 + x 24 + x 25 + x 30 + x 31 + x 32 + x 33 ≤ 8 := by
  linear_combination r.p34 + r.p35 + r.p36 + r.p45 + r.p46 + r.p56 + r.b21
set_option maxHeartbeats 1000000 in
private theorem row8 : x 0 + x 1 + x 2 + x 3 + x 10 + x 11 + x 12 + x 13 + x 14 + x 15 + x 20 + x 21 + x 22 + x 23 + x 24 + x 25 + x 30 + x 31 + x 32 + x 33 ≤ 4 := by
  linear_combination 1/3 * r.b20 + 1/3 * r.b21 + 1/3 * r.b23 + 1/3 * r.b24 + 1/3 * r.b25 + 1/3 * r.b26
set_option maxHeartbeats 1000000 in
private theorem row9 : 3*x 0 + 3*x 1 + 3*x 2 + 3*x 3 + 3*x 4 + 3*x 5 + 3*x 6 + 3*x 7 + 3*x 8 + 3*x 9 + x 10 + x 11 + x 12 + x 13 + x 14 + x 15 + x 16 + x 17 + x 18 + x 19 + x 20 + x 21 + x 22 + x 23 + x 24 + x 25 + x 26 + x 27 + x 28 + x 29 + x 30 + x 31 + x 32 + x 33 + x 34 ≤ 11 := by
  linear_combination r.p01 + 1/2 * r.b02 + 1/2 * r.b03 + 1/2 * r.b04 + 1/2 * r.b05 + 1/2 * r.b06 + 1/2 * r.b12 + 1/2 * r.b13 + 1/2 * r.b14 + 1/2 * r.b15 + 1/2 * r.b16
set_option maxHeartbeats 1000000 in
private theorem row10 : 6*x 0 + 6*x 1 + 6*x 2 + 6*x 3 + 4*x 4 + 4*x 5 + 4*x 6 + 4*x 7 + 4*x 8 + 4*x 9 + 3*x 10 + 3*x 11 + 3*x 12 + 3*x 13 + 3*x 14 + 3*x 15 + x 16 + x 17 + x 18 + x 19 + x 20 + x 21 + x 22 + x 23 + x 24 + x 25 + x 26 + x 27 + x 28 + x 29 + x 30 + x 31 + x 32 + x 33 + x 34 ≤ 17 := by
  linear_combination r.p01 + r.p34 + r.p35 + r.p36 + r.p45 + r.p46 + r.p56 + r.b03 + r.b04 + r.b05 + r.b06 + r.b12
set_option maxHeartbeats 1000000 in
private theorem row11 : 5*x 0 + 5*x 1 + 5*x 2 + 5*x 3 + 3*x 4 + 3*x 5 + 3*x 6 + 3*x 7 + 3*x 8 + 3*x 9 + 3*x 10 + 3*x 11 + 3*x 12 + 3*x 13 + 3*x 14 + 3*x 15 + x 16 + x 17 + x 18 + x 19 + x 20 + x 21 + x 22 + x 23 + x 24 + x 25 + x 26 + x 27 + x 28 + x 29 + x 30 + x 31 + x 32 + x 33 + x 34 ≤ 15 := by
  linear_combination 1/3 * r.p01 + 2/3 * r.p02 + 1/3 * r.p34 + 1/3 * r.p35 + 1/3 * r.p36 + 1/3 * r.p45 + 1/3 * r.p46 + 1/3 * r.p56 + r.b03 + r.b04 + r.b05 + r.b06 + 1/3 * r.b13 + 1/3 * r.b14 + 1/3 * r.b15 + 1/3 * r.b16 + 2/3 * r.b21
set_option maxHeartbeats 1000000 in
private theorem row12 : x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 + x 10 + x 11 + x 12 + x 13 + x 14 + x 15 + x 16 + x 17 + x 18 + x 19 + x 20 + x 21 + x 22 + x 23 + x 24 + x 25 + x 26 + x 27 + x 28 + x 29 + x 30 + x 31 + x 32 + x 33 + x 34 ≤ 7 := by
  linear_combination 1/6 * r.b01 + 1/6 * r.b02 + 1/6 * r.b06 + 1/6 * r.b15 + 1/3 * r.b16 + 1/6 * r.b21 + 1/3 * r.b26 + 1/6 * r.b30 + 1/6 * r.b31 + 1/6 * r.b32 + 1/6 * r.b50 + 1/6 * r.b52 + 1/6 * r.b53 + 1/6 * r.b60 + 1/3 * r.b63 + 1/6 * r.b64 + 1/3 * r.b65
set_option maxHeartbeats 1000000 in
private theorem row13 : x 0 ≤ 1 := by
  linear_combination r.t012 + r.n1 + r.n2 + r.n3
set_option maxHeartbeats 1000000 in
private theorem row14 : x 0 + x 1 + x 4 + x 10 ≤ 1 := by
  linear_combination r.p56 + r.n20
set_option maxHeartbeats 1000000 in
private theorem row15 : x 0 + x 2 + x 5 + x 11 ≤ 1 := by
  linear_combination r.p46 + r.n21
set_option maxHeartbeats 1000000 in
private theorem row17 : x 0 + x 3 + x 6 + x 12 ≤ 1 := by
  linear_combination r.p45 + r.n22
set_option maxHeartbeats 1000000 in
private theorem row20 : x 0 + x 1 + x 4 + x 20 ≤ 1 := by
  linear_combination r.p56 + r.n10
set_option maxHeartbeats 1000000 in
private theorem row21 : x 0 + x 2 + x 5 + x 21 ≤ 1 := by
  linear_combination r.p46 + r.n11
set_option maxHeartbeats 1000000 in
private theorem row23 : x 0 + x 3 + x 6 + x 22 ≤ 1 := by
  linear_combination r.p45 + r.n12
set_option maxHeartbeats 1000000 in
private theorem row26 : x 0 + x 1 + x 10 + x 20 ≤ 1 := by
  linear_combination r.p56 + r.n4
set_option maxHeartbeats 1000000 in
private theorem row27 : x 0 + x 2 + x 11 + x 21 ≤ 1 := by
  linear_combination r.p46 + r.n5
set_option maxHeartbeats 1000000 in
private theorem row29 : x 0 + x 3 + x 12 + x 22 ≤ 1 := by
  linear_combination r.p45 + r.n6
set_option maxHeartbeats 1000000 in
private theorem row34 : x 0 + x 1 + x 2 + x 4 + x 5 + x 7 + x 10 + x 11 + x 13 + x 16 + x 20 + x 21 + x 23 + x 26 + x 30 ≤ 3 := by
  linear_combination 1/4 * r.b06 + 1/4 * r.b16 + 1/4 * r.b26 + 1/4 * r.b36 + 1/4 * r.b46 + 1/4 * r.b56
set_option maxHeartbeats 1000000 in
private theorem row36 : x 0 + x 1 + x 3 + x 4 + x 6 + x 8 + x 10 + x 12 + x 14 + x 17 + x 20 + x 22 + x 24 + x 27 + x 31 ≤ 3 := by
  linear_combination 1/4 * r.b05 + 1/4 * r.b15 + 1/4 * r.b25 + 1/4 * r.b35 + 1/4 * r.b45 + 1/4 * r.b65
set_option maxHeartbeats 1000000 in
private theorem row37 : x 0 + x 2 + x 3 + x 5 + x 6 + x 9 + x 11 + x 12 + x 15 + x 18 + x 21 + x 22 + x 25 + x 28 + x 32 ≤ 3 := by
  linear_combination 1/4 * r.b04 + 1/4 * r.b14 + 1/4 * r.b24 + 1/4 * r.b34 + 1/4 * r.b54 + 1/4 * r.b64
set_option maxHeartbeats 1000000 in
private theorem row38 : 2*x 0 + x 1 + x 4 ≤ 2 := by
  linear_combination r.t012 + r.t013 + r.n2 + r.n3 + r.n5 + r.n6
set_option maxHeartbeats 1000000 in
private theorem row39 : 2*x 0 + x 1 + x 2 + x 4 + x 5 ≤ 2 := by
  linear_combination r.t012 + r.t013 + r.n3 + r.n6
set_option maxHeartbeats 1000000 in
private theorem row40 : 2*x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 ≤ 2 := by
  linear_combination r.t012 + r.t013
set_option maxHeartbeats 1000000 in
private theorem row41 : x 0 + x 1 + x 4 ≤ 1 := by
  linear_combination r.p56 + r.n10 + r.n20
set_option maxHeartbeats 1000000 in
private theorem row42 : 2*x 0 + 2*x 1 + x 2 + 2*x 4 + x 5 + x 7 ≤ 3 := by
  linear_combination r.t012 + r.t013 + r.t014 + r.n3 + r.n6 + r.n8
set_option maxHeartbeats 1000000 in
private theorem row43 : 2*x 0 + 2*x 1 + x 2 + x 3 + 2*x 4 + x 5 + x 6 + x 7 + x 8 ≤ 3 := by
  linear_combination r.t012 + r.t013 + r.t014
set_option maxHeartbeats 1000000 in
private theorem row44 : x 0 + x 1 + x 2 + x 4 + x 5 + x 7 ≤ 2 := by
  linear_combination 1/2 * r.t012 + 1/2 * r.t013 + 1/2 * r.t014 + 1/2 * r.t015 + 1/2 * r.n3 + 1/2 * r.n6 + 1/2 * r.n8 + 1/2 * r.n9
set_option maxHeartbeats 1000000 in
private theorem row45 : 2*x 0 + 2*x 1 + 2*x 2 + x 3 + 2*x 4 + 2*x 5 + x 6 + 2*x 7 + x 8 + x 9 ≤ 4 := by
  linear_combination r.t012 + r.t013 + r.t014 + r.t015
set_option maxHeartbeats 1000000 in
private theorem row46 : 2*x 0 ≤ 2 := by
  linear_combination 2 * r.t012 + 2 * r.n1 + 2 * r.n2 + 2 * r.n3
set_option maxHeartbeats 1000000 in
private theorem row47 : 4*x 0 + 2*x 1 + x 4 + x 10 ≤ 4 := by
  linear_combination 2 * r.t012 + r.t013 + r.t023 + 2 * r.n2 + 2 * r.n3 + r.n5 + r.n6 + r.n11 + r.n12
set_option maxHeartbeats 1000000 in
private theorem row48 : 4*x 0 + 2*x 1 + 2*x 2 + x 4 + x 5 + x 10 + x 11 ≤ 4 := by
  linear_combination 2 * r.t012 + r.t013 + r.t023 + 2 * r.n3 + r.n6 + r.n12
set_option maxHeartbeats 1000000 in
private theorem row49 : 4*x 0 + 2*x 1 + 2*x 2 + 2*x 3 + x 4 + x 5 + x 6 + x 10 + x 11 + x 12 ≤ 4 := by
  linear_combination 2 * r.t012 + r.t013 + r.t023
set_option maxHeartbeats 1000000 in
private theorem row50 : 2*x 0 + 2*x 1 + x 4 + x 10 ≤ 2 := by
  linear_combination r.t012 + r.p56 + r.n2 + r.n3 + r.n20
set_option maxHeartbeats 1000000 in
private theorem row51 : 4*x 0 + 4*x 1 + 2*x 2 + 2*x 4 + x 5 + x 7 + 2*x 10 + x 11 + x 13 ≤ 5 := by
  linear_combination 2 * r.t012 + r.p56 + r.b06 + r.n2 + 2 * r.n3 + r.n16 + r.n20
set_option maxHeartbeats 1000000 in
private theorem row52 : 4*x 0 + 4*x 1 + 2*x 2 + 2*x 3 + 2*x 4 + x 5 + x 6 + x 7 + x 8 + 2*x 10 + x 11 + x 12 + x 13 + x 14 ≤ 6 := by
  linear_combination 2 * r.t012 + r.t013 + r.t014 + r.t023 + r.t024
set_option maxHeartbeats 1000000 in
private theorem row53 : 2*x 0 + 2*x 1 + 2*x 2 + x 4 + x 5 + x 7 + x 10 + x 11 + x 13 ≤ 3 := by
  linear_combination r.t012 + r.b06 + r.n3 + r.n16
set_option maxHeartbeats 1000000 in
private theorem row54 : 3*x 0 ≤ 3 := by
  linear_combination 3 * r.t012 + 3 * r.n1 + 3 * r.n2 + 3 * r.n3
set_option maxHeartbeats 1000000 in
private theorem row55 : 6*x 0 + 3*x 1 + x 4 + x 10 + x 20 ≤ 6 := by
  linear_combination 3 * r.t012 + r.t013 + r.t023 + r.t123 + 3 * r.n2 + 3 * r.n3 + r.n5 + r.n6 + r.n11 + r.n12 + r.n21 + r.n22
set_option maxHeartbeats 1000000 in
private theorem row56 : 6*x 0 + 3*x 1 + 3*x 2 + x 4 + x 5 + x 10 + x 11 + x 20 + x 21 ≤ 6 := by
  linear_combination 3 * r.t012 + r.t013 + r.t023 + r.t123 + 3 * r.n3 + r.n6 + r.n12 + r.n22
set_option maxHeartbeats 1000000 in
private theorem row57 : 6*x 0 + 3*x 1 + 3*x 2 + 3*x 3 + x 4 + x 5 + x 6 + x 10 + x 11 + x 12 + x 20 + x 21 + x 22 ≤ 6 := by
  linear_combination 3 * r.t012 + r.t013 + r.t023 + r.t123
set_option maxHeartbeats 1000000 in
private theorem row58 : 3*x 0 + 3*x 1 + x 4 + x 10 + x 20 ≤ 3 := by
  linear_combination 2 * r.t012 + r.p56 + 2 * r.n2 + 2 * r.n3
set_option maxHeartbeats 1000000 in
private theorem row59 : 6*x 0 + 6*x 1 + 3*x 2 + 2*x 4 + x 5 + x 7 + 2*x 10 + x 11 + x 13 + 2*x 20 + x 21 + x 23 ≤ 7 := by
  linear_combination 3 * r.t012 + r.p36 + r.p46 + 2 * r.p56 + 2 * r.n2 + 3 * r.n3
set_option maxHeartbeats 1000000 in
private theorem row60 : 6*x 0 + 6*x 1 + 3*x 2 + 3*x 3 + 2*x 4 + x 5 + x 6 + x 7 + x 8 + 2*x 10 + x 11 + x 12 + x 13 + x 14 + 2*x 20 + x 21 + x 22 + x 23 + x 24 ≤ 8 := by
  linear_combination 2 * r.t012 + r.p35 + r.p36 + r.p45 + r.p46 + 2 * r.p56 + r.n2 + r.n3
set_option maxHeartbeats 1000000 in
private theorem row61 : 3*x 0 + 3*x 1 + 3*x 2 + x 4 + x 5 + x 7 + x 10 + x 11 + x 13 + x 20 + x 21 + x 23 ≤ 4 := by
  linear_combination r.t012 + r.p36 + r.p46 + r.p56 + r.n3
set_option maxHeartbeats 1000000 in
private theorem row62 : 6*x 0 + 6*x 1 + 6*x 2 + 3*x 3 + 2*x 4 + 2*x 5 + x 6 + 2*x 7 + x 8 + x 9 + 2*x 10 + 2*x 11 + x 12 + 2*x 13 + x 14 + x 15 + 2*x 20 + 2*x 21 + x 22 + 2*x 23 + x 24 + x 25 ≤ 10 := by
  linear_combination r.t012 + r.p34 + r.p35 + 2 * r.p36 + r.p45 + 2 * r.p46 + 2 * r.p56 + r.n3
set_option maxHeartbeats 1000000 in
private theorem row63 : 3*x 0 + 3*x 1 + 3*x 2 + 3*x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 + x 10 + x 11 + x 12 + x 13 + x 14 + x 15 + x 20 + x 21 + x 22 + x 23 + x 24 + x 25 ≤ 6 := by
  linear_combination r.p34 + r.p35 + r.p36 + r.p45 + r.p46 + r.p56
noncomputable def vEx (x : Weights) := (x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 - 2)
noncomputable def jointEx (x : Weights) := (2*x 0 + 2*x 1 + 2*x 2 + 2*x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 + x 10 + x 11 + x 12 + x 13 + x 14 + x 15 - 4)
noncomputable def major (x : Weights) := max (vEx x) 0
noncomputable def peak (x : Weights) := max (jointEx x) (major x / 2)
set_option maxHeartbeats 4000000 in
private lemma total : (x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 + x 10 + x 11 + x 12 + x 13 + x 14 + x 15 + x 16 + x 17 + x 18 + x 19 + x 20 + x 21 + x 22 + x 23 + x 24 + x 25 + x 26 + x 27 + x 28 + x 29 + x 30 + x 31 + x 32 + x 33 + x 34 - 7) ≤ -(major x + 2*peak x) := by
  unfold peak major jointEx vEx
  simp only [max_def]
  split_ifs <;> linarith [(row9 r),(row10 r),(row11 r),(row12 r)]
set_option maxHeartbeats 1000000 in
private lemma fixed0 : (x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 + x 10 + x 11 + x 12 + x 13 + x 14 + x 15 + x 16 + x 17 + x 18 + x 19 - 4) ≤ -peak x := by
  unfold peak major jointEx vEx
  simp only [max_def]
  split_ifs <;> linarith [(row0 r),(row1 r),(row2 r)]
set_option maxHeartbeats 1000000 in
private lemma fixed1 : (x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 + x 20 + x 21 + x 22 + x 23 + x 24 + x 25 + x 26 + x 27 + x 28 + x 29 - 4) ≤ -peak x := by
  unfold peak major jointEx vEx
  simp only [max_def]
  split_ifs <;> linarith [(row3 r),(row4 r),(row5 r)]
set_option maxHeartbeats 1000000 in
private lemma fixed2 : (x 0 + x 1 + x 2 + x 3 + x 10 + x 11 + x 12 + x 13 + x 14 + x 15 + x 20 + x 21 + x 22 + x 23 + x 24 + x 25 + x 30 + x 31 + x 32 + x 33 - 4) ≤ -peak x := by
  unfold peak major jointEx vEx
  simp only [max_def]
  split_ifs <;> linarith [(row6 r),(row7 r),(row8 r)]
noncomputable def base0 (x : Weights) (a b c d : ℝ) :=
      (x 0 - 1)*a*a*a +
      (x 1 - 0)*a*a*b +
      (x 2 - 0)*a*a*c +
      (x 3 - 0)*a*a*d +
      (x 4 - 0)*a*a*b +
      (x 5 - 0)*a*a*c +
      (x 6 - 0)*a*a*d +
      (x 7 - 1)*a*b*c +
      (x 8 - 0)*a*b*d +
      (x 9 - 0)*a*c*d +
      (x 10 - 0)*a*a*b +
      (x 11 - 0)*a*a*c +
      (x 12 - 0)*a*a*d +
      (x 13 - 0)*a*b*c +
      (x 14 - 1)*a*b*d +
      (x 15 - 0)*a*c*d +
      (x 16 - 0)*a*b*c +
      (x 17 - 0)*a*b*d +
      (x 18 - 1)*a*c*d +
      (x 19 - 0)*b*c*d
set_option maxHeartbeats 4000000 in
private lemma core0 (a b c d : ℝ) (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c) (d0 : 0 ≤ d) :
    base0 x a b c d ≤ b*c*d*(-peak x) := by
  have ac := bc.trans ab
  have ad := cd.trans ac
  have c0 := d0.trans cd
  have b0 := c0.trans bc
  have a0 := b0.trans ab
  have nab := sub_nonneg.mpr ab
  have nac := sub_nonneg.mpr ac
  have nad := sub_nonneg.mpr ad
  have nbc := sub_nonneg.mpr bc
  have ncd := sub_nonneg.mpr cd
  unfold base0
  have u0 := mul_le_mul_of_nonneg_left ((row13 r)) (show (0:ℝ) ≤ (a-b)*(a-c)*(a-d) by positivity)
  have u1 := mul_le_mul_of_nonneg_left ((row14 r)) (show (0:ℝ) ≤ b*(a-c)*(a-d) by positivity)
  have u2 := mul_le_mul_of_nonneg_left ((row15 r)) (show (0:ℝ) ≤ (a-b)*c*(a-d) by positivity)
  have u3 := mul_le_mul_of_nonneg_left (r.b06) (show (0:ℝ) ≤ b*c*(a-d) by positivity)
  have u4 := mul_le_mul_of_nonneg_left ((row17 r)) (show (0:ℝ) ≤ (a-b)*(a-c)*d by positivity)
  have u5 := mul_le_mul_of_nonneg_left (r.b05) (show (0:ℝ) ≤ b*(a-c)*d by positivity)
  have u6 := mul_le_mul_of_nonneg_left (r.b04) (show (0:ℝ) ≤ (a-b)*c*d by positivity)
  have u7 := mul_le_mul_of_nonneg_left (fixed0 r) (show (0:ℝ) ≤ b*c*d by positivity)
  linear_combination u0 + u1 + u2 + u3 + u4 + u5 + u6 + u7
noncomputable def base1 (x : Weights) (a b c d : ℝ) :=
      (x 0 - 1)*a*a*a +
      (x 1 - 0)*a*a*b +
      (x 2 - 0)*a*a*c +
      (x 3 - 0)*a*a*d +
      (x 4 - 0)*a*a*b +
      (x 5 - 0)*a*a*c +
      (x 6 - 0)*a*a*d +
      (x 7 - 1)*a*b*c +
      (x 8 - 0)*a*b*d +
      (x 9 - 0)*a*c*d +
      (x 20 - 0)*a*a*b +
      (x 21 - 0)*a*a*c +
      (x 22 - 0)*a*a*d +
      (x 23 - 0)*a*b*c +
      (x 24 - 0)*a*b*d +
      (x 25 - 1)*a*c*d +
      (x 26 - 0)*a*b*c +
      (x 27 - 1)*a*b*d +
      (x 28 - 0)*a*c*d +
      (x 29 - 0)*b*c*d
set_option maxHeartbeats 4000000 in
private lemma core1 (a b c d : ℝ) (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c) (d0 : 0 ≤ d) :
    base1 x a b c d ≤ b*c*d*(-peak x) := by
  have ac := bc.trans ab
  have ad := cd.trans ac
  have c0 := d0.trans cd
  have b0 := c0.trans bc
  have a0 := b0.trans ab
  have nab := sub_nonneg.mpr ab
  have nac := sub_nonneg.mpr ac
  have nad := sub_nonneg.mpr ad
  have nbc := sub_nonneg.mpr bc
  have ncd := sub_nonneg.mpr cd
  unfold base1
  have u0 := mul_le_mul_of_nonneg_left ((row13 r)) (show (0:ℝ) ≤ (a-b)*(a-c)*(a-d) by positivity)
  have u1 := mul_le_mul_of_nonneg_left ((row20 r)) (show (0:ℝ) ≤ b*(a-c)*(a-d) by positivity)
  have u2 := mul_le_mul_of_nonneg_left ((row21 r)) (show (0:ℝ) ≤ (a-b)*c*(a-d) by positivity)
  have u3 := mul_le_mul_of_nonneg_left (r.b16) (show (0:ℝ) ≤ b*c*(a-d) by positivity)
  have u4 := mul_le_mul_of_nonneg_left ((row23 r)) (show (0:ℝ) ≤ (a-b)*(a-c)*d by positivity)
  have u5 := mul_le_mul_of_nonneg_left (r.b15) (show (0:ℝ) ≤ b*(a-c)*d by positivity)
  have u6 := mul_le_mul_of_nonneg_left (r.b14) (show (0:ℝ) ≤ (a-b)*c*d by positivity)
  have u7 := mul_le_mul_of_nonneg_left (fixed1 r) (show (0:ℝ) ≤ b*c*d by positivity)
  linear_combination u0 + u1 + u2 + u3 + u4 + u5 + u6 + u7
noncomputable def base2 (x : Weights) (a b c d : ℝ) :=
      (x 0 - 1)*a*a*a +
      (x 1 - 0)*a*a*b +
      (x 2 - 0)*a*a*c +
      (x 3 - 0)*a*a*d +
      (x 10 - 0)*a*a*b +
      (x 11 - 0)*a*a*c +
      (x 12 - 0)*a*a*d +
      (x 13 - 0)*a*b*c +
      (x 14 - 1)*a*b*d +
      (x 15 - 0)*a*c*d +
      (x 20 - 0)*a*a*b +
      (x 21 - 0)*a*a*c +
      (x 22 - 0)*a*a*d +
      (x 23 - 0)*a*b*c +
      (x 24 - 0)*a*b*d +
      (x 25 - 1)*a*c*d +
      (x 30 - 1)*a*b*c +
      (x 31 - 0)*a*b*d +
      (x 32 - 0)*a*c*d +
      (x 33 - 0)*b*c*d
set_option maxHeartbeats 4000000 in
private lemma core2 (a b c d : ℝ) (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c) (d0 : 0 ≤ d) :
    base2 x a b c d ≤ b*c*d*(-peak x) := by
  have ac := bc.trans ab
  have ad := cd.trans ac
  have c0 := d0.trans cd
  have b0 := c0.trans bc
  have a0 := b0.trans ab
  have nab := sub_nonneg.mpr ab
  have nac := sub_nonneg.mpr ac
  have nad := sub_nonneg.mpr ad
  have nbc := sub_nonneg.mpr bc
  have ncd := sub_nonneg.mpr cd
  unfold base2
  have u0 := mul_le_mul_of_nonneg_left ((row13 r)) (show (0:ℝ) ≤ (a-b)*(a-c)*(a-d) by positivity)
  have u1 := mul_le_mul_of_nonneg_left ((row26 r)) (show (0:ℝ) ≤ b*(a-c)*(a-d) by positivity)
  have u2 := mul_le_mul_of_nonneg_left ((row27 r)) (show (0:ℝ) ≤ (a-b)*c*(a-d) by positivity)
  have u3 := mul_le_mul_of_nonneg_left (r.b26) (show (0:ℝ) ≤ b*c*(a-d) by positivity)
  have u4 := mul_le_mul_of_nonneg_left ((row29 r)) (show (0:ℝ) ≤ (a-b)*(a-c)*d by positivity)
  have u5 := mul_le_mul_of_nonneg_left (r.b25) (show (0:ℝ) ≤ b*(a-c)*d by positivity)
  have u6 := mul_le_mul_of_nonneg_left (r.b24) (show (0:ℝ) ≤ (a-b)*c*d by positivity)
  have u7 := mul_le_mul_of_nonneg_left (fixed2 r) (show (0:ℝ) ≤ b*c*d by positivity)
  linear_combination u0 + u1 + u2 + u3 + u4 + u5 + u6 + u7
noncomputable def base3 (x : Weights) (a b c d : ℝ) :=
      (x 0 - 1)*a*a*a*a +
      (x 1 - 0)*a*a*a*b +
      (x 2 - 0)*a*a*a*c +
      (x 3 - 0)*a*a*a*d +
      (x 4 - 0)*a*a*a*b +
      (x 5 - 0)*a*a*a*c +
      (x 6 - 0)*a*a*a*d +
      (x 7 - 1)*a*a*b*c +
      (x 8 - 0)*a*a*b*d +
      (x 9 - 0)*a*a*c*d +
      (x 10 - 0)*a*a*a*b +
      (x 11 - 0)*a*a*a*c +
      (x 12 - 0)*a*a*a*d +
      (x 13 - 0)*a*a*b*c +
      (x 14 - 1)*a*a*b*d +
      (x 15 - 0)*a*a*c*d +
      (x 16 - 0)*a*a*b*c +
      (x 17 - 0)*a*a*b*d +
      (x 18 - 1)*a*a*c*d +
      (x 19 - 0)*a*b*c*d +
      (x 20 - 0)*a*a*a*b +
      (x 21 - 0)*a*a*a*c +
      (x 22 - 0)*a*a*a*d +
      (x 23 - 0)*a*a*b*c +
      (x 24 - 0)*a*a*b*d +
      (x 25 - 1)*a*a*c*d +
      (x 26 - 0)*a*a*b*c +
      (x 27 - 1)*a*a*b*d +
      (x 28 - 0)*a*a*c*d +
      (x 29 - 0)*a*b*c*d +
      (x 30 - 1)*a*a*b*c +
      (x 31 - 0)*a*a*b*d +
      (x 32 - 0)*a*a*c*d +
      (x 33 - 0)*a*b*c*d +
      (x 34 - 0)*a*b*c*d
set_option maxHeartbeats 4000000 in
private lemma core3 (a b c d : ℝ) (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c) (d0 : 0 ≤ d) :
    base3 x a b c d ≤ a*b*c*d*(- (major x + 2*peak x)) := by
  have ac := bc.trans ab
  have ad := cd.trans ac
  have c0 := d0.trans cd
  have b0 := c0.trans bc
  have a0 := b0.trans ab
  have nab := sub_nonneg.mpr ab
  have nac := sub_nonneg.mpr ac
  have nad := sub_nonneg.mpr ad
  have nbc := sub_nonneg.mpr bc
  have ncd := sub_nonneg.mpr cd
  unfold base3
  have u0 := mul_le_mul_of_nonneg_left ((row13 r)) (show (0:ℝ) ≤ a*(a-b)*(a-c)*(a-d) by positivity)
  have u1 := mul_le_mul_of_nonneg_left (r.p56) (show (0:ℝ) ≤ a*b*(a-c)*(a-d) by positivity)
  have u2 := mul_le_mul_of_nonneg_left (r.p46) (show (0:ℝ) ≤ a*(a-b)*c*(a-d) by positivity)
  have u3 := mul_le_mul_of_nonneg_left ((row34 r)) (show (0:ℝ) ≤ a*b*c*(a-d) by positivity)
  have u4 := mul_le_mul_of_nonneg_left (r.p45) (show (0:ℝ) ≤ a*(a-b)*(a-c)*d by positivity)
  have u5 := mul_le_mul_of_nonneg_left ((row36 r)) (show (0:ℝ) ≤ a*b*(a-c)*d by positivity)
  have u6 := mul_le_mul_of_nonneg_left ((row37 r)) (show (0:ℝ) ≤ a*(a-b)*c*d by positivity)
  have u7 := mul_le_mul_of_nonneg_left (total r) (show (0:ℝ) ≤ a*b*c*d by positivity)
  linear_combination u0 + u1 + u2 + u3 + u4 + u5 + u6 + u7
noncomputable def edge0 (x : Weights) (a b c d : ℝ) :=
      (x 0 - 1)*a*a +
      (x 1 - 0)*a*b +
      (x 2 - 0)*a*c +
      (x 3 - 0)*a*d +
      (x 4 - 0)*a*b +
      (x 5 - 0)*a*c +
      (x 6 - 0)*a*d +
      (x 7 - 1)*b*c +
      (x 8 - 0)*b*d +
      (x 9 - 0)*c*d
noncomputable def edge1 (x : Weights) (a b c d : ℝ) :=
      (x 0 - 1)*a*a +
      (x 1 - 0)*a*b +
      (x 2 - 0)*a*c +
      (x 3 - 0)*a*d +
      (x 10 - 0)*a*b +
      (x 11 - 0)*a*c +
      (x 12 - 0)*a*d +
      (x 13 - 0)*b*c +
      (x 14 - 1)*b*d +
      (x 15 - 0)*c*d
noncomputable def edge2 (x : Weights) (a b c d : ℝ) :=
      (x 0 - 1)*a*a +
      (x 1 - 0)*a*b +
      (x 2 - 0)*a*c +
      (x 3 - 0)*a*d +
      (x 20 - 0)*a*b +
      (x 21 - 0)*a*c +
      (x 22 - 0)*a*d +
      (x 23 - 0)*b*c +
      (x 24 - 0)*b*d +
      (x 25 - 1)*c*d
set_option maxHeartbeats 4000000 in
private lemma pair1 (a b c d : ℝ) (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c) (d0 : 0 ≤ d) :
    edge0 x a b c d ≤ d^2*vEx x := by
  have ac := bc.trans ab
  have ad := cd.trans ac
  have c0 := d0.trans cd
  have b0 := c0.trans bc
  have a0 := b0.trans ab
  have nab := sub_nonneg.mpr ab
  have nac := sub_nonneg.mpr ac
  have nad := sub_nonneg.mpr ad
  have nbc := sub_nonneg.mpr bc
  have ncd := sub_nonneg.mpr cd
  unfold edge0 vEx
  have u22 := mul_le_mul_of_nonneg_left ((row13 r)) (show (0:ℝ) ≤ (a-b)*(a-b) by positivity)
  have u23 := mul_le_mul_of_nonneg_left ((row38 r)) (show (0:ℝ) ≤ (a-b)*(b-c) by positivity)
  have u24 := mul_le_mul_of_nonneg_left ((row39 r)) (show (0:ℝ) ≤ (a-b)*(c-d) by positivity)
  have u25 := mul_le_mul_of_nonneg_left ((row40 r)) (show (0:ℝ) ≤ (a-b)*d by positivity)
  have u33 := mul_le_mul_of_nonneg_left ((row41 r)) (show (0:ℝ) ≤ (b-c)*(b-c) by positivity)
  have u34 := mul_le_mul_of_nonneg_left ((row42 r)) (show (0:ℝ) ≤ (b-c)*(c-d) by positivity)
  have u35 := mul_le_mul_of_nonneg_left ((row43 r)) (show (0:ℝ) ≤ (b-c)*d by positivity)
  have u44 := mul_le_mul_of_nonneg_left ((row44 r)) (show (0:ℝ) ≤ (c-d)*(c-d) by positivity)
  have u45 := mul_le_mul_of_nonneg_left ((row45 r)) (show (0:ℝ) ≤ (c-d)*d by positivity)
  linear_combination u22 + u23 + u24 + u25 + u33 + u34 + u35 + u44 + u45
set_option maxHeartbeats 4000000 in
private lemma pair2 (a b c d : ℝ) (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c) (d0 : 0 ≤ d) :
    edge0 x a b c d + edge1 x a b c d ≤ c*d*jointEx x := by
  have ac := bc.trans ab
  have ad := cd.trans ac
  have c0 := d0.trans cd
  have b0 := c0.trans bc
  have a0 := b0.trans ab
  have nab := sub_nonneg.mpr ab
  have nac := sub_nonneg.mpr ac
  have nad := sub_nonneg.mpr ad
  have nbc := sub_nonneg.mpr bc
  have ncd := sub_nonneg.mpr cd
  unfold edge0 edge1 jointEx
  have u22 := mul_le_mul_of_nonneg_left ((row46 r)) (show (0:ℝ) ≤ (a-b)*(a-b) by positivity)
  have u23 := mul_le_mul_of_nonneg_left ((row47 r)) (show (0:ℝ) ≤ (a-b)*(b-c) by positivity)
  have u24 := mul_le_mul_of_nonneg_left ((row48 r)) (show (0:ℝ) ≤ (a-b)*(c-d) by positivity)
  have u25 := mul_le_mul_of_nonneg_left ((row49 r)) (show (0:ℝ) ≤ (a-b)*d by positivity)
  have u33 := mul_le_mul_of_nonneg_left ((row50 r)) (show (0:ℝ) ≤ (b-c)*(b-c) by positivity)
  have u34 := mul_le_mul_of_nonneg_left ((row51 r)) (show (0:ℝ) ≤ (b-c)*(c-d) by positivity)
  have u35 := mul_le_mul_of_nonneg_left ((row52 r)) (show (0:ℝ) ≤ (b-c)*d by positivity)
  have u44 := mul_le_mul_of_nonneg_left ((row53 r)) (show (0:ℝ) ≤ (c-d)*(c-d) by positivity)
  have u45 := mul_le_mul_of_nonneg_left ((row53 r)) (show (0:ℝ) ≤ (c-d)*d by positivity)
  have u55 := mul_le_mul_of_nonneg_left ((le_refl (0:ℝ))) (show (0:ℝ) ≤ d*d by positivity)
  linear_combination u22 + u23 + u24 + u25 + u33 + u34 + u35 + u44 + u45 + u55
set_option maxHeartbeats 4000000 in
private lemma pair3 (a b c d : ℝ) (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c) (d0 : 0 ≤ d) :
    edge0 x a b c d + edge1 x a b c d + edge2 x a b c d ≤ 0 := by
  have ac := bc.trans ab
  have ad := cd.trans ac
  have c0 := d0.trans cd
  have b0 := c0.trans bc
  have a0 := b0.trans ab
  have nab := sub_nonneg.mpr ab
  have nac := sub_nonneg.mpr ac
  have nad := sub_nonneg.mpr ad
  have nbc := sub_nonneg.mpr bc
  have ncd := sub_nonneg.mpr cd
  unfold edge0 edge1 edge2
  have u22 := mul_le_mul_of_nonneg_left ((row54 r)) (show (0:ℝ) ≤ (a-b)*(a-b) by positivity)
  have u23 := mul_le_mul_of_nonneg_left ((row55 r)) (show (0:ℝ) ≤ (a-b)*(b-c) by positivity)
  have u24 := mul_le_mul_of_nonneg_left ((row56 r)) (show (0:ℝ) ≤ (a-b)*(c-d) by positivity)
  have u25 := mul_le_mul_of_nonneg_left ((row57 r)) (show (0:ℝ) ≤ (a-b)*d by positivity)
  have u33 := mul_le_mul_of_nonneg_left ((row58 r)) (show (0:ℝ) ≤ (b-c)*(b-c) by positivity)
  have u34 := mul_le_mul_of_nonneg_left ((row59 r)) (show (0:ℝ) ≤ (b-c)*(c-d) by positivity)
  have u35 := mul_le_mul_of_nonneg_left ((row60 r)) (show (0:ℝ) ≤ (b-c)*d by positivity)
  have u44 := mul_le_mul_of_nonneg_left ((row61 r)) (show (0:ℝ) ≤ (c-d)*(c-d) by positivity)
  have u45 := mul_le_mul_of_nonneg_left ((row62 r)) (show (0:ℝ) ≤ (c-d)*d by positivity)
  have u55 := mul_le_mul_of_nonneg_left ((row63 r)) (show (0:ℝ) ≤ d*d by positivity)
  linear_combination u22 + u23 + u24 + u25 + u33 + u34 + u35 + u44 + u45 + u55
noncomputable def triple (x : Weights) (a b c d : ℝ) :=
      (x 0 - 1)*a +
      (x 1 - 0)*b +
      (x 2 - 0)*c +
      (x 3 - 0)*d
private lemma trio (a b c d : ℝ) (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c) (d0 : 0 ≤ d) : triple x a b c d ≤ 0 := by
  have ac := bc.trans ab
  have ad := cd.trans ac
  have c0 := d0.trans cd
  have b0 := c0.trans bc
  have a0 := b0.trans ab
  have nab := sub_nonneg.mpr ab
  have nac := sub_nonneg.mpr ac
  have nad := sub_nonneg.mpr ad
  have nbc := sub_nonneg.mpr bc
  have ncd := sub_nonneg.mpr cd
  unfold triple
  linear_combination a * r.t012 + (a-b)*r.n1 + (a-c)*r.n2 + (a-d)*r.n3
noncomputable def gain (x : Weights) (h k q a b c d : ℝ) :=
      (x 0 - 1)*(a+h+k+q)*(a+k+q)*(a+q)*a +
      (x 1 - 0)*(a+h+k+q)*(a+k+q)*(a+q)*b +
      (x 2 - 0)*(a+h+k+q)*(a+k+q)*(a+q)*c +
      (x 3 - 0)*(a+h+k+q)*(a+k+q)*(a+q)*d +
      (x 4 - 0)*(a+h+k+q)*(a+k+q)*a*b +
      (x 5 - 0)*(a+h+k+q)*(a+k+q)*a*c +
      (x 6 - 0)*(a+h+k+q)*(a+k+q)*a*d +
      (x 7 - 1)*(a+h+k+q)*(a+k+q)*b*c +
      (x 8 - 0)*(a+h+k+q)*(a+k+q)*b*d +
      (x 9 - 0)*(a+h+k+q)*(a+k+q)*c*d +
      (x 10 - 0)*(a+h+k+q)*(a+q)*a*b +
      (x 11 - 0)*(a+h+k+q)*(a+q)*a*c +
      (x 12 - 0)*(a+h+k+q)*(a+q)*a*d +
      (x 13 - 0)*(a+h+k+q)*(a+q)*b*c +
      (x 14 - 1)*(a+h+k+q)*(a+q)*b*d +
      (x 15 - 0)*(a+h+k+q)*(a+q)*c*d +
      (x 16 - 0)*(a+h+k+q)*a*b*c +
      (x 17 - 0)*(a+h+k+q)*a*b*d +
      (x 18 - 1)*(a+h+k+q)*a*c*d +
      (x 19 - 0)*(a+h+k+q)*b*c*d +
      (x 20 - 0)*(a+k+q)*(a+q)*a*b +
      (x 21 - 0)*(a+k+q)*(a+q)*a*c +
      (x 22 - 0)*(a+k+q)*(a+q)*a*d +
      (x 23 - 0)*(a+k+q)*(a+q)*b*c +
      (x 24 - 0)*(a+k+q)*(a+q)*b*d +
      (x 25 - 1)*(a+k+q)*(a+q)*c*d +
      (x 26 - 0)*(a+k+q)*a*b*c +
      (x 27 - 1)*(a+k+q)*a*b*d +
      (x 28 - 0)*(a+k+q)*a*c*d +
      (x 29 - 0)*(a+k+q)*b*c*d +
      (x 30 - 1)*(a+q)*a*b*c +
      (x 31 - 0)*(a+q)*a*b*d +
      (x 32 - 0)*(a+q)*a*c*d +
      (x 33 - 0)*(a+q)*b*c*d +
      (x 34 - 0)*a*b*c*d
noncomputable def first (x : Weights) (h k q a b c d : ℝ) :=
      (x 0 - 1)*(a+q)*a +
      (x 1 - 0)*(a+q)*b +
      (x 2 - 0)*(a+q)*c +
      (x 3 - 0)*(a+q)*d +
      (x 4 - 0)*a*b +
      (x 5 - 0)*a*c +
      (x 6 - 0)*a*d +
      (x 7 - 1)*b*c +
      (x 8 - 0)*b*d +
      (x 9 - 0)*c*d
noncomputable def second (x : Weights) (h k q a b c d : ℝ) :=
      (x 0 - 1)*(a+k+q)*a +
      (x 1 - 0)*(a+k+q)*b +
      (x 2 - 0)*(a+k+q)*c +
      (x 3 - 0)*(a+k+q)*d +
      (x 10 - 0)*a*b +
      (x 11 - 0)*a*c +
      (x 12 - 0)*a*d +
      (x 13 - 0)*b*c +
      (x 14 - 1)*b*d +
      (x 15 - 0)*c*d
set_option maxHeartbeats 8000000 in
theorem signed (h k q a b c d s : ℝ) (h0 : 0 ≤ h) (k0 : 0 ≤ k) (q0 : 0 ≤ q)
    (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c) (d0 : 0 ≤ d)
    (s0 : 0 ≤ s) (sg : s ≤ h*q) :
    7*gain x h k q a b c d -
      s*(first x h k q a b c d + second x h k q a b c d) -
      k*(h+k+q)*first x h k q a b c d ≤
    6*k*(h+k+q)*d^2*major x+(7*h*q-s)*c*d*peak x -
      7*b*c*d*(a*(major x+2*peak x)+(h+2*k+3*q)*peak x) := by
  have ac := bc.trans ab
  have ad := cd.trans ac
  have c0 := d0.trans cd
  have b0 := c0.trans bc
  have a0 := b0.trans ab
  have nab := sub_nonneg.mpr ab
  have nac := sub_nonneg.mpr ac
  have nad := sub_nonneg.mpr ad
  have nbc := sub_nonneg.mpr bc
  have ncd := sub_nonneg.mpr cd
  have cG : 0 ≤ 7*h*q-s := by nlinarith
  have tri : 0 ≤ 7*(h+k+q)*(k+q)*q-(s+k*(h+k+q))*q-s*(k+q) := by
    have m := mul_le_mul_of_nonneg_right sg (show 0 ≤ k+2*q by positivity)
    have p : 0 ≤ 5*h*k*q+5*h*q^2+6*k^2*q+13*k*q^2+7*q^3 := by positivity
    linarith only [m,p]
  have e0 : vEx x ≤ major x := le_max_left _ _
  have e1 : jointEx x ≤ peak x := le_max_left _ _
  have u0 := mul_le_mul_of_nonneg_left (core0 r a b c d ab bc cd d0) (show (0:ℝ) ≤ 7*(h+k+q) by positivity)
  have u1 := mul_le_mul_of_nonneg_left (core1 r a b c d ab bc cd d0) (show (0:ℝ) ≤ 7*(k+q) by positivity)
  have u2 := mul_le_mul_of_nonneg_left (core2 r a b c d ab bc cd d0) (show (0:ℝ) ≤ 7*q by positivity)
  have u3 := mul_le_mul_of_nonneg_left (core3 r a b c d ab bc cd d0) (show (0:ℝ) ≤ 7 by positivity)
  have u4 := mul_le_mul_of_nonneg_left (pair1 r a b c d ab bc cd d0) (show (0:ℝ) ≤ 6*k*(h+k+q) by positivity)
  have u5 := mul_le_mul_of_nonneg_left (pair2 r a b c d ab bc cd d0) cG
  have u6 := mul_le_mul_of_nonneg_left (pair3 r a b c d ab bc cd d0) (show (0:ℝ) ≤ 7*(k+q)*q by positivity)
  have u7 := mul_le_mul_of_nonneg_left (trio r a b c d ab bc cd d0) tri
  have u8 := mul_le_mul_of_nonneg_left (e0) (show (0:ℝ) ≤ 6*k*(h+k+q)*d^2 by positivity)
  have u9 := mul_le_mul_of_nonneg_left (e1) (show (0:ℝ) ≤ (7*h*q-s)*c*d by positivity)
  unfold gain first second
  unfold base0 at u0
  unfold base1 at u1
  unfold base2 at u2
  unfold base3 at u3
  unfold edge0 at u4
  unfold edge0 edge1 at u5
  unfold edge0 edge1 edge2 at u6
  unfold triple at u7
  linear_combination u0 + u1 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9
end Seven.Packing

namespace Seven.Packing


noncomputable def calcSum (X : EdgeSet → ℝ) (h k q a b c d : ℝ) (l : EdgeSet) : ℝ :=
  let p : Fin 7 → ℝ := ![a+h+k+q,a+k+q,a+q,a,b,c,d]
  (allSets.filter (fun e => l.all (fun i => e.contains i))).foldl
      (fun z e => z+(e.filter (fun i => !l.contains i)).foldl (fun r i => r*p i)
        (X e - if (e.map Fin.val).foldl Nat.xor 0 = 0 then (1:ℝ) else 0)) 0

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
private lemma calc_gain (X : EdgeSet → ℝ) (h k q a b c d : ℝ) :
    calcSum X h k q a b c d [] = gain (vec X) h k q a b c d := by
  change (0 + (X [0,1,2,3] - 1)*(a+h+k+q)*(a+k+q)*(a+q)*a +
      (X [0,1,2,4] - 0)*(a+h+k+q)*(a+k+q)*(a+q)*b +
      (X [0,1,2,5] - 0)*(a+h+k+q)*(a+k+q)*(a+q)*c +
      (X [0,1,2,6] - 0)*(a+h+k+q)*(a+k+q)*(a+q)*d +
      (X [0,1,3,4] - 0)*(a+h+k+q)*(a+k+q)*a*b +
      (X [0,1,3,5] - 0)*(a+h+k+q)*(a+k+q)*a*c +
      (X [0,1,3,6] - 0)*(a+h+k+q)*(a+k+q)*a*d +
      (X [0,1,4,5] - 1)*(a+h+k+q)*(a+k+q)*b*c +
      (X [0,1,4,6] - 0)*(a+h+k+q)*(a+k+q)*b*d +
      (X [0,1,5,6] - 0)*(a+h+k+q)*(a+k+q)*c*d +
      (X [0,2,3,4] - 0)*(a+h+k+q)*(a+q)*a*b +
      (X [0,2,3,5] - 0)*(a+h+k+q)*(a+q)*a*c +
      (X [0,2,3,6] - 0)*(a+h+k+q)*(a+q)*a*d +
      (X [0,2,4,5] - 0)*(a+h+k+q)*(a+q)*b*c +
      (X [0,2,4,6] - 1)*(a+h+k+q)*(a+q)*b*d +
      (X [0,2,5,6] - 0)*(a+h+k+q)*(a+q)*c*d +
      (X [0,3,4,5] - 0)*(a+h+k+q)*a*b*c +
      (X [0,3,4,6] - 0)*(a+h+k+q)*a*b*d +
      (X [0,3,5,6] - 1)*(a+h+k+q)*a*c*d +
      (X [0,4,5,6] - 0)*(a+h+k+q)*b*c*d +
      (X [1,2,3,4] - 0)*(a+k+q)*(a+q)*a*b +
      (X [1,2,3,5] - 0)*(a+k+q)*(a+q)*a*c +
      (X [1,2,3,6] - 0)*(a+k+q)*(a+q)*a*d +
      (X [1,2,4,5] - 0)*(a+k+q)*(a+q)*b*c +
      (X [1,2,4,6] - 0)*(a+k+q)*(a+q)*b*d +
      (X [1,2,5,6] - 1)*(a+k+q)*(a+q)*c*d +
      (X [1,3,4,5] - 0)*(a+k+q)*a*b*c +
      (X [1,3,4,6] - 1)*(a+k+q)*a*b*d +
      (X [1,3,5,6] - 0)*(a+k+q)*a*c*d +
      (X [1,4,5,6] - 0)*(a+k+q)*b*c*d +
      (X [2,3,4,5] - 1)*(a+q)*a*b*c +
      (X [2,3,4,6] - 0)*(a+q)*a*b*d +
      (X [2,3,5,6] - 0)*(a+q)*a*c*d +
      (X [2,4,5,6] - 0)*(a+q)*b*c*d +
      (X [3,4,5,6] - 0)*a*b*c*d) = _
  rw [zero_add]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
private lemma calc_first (X : EdgeSet → ℝ) (h k q a b c d : ℝ) :
    calcSum X h k q a b c d [0,1] = first (vec X) h k q a b c d := by
  change (0 + (X [0,1,2,3] - 1)*(a+q)*a +
      (X [0,1,2,4] - 0)*(a+q)*b +
      (X [0,1,2,5] - 0)*(a+q)*c +
      (X [0,1,2,6] - 0)*(a+q)*d +
      (X [0,1,3,4] - 0)*a*b +
      (X [0,1,3,5] - 0)*a*c +
      (X [0,1,3,6] - 0)*a*d +
      (X [0,1,4,5] - 1)*b*c +
      (X [0,1,4,6] - 0)*b*d +
      (X [0,1,5,6] - 0)*c*d) = _
  rw [zero_add]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
private lemma calc_second (X : EdgeSet → ℝ) (h k q a b c d : ℝ) :
    calcSum X h k q a b c d [0,2] = second (vec X) h k q a b c d := by
  change (0 + (X [0,1,2,3] - 1)*(a+k+q)*a +
      (X [0,1,2,4] - 0)*(a+k+q)*b +
      (X [0,1,2,5] - 0)*(a+k+q)*c +
      (X [0,1,2,6] - 0)*(a+k+q)*d +
      (X [0,2,3,4] - 0)*a*b +
      (X [0,2,3,5] - 0)*a*c +
      (X [0,2,3,6] - 0)*a*d +
      (X [0,2,4,5] - 0)*b*c +
      (X [0,2,4,6] - 1)*b*d +
      (X [0,2,5,6] - 0)*c*d) = _
  rw [zero_add]
  rfl

noncomputable def totalThrough (X : EdgeSet → ℝ) (j : Fin 7) : ℝ :=
  let L i k l := X [0,i,k,l]
  L 1 2 3+L 1 2 4+L 1 2 5+L 1 2 6+L j 3 4+L j 3 5+L j 3 6+L j 4 5+L j 4 6+L j 5 6

private lemma toPeak (X : EdgeSet → ℝ) :
    peak (vec X) = max (totalThrough X 1+totalThrough X 2-4) (major (vec X)/2) := by
  unfold peak jointEx
  congr 1
  change (2*X [0,1,2,3] + 2*X [0,1,2,4] + 2*X [0,1,2,5] + 2*X [0,1,2,6] + X [0,1,3,4] + X [0,1,3,5] + X [0,1,3,6] + X [0,1,4,5] + X [0,1,4,6] + X [0,1,5,6] + X [0,2,3,4] + X [0,2,3,5] + X [0,2,3,6] + X [0,2,4,5] + X [0,2,4,6] + X [0,2,5,6] - 4) = _
  unfold totalThrough
  ring

end Seven.Packing

open Seven.Packing

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_stabilizer_renyi_entropy_schmidt_rank_seven_R1_H3_R1_H1_R1.H3 := by
  intro X
  dsimp only
  rintro ⟨nn,tri,om,inc⟩ h k q a b c d s h0 k0 q0 ab bc cd d0 eq s0 sg
  let z := vec X
  have rows : Rows z := rowInput X nn tri om inc
  have h1 := signed rows h k q a b c d s h0 k0 q0 ab bc cd d0 s0 sg
  have b0 := d0.trans (cd.trans bc)
  have v0 : 0 ≤ major z := le_max_right _ _
  have w0 : 0 ≤ peak z := le_trans (div_nonneg v0 (by norm_num)) (le_max_right _ _)
  have d1 : d^2 ≤ 1 := by nlinarith only [eq,mul_le_mul_of_nonneg_right cd d0]
  have z1 := mul_le_mul_of_nonneg_left d1 (show 0 ≤ 6*k*(h+k+q)*major z by positivity)
  have y := mul_le_mul_of_nonneg_left ab (show 0 ≤ b*(major z+2*peak z) by positivity)
  have e := congrArg (fun t : ℝ => (7*h*q-s)*t*peak z -
        7*b*t*(a*(major z+2*peak z)+(h+2*k+3*q)*peak z)) eq
  have good : 24*(7*gain z h k q a b c d -
      s*(first z h k q a b c d + second z h k q a b c d) -
      k*(h+k+q)*first z h k q a b c d) ≤ 144*(major z)*(k*(h+k+q))+(168*h*q-24*s)*(peak z)-168*(((major z)+2*(peak z))*b^2+(peak z)*b*(h+2*k+3*q)) := by
    linarith only [e,h1,z1,y]
  unfold z at good
  rw [← calc_gain,← calc_first,← calc_second,toPeak] at good
  exact good
