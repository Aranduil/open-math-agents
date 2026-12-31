import OMAStatements.S_sync_merge_given_state_linear
import Mathlib

/-!
反例用两个字母。clock 让两条链前进，第一条链在末端停住，
第二条链的最后 4c 个位置构成一个环。gate 把状态送回起始区域。
长串 clock 之后，gate 把第一条链的末端送到第二条链的起点，
把环上的点（除出口外）压到离起点至少 c 的一段。

与 Nazeeh Abdul-Hadi 的《Superlinear state avoidance in binary synchronizing
automata》一样，这里用两个字母控制一次操作的代价。合并问题需要
对任意两条有关的轨迹保持分离，下面用环距的下界实现这一点。

状态直接编号：x < 9c 是第二条链，9c + i (i ≤ 5c) 是第一条链，14c + 1 是 hub。
-/

namespace MergeCounterexample

open OMA.S_sync_merge_given_state_linear

def project (c i : ℕ) : ℕ :=
  if i < 4*c then i else if i < 5*c then i-4*c else c+(i-5*c)/3

def tick (c x : ℕ) : ℕ := if x+1 = 9*c then 5*c else if x < 14*c then x+1 else x

def gate (c x : ℕ) : ℕ :=
  if x+1 = 9*c then 14*c+1 else if x < 9*c then project c x
  else if x < 14*c then 14*c+1 else if x = 14*c then 0 else 9*c

def step (c x : ℕ) (a : Fin 2) : ℕ := if a = 0 then tick c x else gate c x

def walk (c x : ℕ) (w : List (Fin 2)) : ℕ := w.foldl (step c) x

variable {c d e t k x y r : ℕ}

theorem walk_append (c x : ℕ) (u v) : walk c x (u ++ v) = walk c (walk c x u) v := List.foldl_append

-- 自上次 gate 起已经读了 t 个 clock，计数在 5c 处饱和。
def Window (c t x : ℕ) : Prop := x = 14*c+1 ∨ x = 9*c+t ∨ t ≤ x ∧ x < t+4*c

def Apart (c d x y : ℕ) : Prop :=
  x ≠ y ∧ (x < 9*c → y < 9*c → (x+d ≤ y ∨ y+d ≤ x) ∧ x+d ≤ y+4*c ∧ y+d ≤ x+4*c)

theorem tick_window (ht : t ≤ 5*c) (h : Window c t x) :
    Window c (min (t+1) (5*c)) (tick c x) := by
  unfold Window tick at *
  split_ifs <;> omega

theorem tick_apart (ht : t ≤ 5*c) (hx : Window c t x) (hy : Window c t y)
    (h : Apart c d x y) : Apart c d (tick c x) (tick c y) := by
  unfold Window Apart tick at *
  split_ifs <;> omega

theorem gate_window (hc : 0 < c) (h : x < 14*c+2) : Window c 0 (gate c x) := by
  unfold Window gate project
  split_ifs <;> omega

-- 短串只会引起循环平移。长串后环距仍至少为原环距的三分之一（向下取整）。
theorem gate_apart (ht : t ≤ 5*c) (hx : Window c t x) (hy : Window c t y)
    (h : Apart c d x y) (h0 : 0 < e) (he : e ≤ c) (cost : t < c ∧ e ≤ d ∨ 3*e ≤ d) :
    Apart c e (gate c x) (gate c y) := by
  unfold Window Apart gate project at *
  split_ifs <;> omega

-- 剩余字长连同当前计数小于 (k+1)c 时，至多还能承受 k 次有代价的投影。
theorem protected_walk (hc : 0 < c) (w : List (Fin 2))
    (ht : t ≤ 5*c) (hx : Window c t x) (hy : Window c t y)
    (hk : 3^k ≤ c) (h : Apart c (3^k) x y) (len : w.length + t < (k+1)*c) :
    walk c x w ≠ walk c y w := by
  induction w generalizing x y t k with
  | nil => exact h.1
  | cons a w ih =>
    rw [List.length_cons] at len
    change walk c (step c x a) w ≠ walk c (step c y a) w
    unfold step
    split
    · exact ih (min_le_right _ _) (tick_window ht hx) (tick_window ht hy) hk
        (tick_apart ht hx hy h) (by omega)
    · have bound : ∀ z, Window c t z → z < 14*c+2 := fun z hz => by unfold Window at hz; omega
      have up := gate_window hc (bound x hx)
      have uq := gate_window hc (bound y hy)
      by_cases short : t < c
      · exact ih (Nat.zero_le _) up uq hk
          (gate_apart ht hx hy h (by positivity) hk (.inl ⟨short, le_rfl⟩)) (by omega)
      · cases k with
        | zero => simp at len; omega
        | succ j =>
          rw [pow_succ] at hk h
          have hj : 3^j ≤ c := by omega
          rw [Nat.succ_mul] at len
          exact ih (Nat.zero_le _) up uq hj
            (gate_apart ht hx hy h (by positivity) hj (.inr (by omega))) (by omega)

theorem hub_separated (hc : 0 < c) (hk : 3^k ≤ c) (w : List (Fin 2))
    (hx : x < 14*c+2) (hne : x ≠ 14*c+1) (len : w.length < (k+1)*c) :
    walk c (14*c+1) w ≠ walk c x w := by
  induction w generalizing x with
  | nil => exact hne.symm
  | cons a w ih =>
    rw [List.length_cons] at len
    change walk c (step c (14*c+1) a) w ≠ walk c (step c x a) w
    unfold step
    split
    · have h : tick c (14*c+1) = 14*c+1 ∧ tick c x < 14*c+2 ∧ tick c x ≠ 14*c+1 := by
        unfold tick; split_ifs <;> omega
      rw [h.1]
      exact ih h.2.1 h.2.2 (by omega)
    · exact protected_walk hc w (Nat.zero_le _) (gate_window hc (by omega)) (gate_window hc hx) hk
        (by unfold Apart gate project; split_ifs <;> omega) (by omega)

-- 同步字和强连通性。
def clocks (n : ℕ) : List (Fin 2) := List.replicate n 0

theorem walk_clocks {n : ℕ} (h : x+n < 9*c ∨ 9*c ≤ x) :
    walk c x (clocks n) = min (x+n) (max x (14*c)) := by
  induction n generalizing x with
  | zero => change x = _; omega
  | succ n ih =>
    change walk c (tick c x) (clocks n) = _
    unfold tick
    split_ifs <;> rw [ih (by omega)] <;> omega

def block (c : ℕ) := clocks (5*c) ++ [1]

-- 对 c = 2r+1，x ↦ c + ⌊x/3⌋ 的唯一固定点是 3r+1。
-- 为出口、hub 和 lane 依次分配更大的权重，保证它们也进入收敛区。
def weight (c x : ℕ) : ℕ :=
  if x = 14*c+1 then 4*c+2 else if x = 9*c then 4*c+1
  else if x+1 = 4*c then 4*c+3 else (x - 3*c/2) + (3*c/2 - x)

theorem block_decreases (hc : c = 2*r+1) (h : Window c 0 x) (hw : weight c x ≤ k+1) :
    Window c 0 (walk c x (block c)) ∧ weight c (walk c x (block c)) ≤ k := by
  rw [block, walk_append, walk_clocks (by unfold Window at h; omega)]
  change Window c 0 (gate c _) ∧ weight c (gate c _) ≤ k
  unfold Window weight at *
  rcases h with rfl | rfl | h
  · rw [show gate c (min (14*c+1+5*c) (max (14*c+1) (14*c))) = 9*c by
      unfold gate; split_ifs <;> omega]
    split_ifs at * <;> omega
  · rw [show gate c (min (9*c+0+5*c) (max (9*c+0) (14*c))) = 0 by unfold gate; split_ifs <;> omega]
    split_ifs at * <;> omega
  · rw [show gate c (min (x+5*c) (max x (14*c))) = if x+1 = 4*c then 14*c+1 else c+x/3 by
      unfold gate project; split_ifs <;> omega]
    split_ifs at * <;> omega

theorem walk_blocks (hc : c = 2*r+1) (m : ℕ) :
    ∃ w, ∀ x, Window c 0 x → weight c x ≤ m → walk c x w = 3*c/2 := by
  induction m with
  | zero =>
    refine ⟨[], fun x h hw => ?_⟩
    change x = _
    unfold Window weight at *
    split_ifs at hw <;> omega
  | succ m ih =>
    obtain ⟨w, ih⟩ := ih
    refine ⟨block c ++ w, fun x h hw => ?_⟩
    obtain ⟨h1, h2⟩ := block_decreases hc h hw
    rw [walk_append]
    exact ih _ h1 h2

theorem walk_reset (hc : c = 2*r+1) : ∃ w, ∀ x < 14*c+2, walk c x w = 3*c/2 := by
  obtain ⟨w, hw⟩ := walk_blocks hc (4*c+3)
  refine ⟨1 :: w, fun x hx => ?_⟩
  have h := gate_window (by omega) hx
  exact (hw _ h (by unfold weight Window at *; split_ifs <;> omega) :)

theorem from_hub (h : x < 14*c+2) : ∃ v, walk c (14*c+1) v = x := by
  by_cases hx : x = 14*c+1
  · exact ⟨[], hx.symm⟩
  have h9 : gate c (14*c+1) = 9*c := by unfold gate; split_ifs <;> omega
  by_cases hl : 9*c ≤ x
  · refine ⟨1 :: clocks (x-9*c), ?_⟩
    change walk c (gate c (14*c+1)) _ = _
    rw [h9, walk_clocks (by omega)]
    omega
  · refine ⟨1 :: (block c ++ clocks x), ?_⟩
    change walk c (gate c (14*c+1)) _ = _
    rw [h9, walk_append, block, walk_append, walk_clocks (.inr le_rfl)]
    change walk c (gate c _) _ = _
    rw [show gate c (min (9*c+5*c) (max (9*c) (14*c))) = 0 by unfold gate; split_ifs <;> omega,
      walk_clocks (by omega)]
    omega

def δ (c : ℕ) (i : Fin (14*c+2)) (a : Fin 2) : Fin (14*c+2) :=
  ⟨step c i a, by unfold step tick gate project; split_ifs <;> omega⟩

theorem val_run (i : Fin (14*c+2)) (w) : (run (δ c) i w).val = walk c i w :=
  (List.foldl_hom Fin.val fun _ _ => rfl).symm

theorem connected (hc : c = 2*r+1) : IsStronglyConnected (δ c) := by
  intro i j
  obtain ⟨u, hu⟩ := walk_reset hc
  obtain ⟨v, hv⟩ := from_hub j.isLt
  refine ⟨u ++ (clocks (9*c-1-3*c/2) ++ [1]) ++ v, Fin.ext ?_⟩
  rw [val_run, walk_append, walk_append, walk_append, hu _ i.isLt, walk_clocks (by omega)]
  change walk c (gate c _) v = _
  rwa [show gate c (min (3*c/2+(9*c-1-3*c/2)) (max (3*c/2) (14*c))) = 14*c+1 by
    unfold gate; split_ifs <;> omega]

theorem synchronizing (hc : c = 2*r+1) : IsSynchronizing (δ c) := by
  obtain ⟨w, hw⟩ := walk_reset hc
  exact ⟨w, fun i j => Fin.ext (by rw [val_run, val_run, hw _ i.isLt, hw _ j.isLt])⟩

end MergeCounterexample

open MergeCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_sync_merge_given_state_linear.main) := by
  rintro ⟨C, hC⟩
  let c := 2*3^(16*C)+1
  have hc : 0 < c := by positivity
  obtain ⟨j, hji, w, hw, heq⟩ := hC (14*c+2) 2 (δ c) (by omega) (connected rfl) (synchronizing rfl)
    ⟨14*c+1, by omega⟩
  refine hub_separated hc (k := 16*C) (by omega) w j.isLt (Fin.val_ne_of_ne hji) ?_ ?_
  · rw [Nat.succ_mul]
    linarith [Nat.mul_le_mul_left C (show 14*c+2 ≤ 16*c by omega)]
  · simpa only [val_run] using congrArg Fin.val heq
