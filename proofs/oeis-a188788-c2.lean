import OMAStatements.S_oeis_a188788_c2
import Mathlib.Tactic

namespace OMA.P_oeis_a188788_c2
open OMA.S_oeis_a188788_c2

private def spanOf (visited : List Point) : ℕ × ℕ × ℕ × ℕ :=
  let lo (i : ℕ) := visited.foldl (fun a p => min a (coord p i)) 0
  let hi (i : ℕ) := visited.foldl (fun a p => max a (coord p i)) 0
  ((hi 0 - lo 0).toNat, (hi 1 - lo 1).toNat, (hi 2 - lo 2).toNat, (hi 3 - lo 3).toNat)

private lemma translations_eq (n : ℕ) (visited : List Point) :
    translations n visited =
      let s := spanOf visited
      (n - s.1) * (n - s.2.1) * (n - s.2.2.1) * (n - s.2.2.2) := by
  have hle : ∀ i, visited.foldl (fun a p => min a (coord p i)) 0 ≤ visited.foldl (fun a p => max a (coord p i)) 0 := by
    intro i; have h1 : ∀ (l : List Point) (acc : ℤ), l.foldl (fun a p => min a (coord p i)) acc ≤ acc := by intro l; induction l with | nil => intro _; exact le_rfl | cons _ _ ih => intro a; exact (ih _).trans (min_le_left _ _)
    have h2 : ∀ (l : List Point) (acc : ℤ), acc ≤ l.foldl (fun a p => max a (coord p i)) acc := by intro l; induction l with | nil => intro _; exact le_rfl | cons _ _ ih => intro a; exact (le_max_left _ _).trans (ih _)
    exact (h1 visited 0).trans (h2 visited 0)
  simp only [translations, spanOf, Finset.sum_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  have hconv : ∀ i, ((n : ℤ) - (visited.foldl (fun a p => max a (coord p i)) 0 - visited.foldl (fun a p => min a (coord p i)) 0)).toNat = n - (visited.foldl (fun a p => max a (coord p i)) 0 - visited.foldl (fun a p => min a (coord p i)) 0).toNat := fun i => by have := hle i; omega
  rw [hconv 0, hconv 1, hconv 2, hconv 3]

private def pats : ℕ → ℕ → Point → List Point → List (ℕ × ℕ × ℕ × ℕ × ℕ)
  | 0, _, _, visited => let s := spanOf visited; [(1, s.1, s.2.1, s.2.2.1, s.2.2.2)]
  | m + 1, h, p, visited =>
    let nxt (h' : ℕ) (q : Point) := if q ∈ visited then [] else pats m h' q (q :: visited)
    let old := (List.range h).flatMap fun i => nxt h (shift p 1 i) ++ nxt h (shift p (-1) i)
    old ++ (if h < 4 then (nxt (h + 1) (shift p 1 h)).map (fun t => (2 * (4 - h) * t.1, t.2)) else [])

private def evalPats (n : ℕ) (l : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : ℕ :=
  (l.map fun t => t.1 * ((n - t.2.1) * (n - t.2.2.1) * (n - t.2.2.2.1) * (n - t.2.2.2.2))).sum

private lemma evalPats_append (n : ℕ) (a b : List (ℕ × ℕ × ℕ × ℕ × ℕ)) :
    evalPats n (a ++ b) = evalPats n a + evalPats n b := by simp [evalPats]
private lemma evalPats_scale (n c : ℕ) (l : List (ℕ × ℕ × ℕ × ℕ × ℕ)) :
    evalPats n (l.map fun t => (c * t.1, t.2)) = c * evalPats n l := by
  induction l with | nil => simp [evalPats] | cons t ts ih => simp only [evalPats, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; ring
private lemma evalPats_flatMap_range (n h : ℕ) (f : ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ)) :
    evalPats n ((List.range h).flatMap f) = (Finset.range h).sum fun i => evalPats n (f i) := by
  induction h with | zero => simp [evalPats] | succ h ih => rw [List.range_succ, List.flatMap_append, evalPats_append, ih, Finset.sum_range_succ]; simp [evalPats]

private lemma extend_eq_evalPats (n m h : ℕ) (p : Point) (visited : List Point) :
    extend n m h p visited = evalPats n (pats m h p visited) := by
  induction m generalizing h p visited with
  | zero => simp [extend, pats, evalPats, translations_eq]
  | succ m ih =>
    dsimp only [extend, pats]; rw [evalPats_append, evalPats_flatMap_range]; congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [evalPats_append]; congr 1 <;> (split_ifs <;> simp [evalPats, ih])
    · by_cases hlt : h < 4
      · simp only [if_pos hlt]
        by_cases hm : shift p 1 h ∈ visited
        · simp [hm, evalPats]
        · simp [hm, evalPats_scale, ih]
      · simp [hlt, evalPats]

private def agg (l : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  l.foldl (fun acc t => if acc.any (fun u => u.2 == t.2) then acc.map (fun u => if u.2 == t.2 then (u.1 + t.1, u.2) else u) else t :: acc) []
private lemma evalPats_agg_aux (n : ℕ) (l acc : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (hnd : (acc.map Prod.snd).Nodup) :
    evalPats n (l.foldl (fun a t => if a.any (fun u => u.2 == t.2) then a.map (fun u => if u.2 == t.2 then (u.1 + t.1, u.2) else u) else t :: a) acc) = evalPats n acc + evalPats n l := by
  induction l generalizing acc with
  | nil => simp [evalPats]
  | cons t ts ih =>
    simp only [List.foldl_cons]
    by_cases hmem : t.2 ∈ acc.map Prod.snd
    · have hany : acc.any (fun u => u.2 == t.2) = true := by
        rw [List.any_eq_true]; obtain ⟨u, hu, he⟩ := List.mem_map.mp hmem; exact ⟨u, hu, by simp [he]⟩
      rw [if_pos hany]
      have hnd' : ((acc.map (fun u => if u.2 == t.2 then (u.1 + t.1, u.2) else u)).map Prod.snd).Nodup := by
        have : (acc.map (fun u => if u.2 == t.2 then (u.1 + t.1, u.2) else u)).map Prod.snd = acc.map Prod.snd := by
          simp only [List.map_map]; congr 1; funext u; dsimp only [Function.comp_apply]; split_ifs with h <;> rfl
        rw [this]; exact hnd
      rw [ih _ hnd']
      have hadd : ∀ (a : List (ℕ × ℕ × ℕ × ℕ × ℕ)), (a.map Prod.snd).Nodup → t.2 ∈ a.map Prod.snd → evalPats n (a.map (fun u => if u.2 == t.2 then (u.1 + t.1, u.2) else u)) = evalPats n a + t.1 * ((n - t.2.1) * (n - t.2.2.1) * (n - t.2.2.2.1) * (n - t.2.2.2.2)) := by
        intro a; induction a with
        | nil => simp
        | cons u us iha =>
          intro hndu hmu; simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hndu hmu
          by_cases hu : u.2 == t.2
          · have heq := beq_iff_eq.mp hu
            have hrest : us.map (fun v => if v.2 == t.2 then (v.1 + t.1, v.2) else v) = us := by
              calc us.map (fun v => if v.2 == t.2 then (v.1 + t.1, v.2) else v) = us.map id := List.map_congr_left fun v hv => by dsimp only [id_eq]; rw [if_neg]; intro hv2; exact hndu.1 (by rw [heq, ← beq_iff_eq.mp hv2]; exact List.mem_map_of_mem hv)
                _ = us := List.map_id us
            simp only [evalPats, List.map_cons, List.sum_cons, hrest, heq, beq_self_eq_true, ↓reduceIte]; ring
          · have hmu' : t.2 ∈ us.map Prod.snd := hmu.resolve_left (fun he => hu (beq_iff_eq.mpr he.symm))
            simp only [evalPats, List.map_cons, List.sum_cons, if_neg hu]
            have hi := iha hndu.2 hmu'; dsimp only [evalPats] at hi; omega
      simp only [evalPats, List.map_cons, List.sum_cons] at hadd ⊢; linarith [hadd acc hnd hmem]
    · have hany : acc.any (fun u => u.2 == t.2) = false := by
        rw [List.any_eq_false]; intro u hu he; exact hmem (List.mem_map.mpr ⟨u, hu, beq_iff_eq.mp he⟩)
      rw [if_neg (by simp [hany]), ih _ (by simp [hmem, hnd])]
      simp only [evalPats, List.map_cons, List.sum_cons]; ring

private lemma evalPats_agg (n : ℕ) (l : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : evalPats n (agg l) = evalPats n l := by
  simpa [agg, evalPats] using evalPats_agg_aux n l [] (by simp)

private def patTab : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(384, 1, 1, 1, 1), (192, 1, 1, 2, 0), (384, 1, 2, 1, 0), (48, 1, 3, 0, 0), (576, 1, 1, 1, 0), (96, 1, 2, 0, 0), (576, 2, 1, 1, 0), (144, 2, 2, 0, 0), (144, 2, 1, 0, 0), (144, 3, 1, 0, 0), (8, 4, 0, 0, 0)]
private def p1 : List Point := [(1, 0, 0, 0), (0, 0, 0, 0)]
private lemma p4_eq : pats 4 0 (0, 0, 0, 0) [(0, 0, 0, 0)] = (pats 3 1 (1, 0, 0, 0) p1).map (fun t => (8 * t.1, t.2)) := rfl
private def subTab : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(48, 1, 1, 1, 1), (24, 1, 1, 2, 0), (48, 1, 2, 1, 0), (6, 1, 3, 0, 0), (72, 1, 1, 1, 0), (12, 1, 2, 0, 0), (72, 2, 1, 1, 0), (18, 2, 2, 0, 0), (18, 2, 1, 0, 0), (18, 3, 1, 0, 0), (1, 4, 0, 0, 0)]
private lemma agg_sub_eq : agg (pats 3 1 (1, 0, 0, 0) p1) = subTab := rfl
private lemma eval_pats_eq (n : ℕ) : evalPats n (pats 4 0 (0, 0, 0, 0) [(0, 0, 0, 0)]) = evalPats n patTab := by
  rw [p4_eq, evalPats_scale, ← evalPats_agg, agg_sub_eq]
  unfold evalPats patTab subTab; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; ring
private lemma seq_eq_tab (n : ℕ) : sequence n = (evalPats n patTab : ℤ) := by
  unfold OMA.S_oeis_a188788_c2.sequence; rw [extend_eq_evalPats, eval_pats_eq]

private lemma seq_poly (n : ℕ) (hn : 4 ≤ n) : sequence n = (2696) * (n : ℤ) ^ 4 + (-9968) * (n : ℤ) ^ 3 + (11424) * (n : ℤ) ^ 2 + (-4416) * (n : ℤ) + (384) := by
  rw [seq_eq_tab]; unfold evalPats patTab; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  simp only [Nat.sub_zero]; push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_sub (by omega : 4 ≤ n)]; ring

private lemma seq_rec (k : ℕ) : sequence (k + 9) = 5 * sequence (k + 8) - 10 * sequence (k + 7) + 10 * sequence (k + 6) - 5 * sequence (k + 5) + sequence (k + 4) := by
  rw [seq_poly (k + 9) (by omega), seq_poly (k + 8) (by omega), seq_poly (k + 7) (by omega), seq_poly (k + 6) (by omega), seq_poly (k + 5) (by omega), seq_poly (k + 4) (by omega)]
  push_cast; ring

private lemma seq_gf (n : ℕ) : lag 0 n - 5 * lag 1 n + 10 * lag 2 n - 10 * lag 3 n + 5 * lag 4 n - lag 5 n = numerator n := by
  by_cases hn : n ≤ 8
  · interval_cases n <;> (simp only [lag, numerator, seq_eq_tab]; norm_num [evalPats, patTab])
  · simp only [lag, show 0 ≤ n by omega, show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega, show 5 ≤ n by omega, ↓reduceIte, Nat.sub_zero, numerator, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega, show n ≠ 6 by omega, show n ≠ 7 by omega, show n ≠ 8 by omega]
    have h := seq_rec (n - 9)
    rw [show n - 9 + 9 = n by omega, show n - 9 + 8 = n - 1 by omega, show n - 9 + 7 = n - 2 by omega, show n - 9 + 6 = n - 3 by omega, show n - 9 + 5 = n - 4 by omega, show n - 9 + 4 = n - 5 by omega] at h
    linarith

end OMA.P_oeis_a188788_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a188788_c2.main := ⟨OMA.P_oeis_a188788_c2.seq_gf, OMA.P_oeis_a188788_c2.seq_rec⟩
