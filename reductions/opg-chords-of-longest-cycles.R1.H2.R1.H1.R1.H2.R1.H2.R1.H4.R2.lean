import OMAReductions.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Seven-centre elimination and local density bound via one-skip arc splicing.
-- Extending the rim transition search with one-skip two-cut and three-cut
-- reconnections bounds total incidences strictly below nineteen on any seven
-- selected hubs over any cyclic segment whose second vertex is shared.
-- Because seven hubs with at least three feet each force twenty-one incidences,
-- this completely eliminates the seven-centre case (H.card = 7) and raises the
-- hub lower bound to 8 <= H.card while adding the seven-hub local density
-- restriction (< 19 incidences) to the single open step H4.
namespace OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R2

open private OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.RimSystem
  OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.Packed
  OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.Hit
  OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.hubs
  OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.feet
  OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.join
  OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.closeChain from
  OMAReductions.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1
open private OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.turn from
  OMAReductions.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1
open SimpleGraph Finset
open scoped Classical
open OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1.RimTurns

private lemma turn_eq_mod {n c : ℕ} (i : ℕ) (hc : c < n) (hi : i ≤ n) :
    OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.turn n c i = (c + i) % n := by
  unfold OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.turn
  split_ifs with h
  · exact (Nat.mod_eq_of_lt h).symm
  · have h1 : c + i - n < n := by omega
    have h2 : c + i = (c + i - n) + n := by omega
    conv_rhs => rw [h2]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt h1]

private lemma turn_inj {n c i j : ℕ} (_hc : c < n) (hi : i < n) (hj : j < n)
    (h : OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.turn n c i = OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.turn n c j) : i = j := by
  unfold OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.turn at h
  split_ifs at h <;> omega

private lemma turn_surj {n c j : ℕ} (hc : c < n) (hj : j < n) :
    (if c ≤ j then j - c else n + j - c) < n ∧
    OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.turn n c (if c ≤ j then j - c else n + j - c) = j := by
  unfold OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.turn
  split_ifs <;> omega

private def rimV {V : Type} (u : V) (L : List V) (t : ℕ) : V :=
  (u :: L).getD (t % L.length) u

private lemma rimV_add_len {V : Type} (u : V) (L : List V) (t : ℕ) :
    rimV u L (t + L.length) = rimV u L t := by
  simp [rimV, Nat.add_mod_right]

private lemma rimV_eq_getElem {V : Type} (u : V) (L : List V)
    (hpos : 0 < L.length) (hlast : L.getLast? = some u) (t : ℕ) :
    rimV u L t = L[(t + L.length - 1) % L.length]'(Nat.mod_lt _ hpos) := by
  unfold rimV
  set r := t % L.length
  have hr : r < L.length := Nat.mod_lt t hpos
  by_cases hr0 : r = 0
  · have hmod : (t + L.length - 1) % L.length = L.length - 1 := by
      have ht : t = L.length * (t / L.length) := by have := Nat.div_add_mod t L.length; omega
      have h1 : t + L.length - 1 = (L.length - 1) + L.length * (t / L.length) := by omega
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hu : L[L.length - 1]'(by omega) = u := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega : L.length - 1 < L.length)] at hlast
      exact Option.some.inj hlast
    rw [hr0, List.getD_cons_zero, ← hu]
    simp only [hmod]
  · have hmod : (t + L.length - 1) % L.length = r - 1 := by
      have ht : r + L.length * (t / L.length) = t := Nat.mod_add_div t L.length
      have h1 : t + L.length - 1 = (r - 1) + L.length * (t / L.length + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hcons : (u :: L).getD r u = L[r - 1]'(by omega) := by
      rcases Nat.exists_eq_succ_of_ne_zero hr0 with ⟨k, hk⟩
      have h1 : (u :: L).getD r u = L[k]'(by omega) := by
        rw [hk, List.getD_cons_succ, List.getD_eq_getElem _ _ (by omega)]
      rw [h1]
      have hk2 : k = r - 1 := by omega
      simp only [hk2]
    rw [hcons]
    simp only [hmod]

private lemma rimV_mem {V : Type} (u : V) (L : List V)
    (hpos : 0 < L.length) (hlast : L.getLast? = some u) (t : ℕ) :
    rimV u L t ∈ L := by
  rw [rimV_eq_getElem u L hpos hlast t]
  exact List.getElem_mem _

private lemma rimV_inj {V : Type} (u : V) (L : List V)
    (nd : L.Nodup) (hpos : 0 < L.length) (hlast : L.getLast? = some u)
    {a b : ℕ} (hab : a ≤ b) (hlt : b < a + L.length)
    (heq : rimV u L a = rimV u L b) : a = b := by
  rw [rimV_eq_getElem u L hpos hlast a, rimV_eq_getElem u L hpos hlast b] at heq
  have hinj := nd.getElem_inj_iff.mp heq
  set n := L.length
  have h1 : a + n - 1 ≤ b + n - 1 := by omega
  have h2 : b + n - 1 < (a + n - 1) + n := by omega
  have da := Nat.div_add_mod (a + n - 1) n
  have db := Nat.div_add_mod (b + n - 1) n
  rw [hinj] at da
  have hdiv : (b + n - 1) / n = (a + n - 1) / n := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · have : n * ((b + n - 1) / n + 1) ≤ n * ((a + n - 1) / n) := Nat.mul_le_mul_left n hlt'
      nlinarith
    · have : n * ((a + n - 1) / n + 1) ≤ n * ((b + n - 1) / n) := Nat.mul_le_mul_left n hgt'
      nlinarith
  rw [hdiv] at db
  omega

private lemma rimV_adj {V : Type} {Q : SimpleGraph V} (u : V) (L : List V)
    (chain : (u :: L).IsChain Q.Adj) (hpos : 0 < L.length) (hlast : L.getLast? = some u)
    (t : ℕ) : Q.Adj (rimV u L t) (rimV u L (t + 1)) := by
  unfold rimV
  set n := L.length
  set r := t % n
  have hr : r < n := Nat.mod_lt t hpos
  have hmod : (t + 1) % n = (r + 1) % n := by
    dsimp only [r]
    rw [Nat.add_mod t 1, Nat.add_mod (t % n) 1, Nat.mod_mod]
  rw [hmod, cyclic_step L u hlast r hr]
  rw [List.getD_eq_getElem (u :: L) u (by simp; omega), List.getD_eq_getElem L u hr]
  have hrel := List.isChain_iff_getElem.mp chain r (by simp; omega)
  simpa using hrel

private def arcV {V : Type} (v : ℕ → V) (s l : ℕ) : List V :=
  (List.range l).map (fun d => v (s + d))

private lemma arcV_head {V : Type} (v : ℕ → V) (s l : ℕ) (hl : 0 < l) :
    (arcV v s l).head? = some (v s) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0) with ⟨k, rfl⟩
  rw [arcV, List.range_succ_eq_map, List.map_cons, List.head?_cons, Nat.add_zero]

private lemma arcV_getLast {V : Type} (v : ℕ → V) (s l : ℕ) (hl : 0 < l) :
    (arcV v s l).getLast? = some (v (s + l - 1)) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0) with ⟨k, rfl⟩
  simp [arcV, List.range_succ, List.map_append]

private lemma arcV_chain {V : Type} {Q : SimpleGraph V} (v : ℕ → V)
    (hadj : ∀ t, Q.Adj (v t) (v (t + 1))) (s : ℕ) :
    ∀ l, (arcV v s l).IsChain Q.Adj
  | 0 => by simp [arcV]
  | 1 => by simp [arcV]
  | k + 2 => by
    have ih := arcV_chain v hadj s (k + 1)
    have hlast := arcV_getLast v s (k + 1) (by omega)
    have heq : arcV v s (k + 2) = arcV v s (k + 1) ++ [v (s + k + 1)] := by
      simp [arcV, List.range_succ, Nat.add_assoc]
    rw [heq]
    refine OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.join ih (by simp) hlast rfl ?_
    have : s + (k + 1) - 1 = s + k := by omega
    rw [this]
    simpa [Nat.add_assoc] using hadj (s + k)

private lemma arcV_mem_imp {V : Type} (v : ℕ → V) (s l : ℕ) {z : V}
    (hz : z ∈ arcV v s l) : ∃ t, s ≤ t ∧ t < s + l ∧ z = v t := by
  rw [arcV, List.mem_map] at hz
  obtain ⟨d, hd, rfl⟩ := hz
  rw [List.mem_range] at hd
  exact ⟨s + d, by omega, by omega, rfl⟩

private lemma nodup_map_rimV {V : Type} (u : V) (L : List V)
    (nd : L.Nodup) (hpos : 0 < L.length) (hlast : L.getLast? = some u)
    (idxs : List ℕ) (hnd : idxs.Nodup) (base : ℕ)
    (hspan : ∀ t ∈ idxs, base ≤ t ∧ t < base + L.length) :
    (idxs.map (rimV u L)).Nodup := by
  rw [List.nodup_map_iff_inj_on hnd]
  intro a ha b hb heq
  obtain ⟨ha1, ha2⟩ := hspan a ha
  obtain ⟨hb1, hb2⟩ := hspan b hb
  rcases le_total a b with hle | hle
  · exact rimV_inj u L nd hpos hlast hle (by omega) heq
  · exact (rimV_inj u L nd hpos hlast hle (by omega) heq.symm).symm

private lemma range_shift_nodup (s l : ℕ) : ((List.range l).map (fun d => s + d)).Nodup := by
  apply List.Nodup.map (fun d1 d2 h => by omega) List.nodup_range

private theorem two_cut_obstruction {V : Type} {Q : SimpleGraph V} (u : V) (L : List V)
    (nd : L.Nodup) (chain : (u :: L).IsChain Q.Adj) (hlast : L.getLast? = some u)
    (h3 : 3 ≤ L.length)
    (longest : ∀ z, ∀ p : Q.Walk z z, p.IsCycle → p.length ≤ L.length)
    (c : ℕ) {x y : V} (hx : x ∉ L) (hy : y ∉ L) (hxy : x ≠ y)
    {i j d1 d2 : ℕ} (hij : i + d1 + 1 ≤ j) (hjn : j + d2 + 1 ≤ L.length + i)
    (hd : d1 + d2 ≤ 1)
    (hxi : Q.Adj x (rimV u L (c + i))) (hyi : Q.Adj y (rimV u L (c + i + d1 + 1)))
    (hxj : Q.Adj x (rimV u L (c + j))) (hyj : Q.Adj y (rimV u L (c + j + d2 + 1))) :
    False := by
  set n := L.length
  have hpos : 0 < n := by omega
  let v := rimV u L
  let a1 := c + i + d1 + 1
  let l1 := j - (i + d1 + 1) + 1
  let a2 := c + j + d2 + 1
  let l2 := n + i - (j + d2 + 1) + 1
  have hl1 : 0 < l1 := by omega
  have hl2 : 0 < l2 := by omega
  let M := arcV v a1 l1
  let N := arcV v a2 l2
  have mc : M.IsChain Q.Adj := arcV_chain v (rimV_adj u L chain hpos hlast) a1 l1
  have nc : N.IsChain Q.Adj := arcV_chain v (rimV_adj u L chain hpos hlast) a2 l2
  have mh : M.head? = some (v a1) := arcV_head v a1 l1 hl1
  have ml : M.getLast? = some (v (c + j)) := by rw [arcV_getLast v a1 l1 hl1]; congr 2; omega
  have nh : N.head? = some (v a2) := arcV_head v a2 l2 hl2
  have nl : N.getLast? = some (v (c + i)) := by
    rw [arcV_getLast v a2 l2 hl2]
    have : a2 + l2 - 1 = (c + i) + n := by omega
    rw [this]; dsimp only [v, n]; rw [rimV_add_len]
  have mn_nodup : (M ++ N).Nodup := by
    let idxs1 := (List.range l1).map (fun d => a1 + d)
    let idxs2 := (List.range l2).map (fun d => a2 + d)
    have hmap : M ++ N = (idxs1 ++ idxs2).map v := by
      simp [M, N, arcV, idxs1, idxs2, List.map_append, List.map_map, Function.comp_def]
    rw [hmap]
    refine nodup_map_rimV u L nd hpos hlast _ ?_ a1 ?_
    · rw [List.nodup_append]
      refine ⟨range_shift_nodup a1 l1, range_shift_nodup a2 l2, ?_⟩
      intro t1 ht1 t2 ht2
      rw [List.mem_map] at ht1 ht2
      obtain ⟨k1, hk1, rfl⟩ := ht1; obtain ⟨k2, hk2, rfl⟩ := ht2
      rw [List.mem_range] at hk1 hk2; omega
    · intro t ht
      simp only [idxs1, idxs2, List.mem_append, List.mem_map, List.mem_range] at ht
      rcases ht with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;> omega
  have outM (z : V) (hz : z ∉ L) : z ∉ M ++ N := by
    intro hm
    rcases List.mem_append.mp hm with h | h
    · obtain ⟨t, _, _, rfl⟩ := arcV_mem_imp v a1 l1 h; exact hz (rimV_mem u L hpos hlast t)
    · obtain ⟨t, _, _, rfl⟩ := arcV_mem_imp v a2 l2 h; exact hz (rimV_mem u L hpos hlast t)
  let U := M.reverse
  have uc : U.IsChain Q.Adj := List.isChain_reverse.mpr (mc.imp fun _ _ e => e.symm)
  have uh : U.head? = some (v (c + j)) := by rw [List.head?_reverse, ml]
  have ul : U.getLast? = some (v a1) := by rw [List.getLast?_reverse, mh]
  have yN : (y :: N).IsChain Q.Adj :=
    OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.join (A := [y]) (by simp) nc rfl nh hyj
  have tour : (U ++ y :: N).IsChain Q.Adj :=
    OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.join uc yN ul rfl hyi.symm
  have th : (U ++ y :: N).head? = some (v (c + j)) := by simp [List.head?_append, uh]
  have tl : (U ++ y :: N).getLast? = some (v (c + i)) := by
    simp [List.getLast?_append, List.getLast?_cons, nl]
  have perm : (U ++ y :: N).Perm (y :: (M ++ N)) := by
    apply List.perm_middle.trans
    exact List.Perm.cons y ((List.reverse_perm M).append_right N)
  have tnd : (U ++ y :: N).Nodup :=
    perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨outM y hy, mn_nodup⟩)
  have hx_out : x ∉ U ++ y :: N := fun h =>
    (List.mem_cons.mp (perm.mem_iff.mp h)).elim hxy (outM x hx)
  have hlen_tour : (U ++ y :: N).length = l1 + l2 + 1 := by
    simp [U, M, N, arcV]; omega
  obtain ⟨p, hcyc, hplen⟩ :=
    OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.closeChain tour th tl hxj hxi tnd hx_out (by rw [hlen_tour]; omega)
  rw [hlen_tour] at hplen
  have hbound := longest x p hcyc
  dsimp only [l1, l2, n] at hplen
  omega

private theorem three_cut_forbid {V : Type} {Q : SimpleGraph V} (u : V) (L : List V)
    (nd : L.Nodup) (chain : (u :: L).IsChain Q.Adj) (hlast : L.getLast? = some u)
    (h3 : 3 ≤ L.length)
    (longest : ∀ z, ∀ p : Q.Walk z z, p.IsCycle → p.length ≤ L.length)
    (c : ℕ) {r s t : V} (hr : r ∉ L) (hs : s ∉ L) (ht : t ∉ L)
    (rs : r ≠ s) (rt : r ≠ t) (st : s ≠ t)
    {i j k d1 d2 d3 : ℕ}
    (hij : i + d1 + 1 ≤ j) (hjk : j + d2 + 1 ≤ k) (hkn : k + d3 + 1 ≤ L.length + i)
    (hd : d1 + d2 + d3 ≤ 2)
    (fg : Q.Adj r (rimV u L (c + i + d1 + 1)) ∧ Q.Adj s (rimV u L (c + j)) ∨
          Q.Adj r (rimV u L (c + j)) ∧ Q.Adj s (rimV u L (c + i + d1 + 1)))
    (gh : Q.Adj s (rimV u L (c + j + d2 + 1)) ∧ Q.Adj t (rimV u L (c + k)) ∨
          Q.Adj s (rimV u L (c + k)) ∧ Q.Adj t (rimV u L (c + j + d2 + 1)))
    (hf : Q.Adj t (rimV u L (c + k + d3 + 1)) ∧ Q.Adj r (rimV u L (c + i)) ∨
          Q.Adj t (rimV u L (c + i)) ∧ Q.Adj r (rimV u L (c + k + d3 + 1))) :
    False := by
  set n := L.length
  have hpos : 0 < n := by omega
  let v := rimV u L
  let a1 := c + i + d1 + 1
  let l1 := j - (i + d1 + 1) + 1
  let a2 := c + j + d2 + 1
  let l2 := k - (j + d2 + 1) + 1
  let a3 := c + k + d3 + 1
  let l3 := n + i - (k + d3 + 1) + 1
  have hl1 : 0 < l1 := by omega
  have hl2 : 0 < l2 := by omega
  have hl3 : 0 < l3 := by omega
  let M := arcV v a1 l1
  let N := arcV v a2 l2
  let P := arcV v a3 l3
  have mc : M.IsChain Q.Adj := arcV_chain v (rimV_adj u L chain hpos hlast) a1 l1
  have nc : N.IsChain Q.Adj := arcV_chain v (rimV_adj u L chain hpos hlast) a2 l2
  have pc : P.IsChain Q.Adj := arcV_chain v (rimV_adj u L chain hpos hlast) a3 l3
  have mh : M.head? = some (v a1) := arcV_head v a1 l1 hl1
  have ml : M.getLast? = some (v (c + j)) := by rw [arcV_getLast v a1 l1 hl1]; congr 2; omega
  have nh : N.head? = some (v a2) := arcV_head v a2 l2 hl2
  have nl : N.getLast? = some (v (c + k)) := by rw [arcV_getLast v a2 l2 hl2]; congr 2; omega
  have ph : P.head? = some (v a3) := arcV_head v a3 l3 hl3
  have pl : P.getLast? = some (v (c + i)) := by
    rw [arcV_getLast v a3 l3 hl3]
    have : a3 + l3 - 1 = (c + i) + n := by omega
    rw [this]; dsimp only [v, n]; rw [rimV_add_len]
  have mnp_nodup : (M ++ N ++ P).Nodup := by
    let idxs1 := (List.range l1).map (fun d => a1 + d)
    let idxs2 := (List.range l2).map (fun d => a2 + d)
    let idxs3 := (List.range l3).map (fun d => a3 + d)
    have hmap : M ++ N ++ P = ((idxs1 ++ idxs2) ++ idxs3).map v := by
      simp [M, N, P, arcV, idxs1, idxs2, idxs3, List.map_append, List.map_map, Function.comp_def]
    rw [hmap]
    refine nodup_map_rimV u L nd hpos hlast _ ?_ a1 ?_
    · rw [List.nodup_append]
      refine ⟨?_, range_shift_nodup a3 l3, ?_⟩
      · rw [List.nodup_append]
        refine ⟨range_shift_nodup a1 l1, range_shift_nodup a2 l2, ?_⟩
        intro t1 ht1 t2 ht2
        rw [List.mem_map] at ht1 ht2
        obtain ⟨k1, hk1, rfl⟩ := ht1; obtain ⟨k2, hk2, rfl⟩ := ht2
        rw [List.mem_range] at hk1 hk2; omega
      · intro t1 ht1 t2 ht2
        simp only [idxs1, idxs2, idxs3, List.mem_append, List.mem_map, List.mem_range] at ht1 ht2
        rcases ht1 with ⟨k1, hk1, rfl⟩ | ⟨k1, hk1, rfl⟩ <;> obtain ⟨k2, hk2, rfl⟩ := ht2 <;> omega
    · intro q hq
      simp only [idxs1, idxs2, idxs3, List.mem_append, List.mem_map, List.mem_range] at hq
      rcases hq with (⟨k1, hk1, rfl⟩ | ⟨k1, hk1, rfl⟩) | ⟨k1, hk1, rfl⟩ <;> omega
  have outMNP (z : V) (hz : z ∉ L) : z ∉ M ++ N ++ P := by
    intro hm
    rcases List.mem_append.mp hm with h12 | h3'
    · rcases List.mem_append.mp h12 with h1' | h2'
      · obtain ⟨q, _, _, rfl⟩ := arcV_mem_imp v a1 l1 h1'; exact hz (rimV_mem u L hpos hlast q)
      · obtain ⟨q, _, _, rfl⟩ := arcV_mem_imp v a2 l2 h2'; exact hz (rimV_mem u L hpos hlast q)
    · obtain ⟨q, _, _, rfl⟩ := arcV_mem_imp v a3 l3 h3'; exact hz (rimV_mem u L hpos hlast q)
  obtain ⟨U, pm, uc, e1, e2, uh, ul, re1, se2⟩ := orient_arc mc mh ml fg
  obtain ⟨W, pn, wc, e3, e4, wh, wl, se3, te4⟩ := orient_arc nc nh nl gh
  obtain ⟨Z, pp, zc, e5, e6, zh, zl, te5, re6⟩ := orient_arc pc ph pl hf
  have tZ := OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.join (A := [t]) (by simp) zc rfl zh te5
  have wt := OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.join wc tZ wl rfl te4.symm
  have sW := OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.join (A := [s]) (by simp) wt rfl (by simp [List.head?_append, wh]) se3
  have tour := OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.join uc sW ul rfl se2.symm
  have th : (U ++ s :: (W ++ t :: Z)).head? = some e1 := by simp [List.head?_append, uh]
  have tl : (U ++ s :: (W ++ t :: Z)).getLast? = some e6 := by
    simp [List.getLast?_append, List.getLast?_cons, zl]
  have perm : (U ++ s :: (W ++ t :: Z)).Perm (s :: t :: (M ++ N ++ P)) := by
    apply List.perm_middle.trans
    apply List.Perm.cons
    apply (List.perm_middle.append_left U).trans
    apply List.perm_middle.trans
    apply List.Perm.cons
    simpa only [List.append_assoc] using pm.append (pn.append pp)
  have tnd : (U ++ s :: (W ++ t :: Z)).Nodup :=
    perm.nodup_iff.mpr (List.nodup_cons.mpr
      ⟨fun h => (List.mem_cons.mp h).elim st (outMNP s hs),
       List.nodup_cons.mpr ⟨outMNP t ht, mnp_nodup⟩⟩)
  have hr_out : r ∉ U ++ s :: (W ++ t :: Z) := fun h =>
    (List.mem_cons.mp (perm.mem_iff.mp h)).elim rs
      (fun h => (List.mem_cons.mp h).elim rt (outMNP r hr))
  have hlen_tour : (U ++ ([s] ++ (W ++ ([t] ++ Z)))).length = l1 + l2 + l3 + 2 := by
    change (U ++ s :: (W ++ t :: Z)).length = _
    rw [perm.length_eq]; simp [M, N, P, arcV]; omega
  obtain ⟨p, hcyc, hplen⟩ :=
    OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.closeChain tour th tl re1 re6 tnd hr_out (by rw [hlen_tour]; omega)
  rw [hlen_tour] at hplen
  have hbound := longest r p hcyc
  dsimp only [l1, l2, l3, n] at hplen
  omega

private theorem three_cut_ban {V : Type} {Q : SimpleGraph V} (u : V) (L : List V)
    (H : Finset V) (outer : ∀ x ∈ H, x ∉ L)
    (nd : L.Nodup) (chain : (u :: L).IsChain Q.Adj) (hlast : L.getLast? = some u)
    (h3 : 3 ≤ L.length)
    (longest : ∀ z, ∀ p : Q.Walk z z, p.IsCycle → p.length ≤ L.length)
    (c : ℕ) (Pd : ℕ → ℕ → {x // x ∈ H} → {x // x ∈ H} → Prop)
    (link : ∀ d ≤ 1, ∀ t, ∀ a b, Pd d t a b →
      Q.Adj a.val (rimV u L (c + t)) ∧ Q.Adj b.val (rimV u L (c + t + d + 1)))
    (sep : ∀ d ≤ 1, ∀ t, ∀ a b, Pd d t a b → a ≠ b)
    {d1 d2 d3 i j k : ℕ} (hd1 : d1 ≤ 1) (hd2 : d2 ≤ 1) (hd3 : d3 ≤ 1)
    (hd : d1 + d2 + d3 ≤ 2)
    (hij : i + d1 + 1 ≤ j) (hjk : j + d2 + 1 ≤ k) (hkn : k + d3 + 1 ≤ L.length + i)
    (x y z : {r // r ∈ H}) (late : Pd d3 k x y) :
    ¬ ((Pd d1 i z x ∧ Pd d2 j z y) ∨ (Pd d1 i x z ∧ Pd d2 j y z) ∨
       (Pd d1 i z x ∧ Pd d2 j y z) ∨ (Pd d1 i z y ∧ Pd d2 j x z)) := by
  have out (r : {w // w ∈ H}) : r.val ∉ L := outer r.val r.property
  have forbid (r s t : {w // w ∈ H}) (a : r ≠ s) (b : r ≠ t) (cc : s ≠ t)
      (fg : Q.Adj r.val (rimV u L (c + i + d1 + 1)) ∧ Q.Adj s.val (rimV u L (c + j)) ∨
            Q.Adj r.val (rimV u L (c + j)) ∧ Q.Adj s.val (rimV u L (c + i + d1 + 1)))
      (gh : Q.Adj s.val (rimV u L (c + j + d2 + 1)) ∧ Q.Adj t.val (rimV u L (c + k)) ∨
            Q.Adj s.val (rimV u L (c + k)) ∧ Q.Adj t.val (rimV u L (c + j + d2 + 1)))
      (hf : Q.Adj t.val (rimV u L (c + k + d3 + 1)) ∧ Q.Adj r.val (rimV u L (c + i)) ∨
            Q.Adj t.val (rimV u L (c + i)) ∧ Q.Adj r.val (rimV u L (c + k + d3 + 1))) : False :=
    three_cut_forbid u L nd chain hlast h3 longest c (out r) (out s) (out t)
      (fun e => a (Subtype.ext e)) (fun e => b (Subtype.ext e)) (fun e => cc (Subtype.ext e))
      hij hjk hkn hd fg gh hf
  have xy := sep d3 hd3 k x y late
  obtain ⟨kx, ky⟩ := link d3 hd3 k x y late
  rintro (⟨q, r⟩ | ⟨q, r⟩ | ⟨q, r⟩ | ⟨q, r⟩)
  · exact forbid z x y (sep d1 hd1 i _ _ q) (sep d2 hd2 j _ _ r) xy
      (.inr ⟨(link d2 hd2 j _ _ r).1, (link d1 hd1 i _ _ q).2⟩)
      (.inr ⟨kx, (link d2 hd2 j _ _ r).2⟩) (.inl ⟨ky, (link d1 hd1 i _ _ q).1⟩)
  · exact forbid y z x (sep d2 hd2 j _ _ r) xy.symm (sep d1 hd1 i _ _ q).symm
      (.inr ⟨(link d2 hd2 j _ _ r).1, (link d1 hd1 i _ _ q).2⟩)
      (.inl ⟨(link d2 hd2 j _ _ r).2, kx⟩) (.inr ⟨(link d1 hd1 i _ _ q).1, ky⟩)
  · exact forbid y x z xy.symm (sep d2 hd2 j _ _ r) (sep d1 hd1 i _ _ q).symm
      (.inr ⟨(link d2 hd2 j _ _ r).1, (link d1 hd1 i _ _ q).2⟩)
      (.inr ⟨kx, (link d2 hd2 j _ _ r).2⟩) (.inr ⟨(link d1 hd1 i _ _ q).1, ky⟩)
  · exact forbid y x z xy.symm (sep d1 hd1 i _ _ q).symm (sep d2 hd2 j _ _ r)
      (.inl ⟨(link d1 hd1 i _ _ q).2, (link d2 hd2 j _ _ r).1⟩)
      (.inr ⟨kx, (link d2 hd2 j _ _ r).2⟩) (.inr ⟨(link d1 hd1 i _ _ q).1, ky⟩)

private def spread7 (a : ℕ) : ℕ :=
  (0x81020408103020408102020408102000c081020400081020400103020408002020408100000c081020000081020008103020400102020408002000c081000400081020000103020400002020408000000c081000000081000408103020008102020400102000c080020400081000400103020008002020400100000c080020000081000008103020000102020400002000c080000400081000000103020000002020400000000c080000000080020408103000408102020008102000c001020400080020400103000408002020008100000c001020000080020008103000400102020008002000c001000400080020000103000400002020008000000c001000000080000408103000008102020000102000c000020400080000400103000008002020000100000c000020000080000008103000000102020000002000c000000400080000000103000000002020000000000c00000000000102040810202040810200040810200080810204000010204001020204080020004081000008081020000001020008102020400102000408002000808100040000102000010202040000200040800000080810000000010004081020200081020004001020008080020400001000400102020008002000400100000808002000000100000810202000010200040000200080800004000010000001020200000020004000000008080000000000020408102000408102000008102000800102040000002040010200040800200000810000080010200000000200081020004001020000080020008001000400000020000102000400002000008000000800100000000000040810200000810200000010200080000204000000004001020000080020000001000008000020000000000008102000000102000000002000800000040000000000010200000000200000000000080000000000 >>> (43 * a)) &&& 8796093022207

private def countBits (a : ℕ) : ℕ :=
  (0xfb5d6cd6cb23d6cb23b238dad6cb23b238dab238da8da691d6cb23b238dab238da8da691b238da8da6918da691691448 >>> (3 * a)) &&& 7

private def rowsR (ra h : ℕ) : ℕ :=
  let w := ra &&& h
  (w ||| (w >>> 7) ||| (w >>> 14) ||| (w >>> 21) ||| (w >>> 28) ||| (w >>> 35) ||| (w >>> 42)) &&& 127

private def rows (a h : ℕ) : ℕ :=
  rowsR (spread7 a * 127) h

private def cross (a b : ℕ) : ℕ :=
  spread7 a * b

private def extra (a b h r : ℕ) : ℕ :=
  let x := rows a h
  let y := rows b r
  let z := rows b h
  cross x b ||| cross (y ||| z) a ||| cross a z

private def extraPre (a sa ra b rb h r : ℕ) : ℕ :=
  if h == 0 && r == 0 then 0
  else
    let x := rowsR ra h
    let y := rowsR rb r
    let z := rowsR rb h
    (spread7 x * b) ||| (spread7 (y ||| z) * a) ||| (sa * z)

private lemma extraPre_eq (a b h r : ℕ) :
    extraPre a (spread7 a) (spread7 a * 127) b (spread7 b * 127) h r = extra a b h r := by
  unfold extraPre extra rows cross
  split_ifs with h0
  · rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h0
    rcases h0 with ⟨rfl, rfl⟩
    have z0 : rowsR (spread7 b * 127) 0 = 0 := by simp [rowsR]
    have x0 : rowsR (spread7 a * 127) 0 = 0 := by simp [rowsR]
    have sp0 : spread7 0 = 0 := rfl
    simp [z0, x0, sp0]
  · rfl

private def walkMasks (f : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, acc => if acc == 0 then true else f acc
  | r + 1, bit, m, seen, acc =>
    if m == 0 then (if acc == 0 then true else f acc)
    else
      let t := if m &&& 1 == 0 then true else walkMasks f r (bit * 2) (m >>> 1) (seen >>> 1) (acc ||| bit)
      let s := if seen &&& 1 == 0 then (if acc == 0 then true else f acc)
               else walkMasks f r (bit * 2) (m >>> 1) (seen >>> 1) acc
      t && s

private abbrev StateFn := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool

private def stepCore (go : StateFn) (p1 a sa ra seen w nbm h0m r0m h01m r01m h0 r0 h01 r01 f0 f1 wt b : ℕ) : Bool :=
  if w == 0 && countBits b < 2 then true
  else
    let u := seen ||| b
    let nst := a ||| (b <<< 7) ||| (u <<< 14) ||| (wt <<< 21) ||| (nbm <<< 26)
    let sb := spread7 b
    let rb := sb * 127
    let pc := p1 &&& (127 - b)
    let c0 := sa * b
    let rc0 := sb * a
    let af0 := extraPre a sa ra b rb h01 r01
    if pc == 0 then
      go nst h0 r0 h01 r01 (h0 ||| c0) (r0 ||| rc0) (h01 ||| c0) (r01 ||| rc0) (f0 ||| af0) (f1 ||| af0)
    else
      let spc := spread7 pc
      let rpc := spc * 127
      let c1 := spc * b
      let rc1 := sb * pc
      let af1_1 := extraPre pc spc rpc b rb h0m r0m
      let af0_1 := extraPre pc spc rpc b rb h01m r01m
      go nst h0 r0 h01 r01 (h0 ||| c0) (r0 ||| rc0) (h01 ||| c0 ||| c1) (r01 ||| rc0 ||| rc1) (f0 ||| af0 ||| af0_1) (f1 ||| af0 ||| af1_1)

private def expand (go : StateFn) (st h0m r0m h01m r01m h0 r0 h01 r01 f0 f1 : ℕ) : Bool :=
  let p1 := st &&& 127
  let a := (st >>> 7) &&& 127
  let seen := (st >>> 14) &&& 127
  let w := (st >>> 21) &&& 31
  let bm := (st >>> 26) &&& 127
  let sa := spread7 a
  let ra := sa * 127
  let banned := rowsR ra (282578800148737 ||| h01 ||| f0) ||| bm
  let m := 127 - banned
  if m &&& (seen ||| (seen + 1)) == 0 then true
  else
    let wt := w + countBits a
    if 19 ≤ wt then false
    else
      let nbm := rowsR ra ((h0 ||| f1) &&& 280371153272574)
      walkMasks (stepCore go p1 a sa ra seen w nbm h0m r0m h01m r01m h0 r0 h01 r01 f0 f1 wt) 7 1 m seen 0

private def checkTree (fuel : ℕ) : StateFn :=
  Nat.rec (motive := fun _ => StateFn)
    (fun _ _ _ _ _ _ _ _ _ _ _ => false) (fun _ go => expand go) fuel

theorem combine (k st h0m r0m h01m r01m h0 r0 h01 r01 f0 f1 : ℕ)
    (e : expand (checkTree k) st h0m r0m h01m r01m h0 r0 h01 r01 f0 f1 = true) :
    checkTree (k + 1) st h0m r0m h01m r01m h0 r0 h01 r01 f0 f1 = true := e

theorem both {a b : Bool} (p : a = true) (q : b = true) : (a && b) = true := by
  rw [p, q]; rfl

theorem band_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> simp_all

theorem band_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> simp_all

def H1 : Prop :=
  checkTree 18 4194049 0 0 0 0 126 4432676798592 126 4432676798592 0 0 = true ∧
  checkTree 18 2608897 0 0 0 0 30 270549120 30 270549120 0 0 = true ∧
  checkTree 19 115584 0 0 0 0 0 0 0 0 0 0 = true ∧
  checkTree 19 247680 0 0 0 0 0 0 0 0 0 0 = true ∧
  checkTree 19 1040256 0 0 0 0 0 0 0 0 0 0 = true ∧
  checkTree 19 2097024 0 0 0 0 0 0 0 0 0 0 = true

def H2 : Prop :=
  checkTree 18 3137281 0 0 0 0 62 34630287488 62 34630287488 0 0 = true ∧
  checkTree 18 2212609 0 0 0 0 6 16512 6 16512 0 0 = true ∧
  checkTree 19 511872 0 0 0 0 0 0 0 0 0 0 = true

def H3 : Prop :=
  checkTree 18 2344705 0 0 0 0 14 2113664 14 2113664 0 0 = true ∧
  checkTree 19 49536 0 0 0 0 0 0 0 0 0 0 = true

theorem sep_assembly : True := trivial

set_option maxHeartbeats 2000000 in
private theorem topSplit1 (go : StateFn)
    (p0 : go 4194049 0 0 0 0 126 4432676798592 126 4432676798592 0 0 = true)
    (p1 : go 3137281 0 0 0 0 62 34630287488 62 34630287488 0 0 = true)
    (p2 : go 2608897 0 0 0 0 30 270549120 30 270549120 0 0 = true)
    (p3 : go 2344705 0 0 0 0 14 2113664 14 2113664 0 0 = true)
    (p4 : go 2212609 0 0 0 0 6 16512 6 16512 0 0 = true)
    : expand go 16512 0 0 0 0 0 0 0 0 0 0 = true :=
  (both (both (both (both (both (both p0 p1) p2) p3) p4) (Eq.refl true)) (Eq.refl true))

private theorem spread7_row : ∀ a : Fin 128, ∀ i : Fin 7,
    (spread7 a.val % 2 ^ (7 * i.val)) * 127 < 2 ^ (7 * i.val) ∧
    (spread7 a.val / 2 ^ (7 * i.val)) % 128 = if a.val.testBit i.val then 1 else 0 := by
  decide +kernel

private theorem cross_spec (a b : ℕ) (ha : a < 128) (hb : b < 128) (i j : Fin 7) :
    (cross a b).testBit (7 * i.val + j.val) = (a.testBit i.val && b.testBit j.val) := by
  obtain ⟨hlow, hbit⟩ := spread7_row ⟨a, ha⟩ i
  let P := 2 ^ (7 * i.val)
  have hP : 0 < P := Nat.two_pow_pos _
  have hdecomp : spread7 a = spread7 a % P + P * (spread7 a / P) := (Nat.mod_add_div _ _).symm
  have hlowb : (spread7 a % P) * b < P := by
    calc (spread7 a % P) * b ≤ (spread7 a % P) * 127 := Nat.mul_le_mul_left _ (by omega)
      _ < P := hlow
  have hdiv : cross a b / P = (spread7 a / P) * b := by
    unfold cross
    nth_rw 1 [hdecomp]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_mul_div_left _ _ hP,
      Nat.div_eq_zero_iff.mpr (.inr hlowb), Nat.zero_add]
  have hmod : (cross a b / P) % 128 = if a.testBit i.val then b else 0 := by
    rw [hdiv, Nat.mul_mod]
    dsimp only at hbit
    rw [hbit]
    cases a.testBit i.val <;> simp [Nat.mod_eq_of_lt hb]
  have hj : j.val < 7 := j.isLt
  have htb : (cross a b).testBit (7 * i.val + j.val) = ((cross a b / P) % 128).testBit j.val := by
    rw [Nat.add_comm, Nat.testBit_add, show 128 = 2 ^ 7 from rfl, Nat.testBit_mod_two_pow]
    dsimp only [P]
    simp [hj]
  rw [htb, hmod]
  cases a.testBit i.val <;> simp

private theorem rows_lt (a h : ℕ) : rows a h < 128 :=
  lt_of_le_of_lt Nat.and_le_right (by decide : 127 < 128)

private theorem rows_spec (a h : ℕ) (ha : a < 128) (j : Fin 7) :
    (rows a h).testBit j.val = true ↔
      ∃ i : Fin 7, a.testBit i.val = true ∧ h.testBit (7 * i.val + j.val) = true := by
  have on (i : Fin 7) : (cross a 127).testBit (7 * i.val + j.val) = a.testBit i.val := by
    have one : ∀ t : Fin 7, (127 : ℕ).testBit t.val = true := by decide
    simpa [one] using cross_spec a 127 ha (by decide) i j
  have one : (127 : ℕ).testBit j.val = true :=
    (show ∀ t : Fin 7, (127 : ℕ).testBit t.val = true by decide) j
  change (rowsR (cross a 127) h).testBit j.val = true ↔ _
  simp only [rowsR, Nat.testBit_and, one, Bool.and_true, Nat.testBit_or, Nat.testBit_shiftRight,
    Bool.or_eq_true, Bool.and_eq_true]
  have cv : ∀ F : Fin 7 → Prop, (∃ i, F i) ↔ F 0 ∨ F 1 ∨ F 2 ∨ F 3 ∨ F 4 ∨ F 5 ∨ F 6 := by
    intro F
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact .inl hi
      · exact .inr (.inl hi)
      · exact .inr (.inr (.inl hi))
      · exact .inr (.inr (.inr (.inl hi)))
      · exact .inr (.inr (.inr (.inr (.inl hi))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl hi)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr hi)))))
    · rintro (l | l | l | l | l | l | l)
      · exact ⟨0, l⟩
      · exact ⟨1, l⟩
      · exact ⟨2, l⟩
      · exact ⟨3, l⟩
      · exact ⟨4, l⟩
      · exact ⟨5, l⟩
      · exact ⟨6, l⟩
  rw [cv]
  simp only [← on, or_assoc]
  simp only [Fin.val_zero, mul_zero, zero_add]
  rfl

private theorem countBits_spec : ∀ a : Fin 128,
    countBits a.val = (univ.filter fun i : Fin 7 => a.val.testBit i.val = true).card := by
  decide +kernel

private theorem encoding_exists7 (S : Finset (Fin 7)) :
    ∃ a : Fin 128, ∀ i : Fin 7, a.val.testBit i.val = true ↔ i ∈ S := by
  revert S
  decide +kernel

private theorem canonical7 (a : Fin 128)
    (h : ∀ i j : Fin 7, i < j → a.val.testBit j.val = true → a.val.testBit i.val = true) :
    a.val &&& (a.val + 1) = 0 := by
  revert a
  decide +kernel

private theorem disjoint_bits7 (a b : ℕ) (ha : a < 128)
    (hm : ∀ i : Fin 7, a.testBit i.val = true → b.testBit i.val = true → False) :
    a &&& b = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases small : i < 7
  · have := hm ⟨i, small⟩
    dsimp at this
    cases e : a.testBit i <;> cases d : b.testBit i <;> simp_all
  have big : a < 2 ^ i :=
    lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ i))
  simp [Nat.testBit_eq_false_of_lt big]

private theorem sub127_testBit : ∀ x : Fin 128, ∀ i : Fin 7,
    (127 - x.val).testBit i.val = !(x.val.testBit i.val) := by
  decide +kernel

private theorem has_valid_b_fin : ∀ s : Fin 128, 0 < s.val → s.val &&& (s.val + 1) = 0 →
    ∀ b : Fin 128, 0 < b.val → (s.val ||| b.val) &&& ((s.val ||| b.val) + 1) = 0 →
    ∃ i : Fin 7, b.val.testBit i.val = true ∧ (s.val ||| (s.val + 1)).testBit i.val = true := by
  decide +kernel

private lemma mod_eq_self_of_high_false (b k : ℕ) (h : ∀ j, k ≤ j → b.testBit j = false) :
    b % 2 ^ k = b := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow]
  by_cases hj : j < k
  · simp [hj]
  · simp [hj, h j (by omega)]

private lemma mod_or_pow_eq (b k : ℕ) (hk : b.testBit k = true) :
    (b % 2 ^ k) ||| 2 ^ k = b % 2 ^ (k + 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_two_pow, Nat.testBit_mod_two_pow]
  by_cases h1 : j < k
  · have h2 : j < k + 1 := by omega
    have h3 : k ≠ j := by omega
    simp [h1, h2, h3]
  · by_cases h2 : j = k
    · subst h2; simp [hk]
    · have h3 : ¬ (j < k + 1) := by omega
      have h4 : k ≠ j := by omega
      simp [h1, h3, h4]

private lemma mod_eq_mod_succ (b k : ℕ) (hk : b.testBit k = false) :
    b % 2 ^ k = b % 2 ^ (k + 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases h1 : j < k
  · have h2 : j < k + 1 := by omega
    simp [h1, h2]
  · by_cases h2 : j = k
    · subst h2; simp [hk]
    · have h3 : ¬ (j < k + 1) := by omega
      simp [h1, h3]

private lemma land_one_eq_zero_iff (x : ℕ) : (x &&& 1 == 0) = true ↔ x.testBit 0 = false := by
  rw [beq_iff_eq]
  constructor
  · intro h
    have := congrArg (fun n => n.testBit 0) h
    simpa [Nat.testBit_zero] using this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases j with
    | zero => simp [h]
    | succ j' =>
      have : (1 : ℕ).testBit (j' + 1) = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
      simp [this]

private lemma walkMasks_aux (f : ℕ → Bool) (m0 s0 b : ℕ)
    (hb : b < 128) (hbpos : 0 < b)
    (hsub : ∀ i < 7, b.testBit i = true → m0.testBit i = true)
    (hord : ∀ i j, i < j → (s0 ||| b).testBit j = true → (s0 ||| b).testBit i = true) :
    ∀ r k, r + k = 7 →
      walkMasks f r (2 ^ k) (m0 >>> k) (s0 >>> k) (b % 2 ^ k) = true → f b = true
  | 0, k, hk, hok => by
    have hk7 : k = 7 := by omega
    subst hk7
    have hmod : b % 2 ^ 7 = b := Nat.mod_eq_of_lt hb
    unfold walkMasks at hok
    rw [hmod] at hok
    have hne : (b == 0) = false := beq_false_of_ne (by omega)
    rw [hne, if_neg Bool.false_ne_true] at hok
    exact hok
  | r + 1, k, hk, hok => by
    unfold walkMasks at hok
    by_cases hm0 : (m0 >>> k == 0) = true
    · rw [if_pos hm0] at hok
      have hmz : m0 >>> k = 0 := beq_iff_eq.mp hm0
      have hhi : ∀ j, k ≤ j → b.testBit j = false := by
        intro j hj
        by_cases hj7 : j < 7
        · by_contra hbt
          have hbt' : b.testBit j = true := by cases e : b.testBit j <;> simp_all
          have hmt := hsub j hj7 hbt'
          have hsh : (m0 >>> k).testBit (j - k) = true := by
            rw [Nat.testBit_shiftRight, show k + (j - k) = j by omega]; exact hmt
          rw [hmz, Nat.zero_testBit] at hsh
          exact Bool.noConfusion hsh
        · exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ j)))
      have hmod := mod_eq_self_of_high_false b k hhi
      rw [hmod] at hok
      have hne : (b == 0) = false := beq_false_of_ne (by omega)
      rw [hne, if_neg Bool.false_ne_true] at hok
      exact hok
    · rw [if_neg hm0, Bool.and_eq_true] at hok
      obtain ⟨ht, hs⟩ := hok
      have hpow : 2 ^ k * 2 = 2 ^ (k + 1) := (Nat.pow_succ 2 k).symm
      have hshm : (m0 >>> k) >>> 1 = m0 >>> (k + 1) := by rw [Nat.shiftRight_add]
      have hshs : (s0 >>> k) >>> 1 = s0 >>> (k + 1) := by rw [Nat.shiftRight_add]
      cases hbk : b.testBit k
      · have hmod := mod_eq_mod_succ b k hbk
        by_cases hsk : ((s0 >>> k) &&& 1 == 0) = true
        · rw [if_pos hsk] at hs
          have hsf : s0.testBit k = false := by
            have := (land_one_eq_zero_iff (s0 >>> k)).mp hsk
            simpa [Nat.testBit_shiftRight] using this
          have hhi : ∀ j, k ≤ j → b.testBit j = false := by
            intro j hj
            rcases Nat.eq_or_lt_of_le hj with rfl | hlt
            · exact hbk
            · by_contra hbt
              have hbt' : b.testBit j = true := by cases e : b.testBit j <;> simp_all
              have horj : (s0 ||| b).testBit j = true := by rw [Nat.testBit_or, hbt', Bool.or_true]
              have hork := hord k j hlt horj
              rw [Nat.testBit_or, hsf, hbk] at hork
              exact Bool.noConfusion hork
          have hmod' := mod_eq_self_of_high_false b k hhi
          rw [hmod'] at hs
          have hne : (b == 0) = false := beq_false_of_ne (by omega)
          rw [hne, if_neg Bool.false_ne_true] at hs
          exact hs
        · rw [if_neg hsk, hpow, hshm, hshs, hmod] at hs
          exact walkMasks_aux f m0 s0 b hb hbpos hsub hord r (k + 1) (by omega) hs
      · have hmt : m0.testBit k = true := hsub k (by omega) hbk
        have hm1 : ((m0 >>> k) &&& 1 == 0) = false := by
          by_contra h1
          have h1' : ((m0 >>> k) &&& 1 == 0) = true := by cases e : ((m0 >>> k) &&& 1 == 0) <;> simp_all
          have := (land_one_eq_zero_iff (m0 >>> k)).mp h1'
          rw [Nat.testBit_shiftRight, Nat.add_zero, hmt] at this
          exact Bool.noConfusion this
        rw [hm1, if_neg Bool.false_ne_true, hpow, hshm, hshs, mod_or_pow_eq b k hbk] at ht
        exact walkMasks_aux f m0 s0 b hb hbpos hsub hord r (k + 1) (by omega) ht

private theorem sdiff_mask7 : ∀ p b : Fin 128,
    (p.val &&& (127 - b.val)) < 128 ∧
    ∀ x : Fin 7, (p.val &&& (127 - b.val)).testBit x.val = (p.val.testBit x.val && !(b.val.testBit x.val)) := by
  decide +kernel

private theorem diag_offdiag7 : ∀ x y : Fin 7,
    ((282578800148737 : ℕ).testBit (7 * x.val + y.val) = true ↔ x = y) ∧
    ((280371153272574 : ℕ).testBit (7 * x.val + y.val) = true ↔ x ≠ y) := by
  decide +kernel

private lemma pack_unpack7 (p1 a s w bm : ℕ)
    (hp : p1 < 128) (ha : a < 128) (hs : s < 128) (hw : w < 32) (hbm : bm < 128) :
    let st := p1 ||| (a <<< 7) ||| (s <<< 14) ||| (w <<< 21) ||| (bm <<< 26)
    st &&& 127 = p1 ∧
    (st >>> 7) &&& 127 = a ∧
    (st >>> 14) &&& 127 = s ∧
    (st >>> 21) &&& 31 = w ∧
    (st >>> 26) &&& 127 = bm := by
  have mask_lt : ∀ (x n : ℕ), x < 2 ^ n → ∀ k, n ≤ k → x.testBit k = false := fun x n h k hk =>
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hk))
  have m127 : ∀ k, (127 : ℕ).testBit k = decide (k < 7) := by
    intro k
    by_cases hk : k < 7
    · revert k; decide
    · rw [decide_eq_false hk]; exact mask_lt 127 7 (by decide) k (by omega)
  have m31 : ∀ k, (31 : ℕ).testBit k = decide (k < 5) := by
    intro k
    by_cases hk : k < 5
    · revert k; decide
    · rw [decide_eq_false hk]; exact mask_lt 31 5 (by decide) k (by omega)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro k
  · rw [Nat.testBit_and, m127]
    by_cases hk : k < 7
    · simp only [hk, decide_true, Bool.and_true, Nat.testBit_or, Nat.testBit_shiftLeft]
      simp [show ¬ 7 ≤ k by omega, show ¬ 14 ≤ k by omega, show ¬ 21 ≤ k by omega, show ¬ 26 ≤ k by omega]
    · simp [hk, mask_lt p1 7 hp k (by omega)]
  · rw [Nat.testBit_and, m127]
    by_cases hk : k < 7
    · simp only [hk, decide_true, Bool.and_true, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
      rw [mask_lt p1 7 hp (7 + k) (by omega)]
      simp [show 7 ≤ 7 + k by omega, show ¬ 14 ≤ 7 + k by omega, show ¬ 21 ≤ 7 + k by omega, show ¬ 26 ≤ 7 + k by omega]
    · simp [hk, mask_lt a 7 ha k (by omega)]
  · rw [Nat.testBit_and, m127]
    by_cases hk : k < 7
    · simp only [hk, decide_true, Bool.and_true, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
      rw [mask_lt p1 7 hp (14 + k) (by omega), mask_lt a 7 ha (14 + k - 7) (by omega)]
      simp [show 7 ≤ 14 + k by omega, show 14 ≤ 14 + k by omega, show ¬ 21 ≤ 14 + k by omega, show ¬ 26 ≤ 14 + k by omega]
    · simp [hk, mask_lt s 7 hs k (by omega)]
  · rw [Nat.testBit_and, m31]
    by_cases hk : k < 5
    · simp only [hk, decide_true, Bool.and_true, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
      rw [mask_lt p1 7 hp (21 + k) (by omega), mask_lt a 7 ha (21 + k - 7) (by omega), mask_lt s 7 hs (21 + k - 14) (by omega)]
      simp [show 7 ≤ 21 + k by omega, show 14 ≤ 21 + k by omega, show 21 ≤ 21 + k by omega, show ¬ 26 ≤ 21 + k by omega]
    · simp [hk, mask_lt w 5 hw k (by omega)]
  · rw [Nat.testBit_and, m127]
    by_cases hk : k < 7
    · simp only [hk, decide_true, Bool.and_true, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
      rw [mask_lt p1 7 hp (26 + k) (by omega), mask_lt a 7 ha (26 + k - 7) (by omega),
          mask_lt s 7 hs (26 + k - 14) (by omega), mask_lt w 5 hw (26 + k - 21) (by omega)]
      simp [show 7 ≤ 26 + k by omega, show 14 ≤ 26 + k by omega, show 21 ≤ 26 + k by omega, show 26 ≤ 26 + k by omega]
    · simp [hk, mask_lt bm 7 hbm k (by omega)]

private theorem preserve_ban7
    (P_old : ℕ → Fin 7 → Fin 7 → Prop)
    (P_cur : Fin 7 → Fin 7 → Prop)
    (P_fut : ℕ → Fin 7 → Fin 7 → Prop)
    (m j : ℕ)
    (no : ∀ t < j, ∀ k, j + 1 ≤ k → k < m → ∀ x y z, P_fut k x y →
      ¬ ((P_old t z x ∧ P_cur z y) ∨ (P_old t x z ∧ P_cur y z) ∨
         (P_old t z x ∧ P_cur y z) ∨ (P_old t z y ∧ P_cur x z)))
    (a b h r : ℕ) (ha : a < 128) (hb : b < 128)
    (now : ∀ x y : Fin 7, a.testBit x.val = true → b.testBit y.val = true → P_cur x y)
    (hist : ∀ x y : Fin 7, h.testBit (7 * x.val + y.val) = true → ∃ t < j, P_old t x y)
    (rev : ∀ x y : Fin 7, r.testBit (7 * x.val + y.val) = true → ∃ t < j, P_old t y x) :
    ∀ k, j + 1 ≤ k → k < m → ∀ x y : Fin 7, P_fut k x y →
      (extra a b h r).testBit (7 * x.val + y.val) ≠ true := by
  intro k jk hk x y last bad
  have cap : rows b r ||| rows b h < 128 :=
    Nat.or_lt_two_pow (n := 7) (rows_lt _ _) (rows_lt _ _)
  unfold extra at bad
  simp only [Nat.testBit_or, Bool.or_eq_true] at bad
  rcases bad with (left | middle) | right
  · rw [cross_spec _ _ (rows_lt _ _) hb x y, Bool.and_eq_true] at left
    obtain ⟨z, az, prev⟩ := (rows_spec _ _ ha x).mp left.1
    obtain ⟨t, tj, htx⟩ := hist z x prev
    exact no t tj k jk hk x y z last (.inl ⟨htx, now z y az left.2⟩)
  · rw [cross_spec _ _ cap ha x y, Bool.and_eq_true, Nat.testBit_or, Bool.or_eq_true] at middle
    rcases middle with ⟨old | old, ay⟩
    · obtain ⟨z, bz, prev⟩ := (rows_spec _ _ hb x).mp old
      obtain ⟨t, tj, px⟩ := rev z x prev
      exact no t tj k jk hk x y z last (.inr (.inl ⟨px, now y z ay bz⟩))
    · obtain ⟨z, bz, prev⟩ := (rows_spec _ _ hb x).mp old
      obtain ⟨t, tj, px⟩ := hist z x prev
      exact no t tj k jk hk x y z last (.inr (.inr (.inl ⟨px, now y z ay bz⟩)))
  · rw [cross_spec _ _ ha (rows_lt _ _) x y, Bool.and_eq_true] at right
    obtain ⟨z, bz, prev⟩ := (rows_spec _ _ hb y).mp right.2
    obtain ⟨t, tj, py⟩ := hist z y prev
    exact no t tj k jk hk x y z last (.inr (.inr (.inr ⟨py, now x z right.1 bz⟩)))

private theorem roots_verified (h1 : H1) (h2 : H2) (h3 : H3) :
    ∀ rt : Fin 128, 0 < rt.val → rt.val &&& (rt.val + 1) = 0 →
      checkTree 19 ((rt.val <<< 7) ||| (rt.val <<< 14)) 0 0 0 0 0 0 0 0 0 0 = true := by
  have topNode1 : checkTree 19 16512 0 0 0 0 0 0 0 0 0 0 = true :=
    combine 18 16512 0 0 0 0 0 0 0 0 0 0 (topSplit1 (checkTree 18) h1.1 h2.1 h1.2.1 h3.1 h2.2.1)
  have root127 : checkTree 19 2097024 0 0 0 0 0 0 0 0 0 0 = true := h1.2.2.2.2.2
  have root63 : checkTree 19 1040256 0 0 0 0 0 0 0 0 0 0 = true := h1.2.2.2.2.1
  have root31 : checkTree 19 511872 0 0 0 0 0 0 0 0 0 0 = true := h2.2.2
  have root15 : checkTree 19 247680 0 0 0 0 0 0 0 0 0 0 = true := h1.2.2.2.1
  have root7 : checkTree 19 115584 0 0 0 0 0 0 0 0 0 0 = true := h1.2.2.1
  have root3 : checkTree 19 49536 0 0 0 0 0 0 0 0 0 0 = true := h3.2
  have root1 : checkTree 19 16512 0 0 0 0 0 0 0 0 0 0 = true := topNode1
  have choices : ∀ v : Fin 128, 0 < v.val → v.val &&& (v.val + 1) = 0 →
      v.val = 1 ∨ v.val = 3 ∨ v.val = 7 ∨ v.val = 15 ∨ v.val = 31 ∨ v.val = 63 ∨ v.val = 127 := by
    decide +kernel
  intro rt hpos hcan
  rcases choices rt hpos hcan with e | e | e | e | e | e | e <;> rw [e]
  · exact root1
  · exact root3
  · exact root7
  · exact root15
  · exact root31
  · exact root63
  · exact root127

private theorem seven_path (h1 : H1) (h2 : H2) (h3 : H3)
    (m : ℕ) (S : ℕ → Finset (Fin 7))
    (live : ∀ i ≤ m, (S i).Nonempty)
    (second : 2 ≤ (S 1).card)
    (ordered : ∀ i : ℕ, ∀ x y : Fin 7, x < y → y ∈ S i → ∃ t ≤ i, x ∈ S t)
    (Pd : ℕ → ℕ → Fin 7 → Fin 7 → Prop)
    (now0 : ∀ i < m, ∀ x y, x ∈ S i → y ∈ S (i + 1) → Pd 0 i x y)
    (now1 : ∀ i, i + 1 < m → ∀ x y, x ≠ y → x ∈ S i → y ∈ S (i + 2) → Pd 1 i x y)
    (sep0 : ∀ i < m, ∀ x y, Pd 0 i x y → x ≠ y)
    (no2 : ∀ d1 d2 i j, d1 + d2 ≤ 1 → i + d1 + 1 ≤ j → j + d2 < m →
      ∀ x y, Pd d1 i x y → Pd d2 j x y → False)
    (no3 : ∀ d1 d2 d3 i j k, d1 ≤ 1 → d2 ≤ 1 → d3 ≤ 1 → d1 + d2 + d3 ≤ 2 →
      i + d1 + 1 ≤ j → j + d2 + 1 ≤ k → k + d3 < m →
      ∀ x y z, Pd d3 k x y →
        ¬ ((Pd d1 i z x ∧ Pd d2 j z y) ∨ (Pd d1 i x z ∧ Pd d2 j y z) ∨
           (Pd d1 i z x ∧ Pd d2 j y z) ∨ (Pd d1 i z y ∧ Pd d2 j x z))) :
    (∑ i ∈ range m, (S i).card) < 19 := by
  have roots_ok := roots_verified h1 h2 h3
  choose enc spec using fun i => encoding_exists7 (S i)
  let A (i) := (enc i).val
  have bound (i) : A i < 128 := (enc i).isLt
  have spec' (i) (x : Fin 7) : (A i).testBit x.val = true ↔ x ∈ S i := spec i x
  have pos (i) (hi : i ≤ m) : 0 < A i := by
    obtain ⟨x, hx⟩ := live i hi
    have one := (spec' i x).mpr hx
    by_contra! bad
    rw [show A i = 0 by omega, Nat.zero_testBit] at one
    exact Bool.noConfusion one
  have wt_eq (i) : countBits (A i) = (S i).card := by
    rw [countBits_spec ⟨A i, bound i⟩]
    congr 1; ext j; simp [spec']
  have normal (i s : ℕ) (bs : s < 128)
      (vis : ∀ x : Fin 7, s.testBit x.val = true ↔ ∃ t ≤ i, x ∈ S t) :
      s &&& (s + 1) = 0 := by
    apply canonical7 ⟨s, bs⟩
    intro x y xy seen
    obtain ⟨t, ti, hy⟩ := (vis y).mp seen
    obtain ⟨q, qt, hx⟩ := ordered t x y xy hy
    exact (vis x).mpr ⟨q, qt.trans ti, hx⟩
  let pack (p1 a s w bm : ℕ) := p1 ||| (a <<< 7) ||| (s <<< 14) ||| (w <<< 21) ||| (bm <<< 26)
  have sound (fuel i p1 s w bm h0m r0m h01m r01m h0 r0 h01 r01 f0 f1 : ℕ)
      (im : i ≤ m) (bp1 : p1 < 128) (bs : s < 128) (bbm : bm < 128)
      (hp1 : (i = 0 ∧ p1 = 0) ∨ (0 < i ∧ p1 = A (i - 1)))
      (vis : ∀ x : Fin 7, s.testBit x.val = true ↔ ∃ t ≤ i, x ∈ S t)
      (cost : w = ∑ j ∈ range i, (S j).card) (lw : w < 19)
      (ibm : i < m → A (i + 1) &&& bm = 0)
      (ih0 : ∀ x y : Fin 7, h0.testBit (7 * x.val + y.val) = true → ∃ t, t + 1 ≤ i ∧ Pd 0 t x y)
      (ir0 : ∀ x y : Fin 7, r0.testBit (7 * x.val + y.val) = true → ∃ t, t + 1 ≤ i ∧ Pd 0 t y x)
      (ih01 : ∀ x y : Fin 7, h01.testBit (7 * x.val + y.val) = true → ∃ d ≤ 1, ∃ t, t + d + 1 ≤ i ∧ Pd d t x y)
      (ir01 : ∀ x y : Fin 7, r01.testBit (7 * x.val + y.val) = true → ∃ d ≤ 1, ∃ t, t + d + 1 ≤ i ∧ Pd d t y x)
      (ih0m : ∀ x y : Fin 7, h0m.testBit (7 * x.val + y.val) = true → ∃ t, t + 2 ≤ i ∧ Pd 0 t x y)
      (ir0m : ∀ x y : Fin 7, r0m.testBit (7 * x.val + y.val) = true → ∃ t, t + 2 ≤ i ∧ Pd 0 t y x)
      (ih01m : ∀ x y : Fin 7, h01m.testBit (7 * x.val + y.val) = true → ∃ d ≤ 1, ∃ t, t + d + 2 ≤ i ∧ Pd d t x y)
      (ir01m : ∀ x y : Fin 7, r01m.testBit (7 * x.val + y.val) = true → ∃ d ≤ 1, ∃ t, t + d + 2 ≤ i ∧ Pd d t y x)
      (if0 : ∀ k, i ≤ k → k < m → ∀ x y : Fin 7, Pd 0 k x y → f0.testBit (7 * x.val + y.val) ≠ true)
      (if1 : ∀ k, i ≤ k → k + 1 < m → ∀ x y : Fin 7, Pd 1 k x y → f1.testBit (7 * x.val + y.val) ≠ true)
      (ok : checkTree fuel (pack p1 (A i) s w bm) h0m r0m h01m r01m h0 r0 h01 r01 f0 f1 = true) :
      (∑ j ∈ range m, (S j).card) < 19 := by
    induction fuel generalizing i p1 s w bm h0m r0m h01m r01m h0 r0 h01 r01 f0 f1 with
    | zero => exact Bool.noConfusion ok
    | succ fuel ih =>
      by_cases eq : i = m
      · subst i; exact cost ▸ lw
      have li : i < m := by omega
      let a := A i
      let b := A (i + 1)
      have ha : a < 128 := bound i
      have hb : b < 128 := bound (i + 1)
      have pb : 0 < b := pos (i + 1) (by omega)
      have hspos : 0 < s := by
        obtain ⟨x, hx⟩ := live 0 (Nat.zero_le _)
        have hst := (vis x).mpr ⟨0, Nat.zero_le _, hx⟩
        by_contra! hs0
        rw [show s = 0 by omega, Nat.zero_testBit] at hst
        exact Bool.noConfusion hst
      have hw32 : w < 32 := by omega
      obtain ⟨u1, u2, u3, u4, u5⟩ := pack_unpack7 p1 a s w bm bp1 ha bs hw32 bbm
      change expand (checkTree fuel) (pack p1 a s w bm) h0m r0m h01m r01m h0 r0 h01 r01 f0 f1 = true at ok
      unfold expand at ok
      dsimp only at ok
      rw [u1, u2, u3, u4, u5] at ok
      let banned := rows a (282578800148737 ||| h01 ||| f0) ||| bm
      have hban_lt : banned < 128 := Nat.or_lt_two_pow (n := 7) (rows_lt _ _) bbm
      have nxt0 (x y : Fin 7) (hx : a.testBit x.val = true) (hy : b.testBit y.val = true) : Pd 0 i x y :=
        now0 i li x y ((spec' i x).mp hx) ((spec' (i + 1) y).mp hy)
      have hb_ban : b &&& banned = 0 := by
        apply disjoint_bits7 b banned hb
        intro y hy hbad
        rw [Nat.testBit_or, Bool.or_eq_true] at hbad
        rcases hbad with hrow | hbm_hit
        · obtain ⟨x, hx, bb⟩ := (rows_spec a _ ha y).mp hrow
          have at0 := nxt0 x y hx hy
          simp only [Nat.testBit_or, Bool.or_eq_true] at bb
          rcases bb with (hdg | hh) | hf
          · exact sep0 i li x y at0 ((diag_offdiag7 x y).1.mp hdg)
          · obtain ⟨d, hd, t, hti, hpt⟩ := ih01 x y hh
            exact no2 d 0 t i (by omega) hti li x y hpt at0
          · exact if0 i le_rfl li x y at0 hf
        · have hzero := ibm li
          have : (b &&& bm).testBit y.val = true := by
            rw [Nat.testBit_and, hy, hbm_hit]; rfl
          rw [hzero, Nat.zero_testBit] at this
          exact Bool.noConfusion this
      have bn : s ||| b < 128 := Nat.or_lt_two_pow (n := 7) bs hb
      have joined (x : Fin 7) : (s ||| b).testBit x.val = true ↔ ∃ t ≤ i + 1, x ∈ S t := by
        rw [Nat.testBit_or, Bool.or_eq_true, vis, spec']
        constructor
        · rintro (⟨t, ti, ht⟩ | h)
          · exact ⟨t, by omega, ht⟩
          · exact ⟨i + 1, le_rfl, h⟩
        · rintro ⟨t, ti, ht⟩
          rcases Nat.eq_or_lt_of_le ti with rfl | lt
          · exact .inr ht
          · exact .inl ⟨t, by omega, ht⟩
      have hsub_m : ∀ k < 7, b.testBit k = true → (127 - banned).testBit k = true := by
        intro k hk hbk
        have hbf : banned.testBit k = false := by
          have hz := congrArg (fun n => n.testBit k) hb_ban
          rw [Nat.testBit_and, hbk, Bool.true_and, Nat.zero_testBit] at hz
          exact hz
        have hst := sub127_testBit ⟨banned, hban_lt⟩ ⟨k, hk⟩
        dsimp only at hst
        rw [hst, hbf]; rfl
      have hm_ne : ((127 - banned) &&& (s ||| (s + 1)) == 0) = false := by
        obtain ⟨k, hbk, hsk⟩ := has_valid_b_fin ⟨s, bs⟩ hspos (normal i s bs vis)
          ⟨b, hb⟩ pb (normal (i + 1) (s ||| b) bn joined)
        have hmk : (127 - banned).testBit k.val = true := hsub_m k.val k.isLt hbk
        apply beq_false_of_ne
        intro hz
        have htb := congrArg (fun n => n.testBit k.val) hz
        rw [Nat.testBit_and, hmk, hsk, Nat.zero_testBit] at htb
        exact Bool.noConfusion htb
      change (if ((127 - banned) &&& (s ||| (s + 1)) == 0) = true then true else _) = true at ok
      rw [hm_ne, if_neg Bool.false_ne_true] at ok
      by_cases h19 : 19 ≤ w + countBits a
      · rw [if_pos h19] at ok
        exact Bool.noConfusion ok
      rw [if_neg h19] at ok
      have hwt : w + countBits a < 19 := by omega
      have hord_u : ∀ x y, x < y → (s ||| b).testBit y = true → (s ||| b).testBit x = true := by
        intro x y hxy hy
        by_cases hy7 : y < 7
        · obtain ⟨t, ti, ht⟩ := (joined ⟨y, hy7⟩).mp hy
          obtain ⟨q, qt, hq⟩ := ordered t ⟨x, by omega⟩ ⟨y, hy7⟩ (by exact hxy) ht
          exact (joined ⟨x, by omega⟩).mpr ⟨q, qt.trans ti, hq⟩
        · have hf : (s ||| b).testBit y = false :=
            Nat.testBit_eq_false_of_lt (lt_of_lt_of_le bn (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ y)))
          rw [hf] at hy; exact Bool.noConfusion hy
      have step_ok := walkMasks_aux _ (127 - banned) s b hb pb hsub_m hord_u 7 0 (by omega)
        (by simpa [banned, rows, Nat.shiftRight_zero, Nat.mod_one] using ok)
      unfold stepCore at step_ok
      dsimp only at step_ok
      have hfirst (hw0 : w = 0) : 2 ≤ countBits b := by
        rw [wt_eq]
        by_cases zi : i = 0
        · subst i; exact second
        have b0 := single_le_sum (f := fun j => (S j).card) (s := range i)
          (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.pos_of_ne_zero zi))
        have hp0 := card_pos.mpr (live 0 (Nat.zero_le _))
        omega
      have hnot_skip : ((w == 0) && decide (countBits b < 2)) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
        by_cases e : w = 0
        · exact .inr (by have := hfirst e; omega)
        · exact .inl e
      rw [hnot_skip, if_neg Bool.false_ne_true] at step_ok
      let nbm := rows a ((h0 ||| f1) &&& 280371153272574)
      have hnbm_lt : nbm < 128 := rows_lt _ _
      have inbm : i + 1 < m → A (i + 2) &&& nbm = 0 := by
        intro li2
        apply disjoint_bits7 (A (i + 2)) nbm (bound (i + 2))
        intro y hy hbad
        obtain ⟨x, hx, bb⟩ := (rows_spec a _ ha y).mp hbad
        rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_or, Bool.or_eq_true] at bb
        have hxy : x ≠ y := (diag_offdiag7 x y).2.mp bb.2
        have at1 : Pd 1 i x y := now1 i li2 x y hxy ((spec' i x).mp hx) ((spec' (i + 2) y).mp hy)
        rcases bb.1 with hh0 | hf1
        · obtain ⟨t, hti, hpt⟩ := ih0 x y hh0
          exact no2 0 1 t i (by omega) hti li2 x y hpt at1
        · exact if1 i le_rfl li2 x y at1 hf1
      simp only [extraPre_eq] at step_ok
      change (if (p1 &&& (127 - b)) == 0 then
          checkTree fuel (pack a b (s ||| b) (w + countBits a) nbm) h0 r0 h01 r01
            (h0 ||| cross a b) (r0 ||| cross b a) (h01 ||| cross a b) (r01 ||| cross b a)
            (f0 ||| extra a b h01 r01) (f1 ||| extra a b h01 r01)
        else
          let pc := p1 &&& (127 - b)
          checkTree fuel (pack a b (s ||| b) (w + countBits a) nbm) h0 r0 h01 r01
            (h0 ||| cross a b) (r0 ||| cross b a)
            (h01 ||| cross a b ||| cross pc b) (r01 ||| cross b a ||| cross b pc)
            (f0 ||| extra a b h01 r01 ||| extra pc b h01m r01m)
            (f1 ||| extra a b h01 r01 ||| extra pc b h0m r0m)) = true at step_ok
      have nih0 : ∀ x y : Fin 7, (h0 ||| cross a b).testBit (7 * x.val + y.val) = true →
          ∃ t, t + 1 ≤ i + 1 ∧ Pd 0 t x y := by
        intro x y h
        rw [Nat.testBit_or, Bool.or_eq_true, cross_spec a b ha hb x y, Bool.and_eq_true] at h
        rcases h with hold | ⟨hx, hy⟩
        · obtain ⟨t, hti, hp⟩ := ih0 x y hold; exact ⟨t, by omega, hp⟩
        · exact ⟨i, le_rfl, nxt0 x y hx hy⟩
      have nir0 : ∀ x y : Fin 7, (r0 ||| cross b a).testBit (7 * x.val + y.val) = true →
          ∃ t, t + 1 ≤ i + 1 ∧ Pd 0 t y x := by
        intro x y h
        rw [Nat.testBit_or, Bool.or_eq_true, cross_spec b a hb ha x y, Bool.and_eq_true] at h
        rcases h with hold | ⟨hy, hx⟩
        · obtain ⟨t, hti, hp⟩ := ir0 x y hold; exact ⟨t, by omega, hp⟩
        · exact ⟨i, le_rfl, nxt0 y x hx hy⟩
      have nif0_base : ∀ k, i + 1 ≤ k → k < m → ∀ x y : Fin 7, Pd 0 k x y →
          (extra a b h01 r01).testBit (7 * x.val + y.val) ≠ true := by
        apply preserve_ban7 (fun t x y => ∃ d ≤ 1, t + d + 1 ≤ i ∧ Pd d t x y)
          (Pd 0 i) (Pd 0) m i
        · intro t _ k ik km x y z hfut
          rintro (⟨⟨d, hd, hti, h1⟩, h2⟩ | ⟨⟨d, hd, hti, h1⟩, h2⟩ | ⟨⟨d, hd, hti, h1⟩, h2⟩ | ⟨⟨d, hd, hti, h1⟩, h2⟩)
          · exact no3 d 0 0 t i k hd (by omega) (by omega) (by omega) hti ik km x y z hfut (.inl ⟨h1, h2⟩)
          · exact no3 d 0 0 t i k hd (by omega) (by omega) (by omega) hti ik km x y z hfut (.inr (.inl ⟨h1, h2⟩))
          · exact no3 d 0 0 t i k hd (by omega) (by omega) (by omega) hti ik km x y z hfut (.inr (.inr (.inl ⟨h1, h2⟩)))
          · exact no3 d 0 0 t i k hd (by omega) (by omega) (by omega) hti ik km x y z hfut (.inr (.inr (.inr ⟨h1, h2⟩)))
        · exact ha
        · exact hb
        · exact nxt0
        · intro x y hh; obtain ⟨d, hd, t, hti, hp⟩ := ih01 x y hh; exact ⟨t, by omega, d, hd, hti, hp⟩
        · intro x y hr; obtain ⟨d, hd, t, hti, hp⟩ := ir01 x y hr; exact ⟨t, by omega, d, hd, hti, hp⟩
      have nif1_base : ∀ k, i + 1 ≤ k → k + 1 < m → ∀ x y : Fin 7, Pd 1 k x y →
          (extra a b h01 r01).testBit (7 * x.val + y.val) ≠ true := by
        intro k ik km1 x y hfut
        apply preserve_ban7 (fun t x y => ∃ d ≤ 1, t + d + 1 ≤ i ∧ Pd d t x y)
          (Pd 0 i) (fun q u v => q + 1 < m ∧ Pd 1 q u v) m i
          (by
            intro t _ q iq _ u v z ⟨qm1, hf⟩
            rintro (⟨⟨d, hd, hti, h1⟩, h2⟩ | ⟨⟨d, hd, hti, h1⟩, h2⟩ | ⟨⟨d, hd, hti, h1⟩, h2⟩ | ⟨⟨d, hd, hti, h1⟩, h2⟩)
            · exact no3 d 0 1 t i q hd (by omega) (by omega) (by omega) hti iq qm1 u v z hf (.inl ⟨h1, h2⟩)
            · exact no3 d 0 1 t i q hd (by omega) (by omega) (by omega) hti iq qm1 u v z hf (.inr (.inl ⟨h1, h2⟩))
            · exact no3 d 0 1 t i q hd (by omega) (by omega) (by omega) hti iq qm1 u v z hf (.inr (.inr (.inl ⟨h1, h2⟩)))
            · exact no3 d 0 1 t i q hd (by omega) (by omega) (by omega) hti iq qm1 u v z hf (.inr (.inr (.inr ⟨h1, h2⟩))))
          a b h01 r01 ha hb nxt0
          (fun u v hh => by obtain ⟨d, hd, t, hti, hp⟩ := ih01 u v hh; exact ⟨t, by omega, d, hd, hti, hp⟩)
          (fun u v hr => by obtain ⟨d, hd, t, hti, hp⟩ := ir01 u v hr; exact ⟨t, by omega, d, hd, hti, hp⟩)
          k ik (by omega) x y ⟨km1, hfut⟩
      let pc := p1 &&& (127 - b)
      by_cases hpc0 : pc = 0
      · have hbeq : (pc == 0) = true := beq_iff_eq.mpr hpc0
        change (if (pc == 0) = true then _ else _) = true at step_ok
        rw [if_pos hbeq] at step_ok
        exact ih (i + 1) a (s ||| b) (w + countBits a) nbm h0 r0 h01 r01
          (h0 ||| cross a b) (r0 ||| cross b a) (h01 ||| cross a b) (r01 ||| cross b a)
          (f0 ||| extra a b h01 r01) (f1 ||| extra a b h01 r01)
          li ha bn hnbm_lt (.inr ⟨Nat.succ_pos i, rfl⟩) joined
          (by rw [sum_range_succ, wt_eq, cost]) hwt inbm nih0 nir0
          (fun x y h => by
            rw [Nat.testBit_or, Bool.or_eq_true, cross_spec a b ha hb x y, Bool.and_eq_true] at h
            rcases h with hold | ⟨hx, hy⟩
            · obtain ⟨d, hd, t, hti, hp⟩ := ih01 x y hold; exact ⟨d, hd, t, by omega, hp⟩
            · exact ⟨0, by omega, i, by omega, nxt0 x y hx hy⟩)
          (fun x y h => by
            rw [Nat.testBit_or, Bool.or_eq_true, cross_spec b a hb ha x y, Bool.and_eq_true] at h
            rcases h with hold | ⟨hy, hx⟩
            · obtain ⟨d, hd, t, hti, hp⟩ := ir01 x y hold; exact ⟨d, hd, t, by omega, hp⟩
            · exact ⟨0, by omega, i, by omega, nxt0 y x hx hy⟩)
          (fun x y h => by obtain ⟨t, hti, hp⟩ := ih0 x y h; exact ⟨t, by omega, hp⟩)
          (fun x y h => by obtain ⟨t, hti, hp⟩ := ir0 x y h; exact ⟨t, by omega, hp⟩)
          (fun x y h => by obtain ⟨d, hd, t, hti, hp⟩ := ih01 x y h; exact ⟨d, hd, t, by omega, hp⟩)
          (fun x y h => by obtain ⟨d, hd, t, hti, hp⟩ := ir01 x y h; exact ⟨d, hd, t, by omega, hp⟩)
          (fun k ik km x y hf h => by
            rw [Nat.testBit_or, Bool.or_eq_true] at h
            exact h.elim (if0 k (by omega) km x y hf) (nif0_base k ik km x y hf))
          (fun k ik km1 x y hf h => by
            rw [Nat.testBit_or, Bool.or_eq_true] at h
            exact h.elim (if1 k (by omega) km1 x y hf) (nif1_base k ik km1 x y hf))
          step_ok
      · have hbeq : (pc == 0) = false := beq_false_of_ne hpc0
        change (if (pc == 0) = true then _ else _) = true at step_ok
        rw [if_neg (by rw [hbeq]; exact Bool.noConfusion)] at step_ok
        have hipos : 0 < i ∧ p1 = A (i - 1) := by
          rcases hp1 with ⟨_, hp0⟩ | hpos
          · exfalso; apply hpc0; simp [pc, hp0]
          · exact hpos
        obtain ⟨ipos, hp1_eq⟩ := hipos
        obtain ⟨hpc_lt, hpc_bits⟩ := sdiff_mask7 ⟨p1, bp1⟩ ⟨b, hb⟩
        have nxt1 (x y : Fin 7) (hx : pc.testBit x.val = true) (hy : b.testBit y.val = true) :
            Pd 1 (i - 1) x y := by
          have hb_x := hpc_bits x
          dsimp only at hb_x
          change pc.testBit x.val = _ at hb_x
          rw [hb_x, Bool.and_eq_true, Bool.not_eq_true'] at hx
          have hne : x ≠ y := fun e => by subst e; rw [hy] at hx; exact Bool.noConfusion hx.2
          rw [hp1_eq] at hx
          have hmem_x : x ∈ S (i - 1) := (spec' (i - 1) x).mp hx.1
          have hmem_y : y ∈ S ((i - 1) + 2) := by
            rw [show (i - 1) + 2 = i + 1 by omega]
            exact (spec' (i + 1) y).mp hy
          exact now1 (i - 1) (by omega) x y hne hmem_x hmem_y
        have nif0_1 : ∀ k, i + 1 ≤ k → k < m → ∀ x y : Fin 7, Pd 0 k x y →
            (extra pc b h01m r01m).testBit (7 * x.val + y.val) ≠ true := by
          intro k ik km x y hfut
          apply preserve_ban7 (fun t u v => ∃ d ≤ 1, t + d + 2 ≤ i ∧ Pd d t u v)
            (Pd 1 (i - 1)) (Pd 0) m i
            (by
              intro t _ q iq qm u v z hf
              rintro (⟨⟨d, hd, hti, h1⟩, h2⟩ | ⟨⟨d, hd, hti, h1⟩, h2⟩ | ⟨⟨d, hd, hti, h1⟩, h2⟩ | ⟨⟨d, hd, hti, h1⟩, h2⟩)
              · exact no3 d 1 0 t (i - 1) q hd (by omega) (by omega) (by omega) (by omega) (by omega) qm u v z hf (.inl ⟨h1, h2⟩)
              · exact no3 d 1 0 t (i - 1) q hd (by omega) (by omega) (by omega) (by omega) (by omega) qm u v z hf (.inr (.inl ⟨h1, h2⟩))
              · exact no3 d 1 0 t (i - 1) q hd (by omega) (by omega) (by omega) (by omega) (by omega) qm u v z hf (.inr (.inr (.inl ⟨h1, h2⟩)))
              · exact no3 d 1 0 t (i - 1) q hd (by omega) (by omega) (by omega) (by omega) (by omega) qm u v z hf (.inr (.inr (.inr ⟨h1, h2⟩))))
            pc b h01m r01m hpc_lt hb nxt1
            (fun u v hh => by obtain ⟨d, hd, t, hti, hp⟩ := ih01m u v hh; exact ⟨t, by omega, d, hd, hti, hp⟩)
            (fun u v hr => by obtain ⟨d, hd, t, hti, hp⟩ := ir01m u v hr; exact ⟨t, by omega, d, hd, hti, hp⟩)
            k ik km x y hfut
        have nif1_1 : ∀ k, i + 1 ≤ k → k + 1 < m → ∀ x y : Fin 7, Pd 1 k x y →
            (extra pc b h0m r0m).testBit (7 * x.val + y.val) ≠ true := by
          intro k ik km1 x y hfut
          apply preserve_ban7 (fun t u v => t + 2 ≤ i ∧ Pd 0 t u v)
            (Pd 1 (i - 1)) (fun q u v => q + 1 < m ∧ Pd 1 q u v) m i
            (by
              intro t _ q iq _ u v z ⟨qm1, hf⟩
              rintro (⟨⟨hti, h1⟩, h2⟩ | ⟨⟨hti, h1⟩, h2⟩ | ⟨⟨hti, h1⟩, h2⟩ | ⟨⟨hti, h1⟩, h2⟩)
              · exact no3 0 1 1 t (i - 1) q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) qm1 u v z hf (.inl ⟨h1, h2⟩)
              · exact no3 0 1 1 t (i - 1) q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) qm1 u v z hf (.inr (.inl ⟨h1, h2⟩))
              · exact no3 0 1 1 t (i - 1) q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) qm1 u v z hf (.inr (.inr (.inl ⟨h1, h2⟩)))
              · exact no3 0 1 1 t (i - 1) q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) qm1 u v z hf (.inr (.inr (.inr ⟨h1, h2⟩))))
            pc b h0m r0m hpc_lt hb nxt1
            (fun u v hh => by obtain ⟨t, hti, hp⟩ := ih0m u v hh; exact ⟨t, by omega, hti, hp⟩)
            (fun u v hr => by obtain ⟨t, hti, hp⟩ := ir0m u v hr; exact ⟨t, by omega, hti, hp⟩)
            k ik (by omega) x y ⟨km1, hfut⟩
        exact ih (i + 1) a (s ||| b) (w + countBits a) nbm h0 r0 h01 r01
          (h0 ||| cross a b) (r0 ||| cross b a)
          (h01 ||| cross a b ||| cross pc b) (r01 ||| cross b a ||| cross b pc)
          (f0 ||| extra a b h01 r01 ||| extra pc b h01m r01m)
          (f1 ||| extra a b h01 r01 ||| extra pc b h0m r0m)
          li ha bn hnbm_lt (.inr ⟨Nat.succ_pos i, rfl⟩) joined
          (by rw [sum_range_succ, wt_eq, cost]) hwt inbm nih0 nir0
          (fun x y h => by
            simp only [Nat.testBit_or, Bool.or_eq_true, cross_spec a b ha hb x y,
              cross_spec pc b hpc_lt hb x y, Bool.and_eq_true] at h
            rcases h with (hold | ⟨hx, hy⟩) | ⟨hx, hy⟩
            · obtain ⟨d, hd, t, hti, hp⟩ := ih01 x y hold; exact ⟨d, hd, t, by omega, hp⟩
            · exact ⟨0, by omega, i, by omega, nxt0 x y hx hy⟩
            · exact ⟨1, by omega, i - 1, by omega, nxt1 x y hx hy⟩)
          (fun x y h => by
            simp only [Nat.testBit_or, Bool.or_eq_true, cross_spec b a hb ha x y,
              cross_spec b pc hb hpc_lt x y, Bool.and_eq_true] at h
            rcases h with (hold | ⟨hy, hx⟩) | ⟨hy, hx⟩
            · obtain ⟨d, hd, t, hti, hp⟩ := ir01 x y hold; exact ⟨d, hd, t, by omega, hp⟩
            · exact ⟨0, by omega, i, by omega, nxt0 y x hx hy⟩
            · exact ⟨1, by omega, i - 1, by omega, nxt1 y x hx hy⟩)
          (fun x y h => by obtain ⟨t, hti, hp⟩ := ih0 x y h; exact ⟨t, by omega, hp⟩)
          (fun x y h => by obtain ⟨t, hti, hp⟩ := ir0 x y h; exact ⟨t, by omega, hp⟩)
          (fun x y h => by obtain ⟨d, hd, t, hti, hp⟩ := ih01 x y h; exact ⟨d, hd, t, by omega, hp⟩)
          (fun x y h => by obtain ⟨d, hd, t, hti, hp⟩ := ir01 x y h; exact ⟨d, hd, t, by omega, hp⟩)
          (fun k ik km x y hf h => by
            simp only [Nat.testBit_or, Bool.or_eq_true] at h
            rcases h with (h | h) | h
            · exact if0 k (by omega) km x y hf h
            · exact nif0_base k ik km x y hf h
            · exact nif0_1 k ik km x y hf h)
          (fun k ik km1 x y hf h => by
            simp only [Nat.testBit_or, Bool.or_eq_true] at h
            rcases h with (h | h) | h
            · exact if1 k (by omega) km1 x y hf h
            · exact nif1_base k ik km1 x y hf h
            · exact nif1_1 k ik km1 x y hf h)
          step_ok
  have initial (x : Fin 7) : (A 0).testBit x.val = true ↔ ∃ t ≤ 0, x ∈ S t := by
    simp [spec']
  have hpack0 : pack 0 (A 0) (A 0) 0 0 = ((A 0 <<< 7) ||| (A 0 <<< 14)) := by
    simp [pack]
  exact sound 19 0 0 (A 0) 0 0 0 0 0 0 0 0 0 0 0 0
    (Nat.zero_le _) (by decide) (bound 0) (by decide) (.inl ⟨rfl, rfl⟩)
    initial (by simp) (by decide) (by simp)
    (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp)
    (by rw [hpack0]; exact roots_ok ⟨A 0, bound 0⟩ (pos 0 (Nat.zero_le _)) (normal 0 (A 0) (bound 0) initial))

private theorem first_order7 {α : Type} [Fintype α] (card : Fintype.card α = 7)
    (S : ℕ → Finset α) (occurs : ∀ x, ∃ i, x ∈ S i) :
    ∃ e : Fin 7 ≃ α, ∀ i : ℕ, ∀ j k : Fin 7,
      j < k → e k ∈ S i → ∃ t ≤ i, e j ∈ S t := by
  classical
  let f := Fintype.equivFinOfCardEq card
  let start (x) := Nat.find (occurs x)
  let key (x) := 7 * start x + (f x).val
  have inj : Function.Injective key := by
    intro x y h
    apply f.injective
    apply Fin.ext
    unfold key at h
    omega
  have early (x) (i) (m : x ∈ S i) : start x ≤ i := Nat.find_min' (occurs x) m
  have occursAt (x) : x ∈ S (start x) := Nat.find_spec (occurs x)
  let _ : LinearOrder α := LinearOrder.lift' key inj
  let e := Fintype.orderIsoFinOfCardEq α card
  refine ⟨e.toEquiv, ?_⟩
  intro i j k h mem
  have step : key (e j) ≤ key (e k) := e.monotone h.le
  have km : start (e k) ≤ i := early (e k) i mem
  refine ⟨start (e j), ?_, occursAt (e j)⟩
  unfold key at step
  omega

private theorem seven_abstract (h1 : H1) (h2 : H2) (h3 : H3)
    {α : Type} [Fintype α] (card : Fintype.card α = 7)
    (m : ℕ) (s : ℕ → Finset α)
    (live : ∀ i ≤ m, (s i).Nonempty)
    (second : 2 ≤ (s 1).card)
    (all : ∀ x, ∃ i, x ∈ s i)
    (Pd : ℕ → ℕ → α → α → Prop)
    (now0 : ∀ i < m, ∀ x y, x ∈ s i → y ∈ s (i + 1) → Pd 0 i x y)
    (now1 : ∀ i, i + 1 < m → ∀ x y, x ≠ y → x ∈ s i → y ∈ s (i + 2) → Pd 1 i x y)
    (sep0 : ∀ i < m, ∀ x y, Pd 0 i x y → x ≠ y)
    (no2 : ∀ d1 d2 i j, d1 + d2 ≤ 1 → i + d1 + 1 ≤ j → j + d2 < m →
      ∀ x y, Pd d1 i x y → Pd d2 j x y → False)
    (no3 : ∀ d1 d2 d3 i j k, d1 ≤ 1 → d2 ≤ 1 → d3 ≤ 1 → d1 + d2 + d3 ≤ 2 →
      i + d1 + 1 ≤ j → j + d2 + 1 ≤ k → k + d3 < m →
      ∀ x y z, Pd d3 k x y →
        ¬ ((Pd d1 i z x ∧ Pd d2 j z y) ∨ (Pd d1 i x z ∧ Pd d2 j y z) ∨
           (Pd d1 i z x ∧ Pd d2 j y z) ∨ (Pd d1 i z y ∧ Pd d2 j x z))) :
    (∑ i ∈ range m, (s i).card) < 19 := by
  classical
  obtain ⟨e, he⟩ := first_order7 card s all
  let S (i) := univ.filter fun j => e j ∈ s i
  have spec (i j) : j ∈ S i ↔ e j ∈ s i := by simp [S]
  have eq (i) : (S i).card = (s i).card := by
    apply card_bij (fun j _ => e j)
    · exact fun j h => (spec i j).mp h
    · exact fun _ _ _ _ h => e.injective h
    intro x hx
    exact ⟨e.symm x, (spec _ _).mpr (by simpa), e.apply_symm_apply _⟩
  have alive (i : ℕ) (hi : i ≤ m) : (S i).Nonempty :=
    card_pos.mp ((card_pos.mpr (live i hi)).trans_eq (eq i).symm)
  have early (i : ℕ) (x y : Fin 7) (lt : x < y) (hy : y ∈ S i) :
      ∃ t ≤ i, x ∈ S t := by
    simp only [spec]
    exact he i x y lt ((spec _ _).mp hy)
  simp_rw [← eq]
  exact seven_path h1 h2 h3 m S alive (by rw [eq]; exact second) early
    (fun d i x y => Pd d i (e x) (e y))
    (fun i hi x y hx hy => now0 i hi _ _ ((spec _ _).mp hx) ((spec _ _).mp hy))
    (fun i hi x y hne hx hy => now1 i hi _ _ (fun h => hne (e.injective h)) ((spec _ _).mp hx) ((spec _ _).mp hy))
    (fun i hi x y h xy => sep0 i hi _ _ h (congrArg e xy))
    (fun d1 d2 i j hd hij hjm x y => no2 d1 d2 i j hd hij hjm (e x) (e y))
    (fun d1 d2 d3 i j k hd1 hd2 hd3 hd hij hjk hkm x y z =>
      no3 d1 d2 d3 i j k hd1 hd2 hd3 hd hij hjk hkm (e x) (e y) (e z))

def H4 : Prop :=
  ∀ (V : Type) [Fintype V] (Q : SimpleGraph V) (u : V) (d : Q.Walk u u),
    OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.Packed d →
    let H := OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.hubs Q d.support.tail
    8 ≤ H.card → 4 * d.length + 2 * H.card ≤ 3 * H.card ^ 2 →
    (∃ x ∈ H, ∃ y ∈ H, x ≠ y ∧ ∃ r ∈ d.support.tail, Q.Adj x r ∧ Q.Adj y r) →
    (∀ (β : Type) [Fintype β], Fintype.card β = 6 →
      ∀ (e : β → {x // x ∈ H}), Function.Injective e →
      ∀ c < d.support.tail.length, ∀ m ≤ d.support.tail.length, 0 < m →
      ∀ T : ℕ → Finset β, (∀ i ≤ m, (T i).Nonempty) → 2 ≤ (T 1).card →
      (∀ i ≤ m, ∀ x ∈ T i, Q.Adj (e x).val
        ((u :: d.support.tail).getD (OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.turn d.support.tail.length c i) u)) →
      (∑ i ∈ range m, (T i).card) < 18) →
    (∀ (β : Type) [Fintype β], Fintype.card β = 7 →
      ∀ (e : β → {x // x ∈ H}), Function.Injective e →
      ∀ c < d.support.tail.length, ∀ m ≤ d.support.tail.length, 0 < m →
      ∀ T : ℕ → Finset β, (∀ i ≤ m, (T i).Nonempty) → 2 ≤ (T 1).card →
      (∀ i ≤ m, ∀ x ∈ T i, Q.Adj (e x).val
        ((u :: d.support.tail).getD (OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.turn d.support.tail.length c i) u)) →
      (∑ i ∈ range m, (T i).card) < 19) →
    ∃ v, ∃ p : Q.Walk v v, p.IsCycle ∧ d.length < p.length

theorem main : H1 → H2 → H3 → H4 → OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 h3 hard V inst Q u d packed
  dsimp only
  intro seven lim overlap thin6
  by_contra nope
  have longest : ∀ x, ∀ p : Q.Walk x x, p.IsCycle → p.length ≤ d.length :=
    fun x p hp => le_of_not_gt fun gt => nope ⟨x, p, hp, gt⟩
  let L := d.support.tail
  let H := OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.hubs Q L
  let α := {x // x ∈ H}
  let tag (x : α) (v : V) := Q.Adj x.val v
  let s (i : ℕ) := univ.filter fun x : α => tag x ((u :: L).getD i u)
  change 7 ≤ H.card at seven
  have saved := packed
  obtain ⟨hs, feet_bounds, hits, _⟩ := packed
  have nd : L.Nodup := hs.1.support_nodup
  have chain : (u :: L).IsChain Q.Adj := by
    rw [show u :: L = d.support from d.cons_tail_support]
    exact d.isChain_adj_support
  have len : L.length = d.length := by simp [L]
  have last : (u :: L).getLast? = some u := by
    rw [show u :: L = d.support from d.cons_tail_support,
      List.getLast?_eq_some_getLast (by simp), d.getLast_support]
  have three : 3 ≤ L.length := by rw [len]; exact hs.1.three_le_length
  have hpos : 0 < L.length := by omega
  have hlast : L.getLast? = some u := by
    cases he : L with
    | nil => simp [he] at three
    | cons a A => simpa [he, List.getLast?_cons] using last
  have hu : u ∈ L := by
    obtain ⟨A, hA⟩ := List.getLast?_eq_some_iff.mp hlast
    simp [hA]
  have mem (v : V) : v ∈ d.support ↔ v ∈ L := by
    rw [show d.support = u :: L from d.cons_tail_support.symm, List.mem_cons]
    exact ⟨fun h => h.elim (fun e => e.symm ▸ hu) id, Or.inr⟩
  have cover (v : V) (hv : v ∈ L) : ∃ x : α, Q.Adj x.val v := by
    obtain ⟨x, hx, e⟩ := hs.2.2.2.1 v ((mem v).mpr hv)
    exact ⟨⟨x, mem_filter.mpr ⟨mem_univ _, fun h => hx ((mem x).mpr h), v, e.symm⟩⟩, e.symm⟩
  have live (i) (hi : i ≤ L.length) : (s i).Nonempty := by
    have v : (u :: L).getD i u ∈ L := by
      rw [← mem, ← d.cons_tail_support, List.getD_eq_getElem _ _ (by simp; omega)]
      exact List.getElem_mem _
    obtain ⟨x, hx⟩ := cover _ v
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
  have threefeet (x : α) : 3 ≤ (L.toFinset.filter (tag x)).card := (feet_bounds x.val x.property).1
  have out (x : V) (hx : x ∈ H) : x ∉ L := (mem_filter.mp hx).2.1
  rw [← len] at longest
  have hit_at (r : ℕ) (hr : r < L.length) (x y : α)
      (hx : Q.Adj x.val ((u :: L).getD r u)) (hy : Q.Adj y.val (L.getD r u)) :
      OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.Hit Q u L x.val y.val (L.getD r u) := by
    refine ⟨L.take r, L.drop (r + 1), (u :: L).getD r u, ?_, prefix_head L u r hr, hx, hy⟩
    rw [List.getD_eq_getElem _ _ hr, ← List.drop_eq_getElem_cons hr, List.take_append_drop]
  have thin7 (β : Type) [Fintype β] (size : Fintype.card β = 7)
      (e : β → α) (inj : Function.Injective e)
      (c : ℕ) (hc : c < L.length) (m : ℕ) (hm : m ≤ L.length) (pos_m : 0 < m)
      (T : ℕ → Finset β) (nonempty : ∀ i ≤ m, (T i).Nonempty) (shared : 2 ≤ (T 1).card)
      (adj : ∀ i ≤ m, ∀ x ∈ T i, Q.Adj (e x).val
        ((u :: L).getD (OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.turn L.length c i) u)) :
      (∑ i ∈ range m, (T i).card) < 19 := by
    let S_ext (i) := if i ≤ m then T i else univ
    have eqS (i) (hi : i ≤ m) : S_ext i = T i := if_pos hi
    have sumEq : (∑ i ∈ range m, (S_ext i).card) = ∑ i ∈ range m, (T i).card :=
      sum_congr rfl fun i hi => by rw [eqS i (mem_range.mp hi).le]
    rw [← sumEq]
    let Pd : ℕ → ℕ → α → α → Prop := fun d i x y =>
      if d = 0 then Q.Adj x.val (rimV u L (c + i)) ∧ Q.Adj y.val (rimV u L (c + i + 1))
      else if d = 1 then x ≠ y ∧ Q.Adj x.val (rimV u L (c + i)) ∧ Q.Adj y.val (rimV u L (c + i + 2))
      else False
    have sep_pd : ∀ d ≤ 1, ∀ t, ∀ a b, Pd d t a b → a ≠ b := by
      intro d hd t a b hpd
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
      · dsimp only [Pd] at hpd
        rw [if_pos rfl] at hpd
        obtain ⟨ha, hb⟩ := hpd
        let r := (c + t) % L.length
        have hr : r < L.length := Nat.mod_lt _ hpos
        have ha' : Q.Adj a.val ((u :: L).getD r u) := ha
        have hb' : Q.Adj b.val (L.getD r u) := by
          have hmod : (c + t + 1) % L.length = (r + 1) % L.length := by
            dsimp only [r]
            rw [Nat.add_mod (c + t) 1, Nat.add_mod ((c + t) % L.length) 1,
                Nat.mod_mod_of_dvd (c + t) (dvd_refl _)]
          unfold rimV at hb
          rwa [hmod, cyclic_step L u hlast r hr] at hb
        exact fun eq => (hits _ a.property _ b.property _ (hit_at r hr a b ha' hb')).1
          (congrArg Subtype.val eq)
      · dsimp only [Pd] at hpd
        exact hpd.1
    have link_pd : ∀ d ≤ 1, ∀ t, ∀ a b, Pd d t a b →
        Q.Adj a.val (rimV u L (c + t)) ∧ Q.Adj b.val (rimV u L (c + t + d + 1)) := by
      intro d hd t a b hpd
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
      · dsimp only [Pd] at hpd
        rw [if_pos rfl] at hpd
        simpa [Nat.add_assoc] using hpd
      · dsimp only [Pd] at hpd
        exact ⟨hpd.2.1, by simpa [Nat.add_assoc] using hpd.2.2⟩
    apply seven_abstract h1 h2 h3 (α := β) size m S_ext
      (fun i hi => by rw [eqS i hi]; exact nonempty i hi)
      (by rw [eqS 1 pos_m]; exact shared)
      (fun x => ⟨m + 1, by simp [S_ext]⟩)
      (fun d i x y => Pd d i (e x) (e y))
    · intro i hi x y hx hy
      rw [eqS i hi.le] at hx; rw [eqS (i + 1) hi] at hy
      have ax := adj i hi.le x hx
      have ay := adj (i + 1) hi y hy
      rw [turn_eq_mod i hc (by omega)] at ax
      rw [turn_eq_mod (i + 1) hc (by omega), ← Nat.add_assoc] at ay
      exact ⟨ax, ay⟩
    · intro i hi x y hne hx hy
      rw [eqS i (by omega)] at hx; rw [eqS (i + 2) hi] at hy
      have ax := adj i (by omega) x hx
      have ay := adj (i + 2) hi y hy
      rw [turn_eq_mod i hc (by omega)] at ax
      rw [turn_eq_mod (i + 2) hc (by omega), ← Nat.add_assoc] at ay
      exact ⟨fun h => hne (inj h), ax, ay⟩
    · intro i _ x y hpd
      exact fun eq => sep_pd 0 (by omega) i (e x) (e y) hpd (congrArg e eq)
    · intro d1 d2 i j hd hij hjm x y hp1 hp2
      have hd1 : d1 ≤ 1 := by omega
      have hd2 : d2 ≤ 1 := by omega
      obtain ⟨ax1, ay1⟩ := link_pd d1 hd1 i (e x) (e y) hp1
      obtain ⟨ax2, ay2⟩ := link_pd d2 hd2 j (e x) (e y) hp2
      have hne_val : (e x).val ≠ (e y).val :=
        fun eq => sep_pd d1 hd1 i (e x) (e y) hp1 (Subtype.ext eq)
      exact two_cut_obstruction u L nd chain hlast three longest c
        (out (e x).val (e x).property) (out (e y).val (e y).property)
        hne_val hij (by omega) hd ax1 ay1 ax2 ay2
    · intro d1 d2 d3 i j k hd1 hd2 hd3 hd hij hjk hkm x y z hlate
      exact three_cut_ban u L H out nd chain hlast three longest c Pd link_pd sep_pd
        hd1 hd2 hd3 hd hij hjk (by omega) (e x) (e y) (e z) hlate
  have eight : 8 ≤ H.card := by
    by_contra! small
    have cap : Fintype.card α = 7 := (Fintype.card_coe H).trans (by omega)
    obtain ⟨x, hx, y, hy, ne, v, hv, a, b⟩ := overlap
    obtain ⟨c, hc, ec⟩ := List.mem_iff_getElem.mp hv
    change c < L.length at hc
    let f := OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.turn L.length c
    have under_c (i : ℕ) (hi : i ≤ L.length) : f i < L.length := by
      dsimp only [f]
      rw [turn_eq_mod i hc hi]
      exact Nat.mod_lt _ hpos
    have land : (u :: L).getD (f 1) u = v := by
      dsimp only [f]
      rw [turn_eq_mod 1 hc (by omega), cyclic_step L u hlast c hc, List.getD_eq_getElem _ _ hc, ec]
    have pair : 2 ≤ (s (f 1)).card := by
      apply Finset.one_lt_card.mpr
      refine ⟨⟨x, hx⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ⟨y, hy⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩,
        fun e => ne (congrArg Subtype.val e)⟩
      · change Q.Adj x ((u :: L).getD (f 1) u); rwa [land]
      · change Q.Adj y ((u :: L).getD (f 1) u); rwa [land]
    have upper := thin7 α cap id Function.injective_id c hc L.length le_rfl hpos
      (fun i => s (f i)) (fun i hi => live _ (under_c i hi).le) pair
      (fun _ _ _ h => (mem_filter.mp h).2)
    have rot : (∑ i ∈ range L.length, (s (f i)).card) = ∑ i ∈ range L.length, (s i).card := by
      apply sum_bij (fun i _ => f i)
      · exact fun i hi => mem_range.mpr (under_c i (mem_range.mp hi).le)
      · exact fun i hi j hj h => turn_inj hc (mem_range.mp hi) (mem_range.mp hj) h
      · intro j hj
        obtain ⟨hi, heq⟩ := turn_surj hc (mem_range.mp hj)
        exact ⟨_, mem_range.mpr hi, heq⟩
      · exact fun _ _ => rfl
    rw [rot] at upper
    have count : (∑ i ∈ range L.length, (s i).card) =
        ∑ x, (L.toFinset.filter (tag x)).card := tally L u nd hlast tag
    have lower := sum_le_sum (s := univ) (fun x _ => threefeet x)
    rw [sum_const, card_univ, cap] at lower
    rw [count] at upper
    norm_num at lower
    omega
  exact nope (hard V Q u d saved eight lim overlap thin6 thin7)

end OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R2
