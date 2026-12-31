import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R2_H2_R1
import Mathlib

-- Step Erdos1182.erdos_1182.variants.small_values.R1.H2.R2.H2.R1.H2:
--   n = 10 upper bound: every connected 10-vertex 34-edge graph fails to embed
--   in the complement of at least one maximal triangle-free 19-vertex graph with alpha < 10.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1182.erdos_1182.variants.small_values.R3.H2.R1.H3.R1.H4.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R2.H2.R1.lean (via LTS Wiki)

namespace OMA.E1182R1H2

open SimpleGraph Finset

section Basic

lemma no_triangle {V : Type*} (C : SimpleGraph V)
    (h : ∀ a b c, C.Adj a b → C.Adj a c → C.Adj b c → False) :
    ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ C) := by
  classical
  intro hc
  apply IsContained.not_cliqueFree hc
  intro t ht
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.mp ht
  exact h a b c hab hac hbc

lemma top_of_triangle {V : Type*} (D : SimpleGraph V) {a b c : V}
    (hab : D.Adj a b) (hac : D.Adj a c) (hbc : D.Adj b c) :
    (⊤ : SimpleGraph (Fin 3)) ⊑ D := by
  classical
  exact (not_cliqueFree_iff_top_isContained 3).mp
    (fun hf => hf {a, b, c} (is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩))

lemma maximal_of {V : Type*} (C : SimpleGraph V)
    (h : ∀ a b c, C.Adj a b → C.Adj a c → C.Adj b c → False)
    (hc : ∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) :
    Maximal (fun D => ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ D)) C := by
  refine ⟨no_triangle C h, fun D hD hle u v huv => ?_⟩
  by_contra hn
  obtain ⟨w, hu, hv⟩ := hc u v huv.ne hn
  exact hD (top_of_triangle D huv (hle hu) (hle hv))

lemma no_top_of_cliqueFree {V : Type*} (H : SimpleGraph V) {k : ℕ} (hk : k ≤ 10)
    (hf : H.CliqueFree k) : ¬ ((⊤ : SimpleGraph (Fin 10)) ⊑ H) := by
  rintro ⟨e⟩
  let f : Fin k ↪ Fin 10 := Fin.castLEEmb hk
  apply hf ((univ : Finset (Fin k)).map (f.trans e.toEmbedding))
  refine ⟨fun x hx y hy hne => ?_, by simp⟩
  obtain ⟨a, _, rfl⟩ := mem_map.mp hx
  obtain ⟨b, _, rfl⟩ := mem_map.mp hy
  exact e.toHom.map_rel (fun h => hne (congrArg e h))

lemma edgeNumber {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.edgeSet.ncard = G.edgeFinset.card := Set.ncard_eq_toFinset_card' _

end Basic

/- BoolCliqueCover and CommonObstruction (adapted from R3.H2.R1.H3.R1.H4) -/

namespace BoolCliqueCover
variable {V : Type*} [LinearOrder V]

def check (adj : V → V → Bool) (accept : List V → Bool) :
    ℕ → List V → List V → Bool
  | 0, _, picked => accept picked
  | k + 1, candidates, picked =>
      candidates.all fun v =>
        check adj accept k
          (candidates.filter fun w => decide (v < w) && adj v w) (v :: picked)

theorem complete (G : SimpleGraph V) (adj : V → V → Bool)
    (edges : ∀ v w, G.Adj v w → adj v w = true)
    (accept : List V → Bool) (k : ℕ) (candidates picked : List V)
    (s : Finset V) (checked : check adj accept k candidates picked = true)
    (sub : s ⊆ candidates.toFinset) (clique : G.IsNClique k s) :
    ∃ out : List V, accept out = true ∧ out.toFinset = s ∪ picked.toFinset := by
  induction k generalizing candidates picked s with
  | zero =>
      have hs : s = ∅ := Finset.card_eq_zero.mp clique.card_eq
      subst s
      exact ⟨picked, checked, by simp⟩
  | succ k ih =>
      have hn : s.Nonempty := Finset.card_pos.mp (by rw [clique.card_eq]; exact Nat.succ_pos k)
      let v := s.min' hn
      have hv : v ∈ s := Finset.min'_mem s hn
      have hvc : v ∈ candidates := List.mem_toFinset.mp (sub hv)
      have hc := (List.all_eq_true.mp checked) v hvc
      have hsub : s.erase v ⊆ (candidates.filter fun w => decide (v < w) && adj v w).toFinset := by
        intro w hw
        have hws : w ∈ s := Finset.mem_of_mem_erase hw
        have hvw : v < w := Finset.min'_lt_of_mem_erase_min' s hn hw
        simp only [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨List.mem_toFinset.mp (sub hws), hvw, edges v w (clique.isClique hv hws (ne_of_lt hvw))⟩
      obtain ⟨out, ha, hout⟩ := ih _ (v :: picked) (s.erase v) hc hsub (by simpa using clique.erase_of_mem hv)
      refine ⟨out, ha, ?_⟩
      rw [hout]; ext w; by_cases hw : w = v <;> simp [hw, hv]

end BoolCliqueCover

namespace CommonObstruction

def commonSet {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (domain s : Finset V) : Finset V :=
  domain.filter fun v => ∀ u ∈ s, G.Adj u v

theorem commonSet_map_le {V W : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : V ↪ W) (hom : ∀ u v, G.Adj u v → H.Adj (f u) (f v))
    (domain : Finset V) (targetDomain : Finset W) (s : Finset V)
    (domain_sub : ∀ v ∈ domain, f v ∈ targetDomain) :
    (commonSet G domain s).card ≤ (commonSet H targetDomain (s.map f)).card := by
  have sub : (commonSet G domain s).map f ⊆ commonSet H targetDomain (s.map f) := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hw
    obtain ⟨hvd, hvadj⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨domain_sub v hvd, fun x hx => ?_⟩
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    exact hom u v (hvadj u hu)
  simpa only [card_map] using card_le_card sub

theorem no_embedding_common {V W : Type*} [DecidableEq V] [DecidableEq W]
    [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (k bound : Nat)
    (host_bound : ∀ s : Finset W, H.IsNClique k s → (commonSet H univ s).card ≤ bound)
    {s : Finset V} (hs : G.IsNClique k s) (large : bound < (commonSet G univ s).card) :
    ¬ (G ⊑ H) := by
  rintro ⟨e⟩
  let f := e.toEmbedding
  have hom : ∀ u v, G.Adj u v → H.Adj (f u) (f v) := fun u v h => e.toHom.map_rel h
  have hmap : G.map f ≤ H := by rw [map_le_iff_le_comap]; exact hom
  have hb := host_bound (s.map f) (IsNClique.mono hmap hs.map)
  have hc := commonSet_map_le G H f hom univ univ s (by simp)
  exact (Nat.not_lt_of_ge (hc.trans hb)) large

end CommonObstruction


/- The four explicit 19-vertex hosts -/

section Hosts

open CommonObstruction

def graphOfRows (n : ℕ) (rows : List Nat) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (rows.getD i.val 0).testBit j.val = true ∧ (rows.getD j.val 0).testBit i.val = true
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : ℕ) (rows : List Nat) : DecidableRel (graphOfRows n rows).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

lemma cliqueFree_of_BCC (G : SimpleGraph (Fin 19)) (raw : Nat → Nat → Bool) (k : ℕ)
    (hed : ∀ i j : Fin 19, G.Adj i j → raw i.val j.val = true)
    (hchk : BoolCliqueCover.check raw (fun _ => false) k (List.range 19) [] = true) :
    G.CliqueFree k := by
  intro s hs
  have sub : s.map Fin.valEmbedding ⊆ (List.range 19).toFinset := by
    intro v hv; obtain ⟨x, _, rfl⟩ := mem_map.mp hv; simp [x.isLt]
  have he : ∀ v w : Nat, (G.map Fin.valEmbedding).Adj v w → raw v w = true := by
    rintro v w h
    obtain ⟨x, y, hxy, rfl, rfl⟩ := (map_adj Fin.valEmbedding G v w).mp h
    exact hed x y hxy
  have hs_map : (G.map Fin.valEmbedding).IsNClique k (s.map Fin.valEmbedding) := by
    refine ⟨fun a ha b hb hne => ?_, by simp [hs.card_eq]⟩
    obtain ⟨x, hx, rfl⟩ := mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hb
    exact (map_adj _ _ _ _).mpr ⟨x, y, hs.isClique hx hy (fun h => hne (congrArg _ h)), rfl, rfl⟩
  obtain ⟨_, ha, _⟩ := BoolCliqueCover.complete (G.map Fin.valEmbedding) raw he
    (fun _ => false) k (List.range 19) [] _ hchk sub hs_map
  cases ha

lemma maximal_of_BCC (G : SimpleGraph (Fin 19)) (raw : Nat → Nat → Bool)
    (hed : ∀ i j : Fin 19, G.Adj i j → raw i.val j.val = true)
    (hchk : BoolCliqueCover.check raw (fun _ => false) 3 (List.range 19) [] = true)
    (hc : ∀ u v : Fin 19, u ≠ v → ¬ G.Adj u v → ∃ w : Fin 19, G.Adj u w ∧ G.Adj v w) :
    Maximal (fun D => ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ D)) G := by
  refine maximal_of G ?_ hc
  intro a b c hab hac hbc
  exact cliqueFree_of_BCC G raw 3 hed hchk {a, b, c} (is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

def cycle5 : SimpleGraph (Fin 5) where
  Adj i j := j = i + 1 ∨ i = j + 1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel cycle5.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

def balancedColor (v : Fin 19) : Fin 5 := ⟨v.val % 5, Nat.mod_lt _ (by decide)⟩
def bal19 : SimpleGraph (Fin 19) := cycle5.comap balancedColor

instance : DecidableRel bal19.Adj := fun _ _ => inferInstanceAs (Decidable (cycle5.Adj _ _))

lemma bal19_maximal : Maximal (fun D => ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ D)) bal19 := by
  refine maximal_of bal19 ?_ ?_
  · have ht : ∀ a b c : Fin 5, cycle5.Adj a b → cycle5.Adj a c → ¬ cycle5.Adj b c := by decide
    intro a b c hab hac hbc; exact ht _ _ _ hab hac hbc
  · have hc : ∀ a b : Fin 5, ¬ cycle5.Adj a b → ∃ c : Fin 5, cycle5.Adj a c ∧ cycle5.Adj b c := by decide
    intro u v _ huv
    obtain ⟨c, hac, hbc⟩ := hc (balancedColor u) (balancedColor v) huv
    refine ⟨⟨c.val, by omega⟩, ?_, ?_⟩
    · simpa [bal19, balancedColor, Nat.mod_eq_of_lt c.isLt] using hac
    · simpa [bal19, balancedColor, Nat.mod_eq_of_lt c.isLt] using hbc

def c0OrigRows : List Nat := [30784, 18304, 459840, 231552, 364800, 434688, 33669, 274506, 141394, 71778, 47110, 263945, 132753, 66977, 491523, 17528, 25116, 20780, 18612]
def h0Rows : List Nat := [493502, 505981, 64443, 292727, 159471, 89567, 490554, 249653, 382637, 451997, 476153, 258294, 387438, 449118, 16380, 473991, 433635, 372435, 243531]
def rawC0Adj (u v : Nat) : Bool := (c0OrigRows.getD u 0).testBit v
def rawH0Adj (u v : Nat) : Bool := (h0Rows.getD u 0).testBit v

def H0 : SimpleGraph (Fin 19) := graphOfRows 19 h0Rows
def C0 : SimpleGraph (Fin 19) := H0ᶜ

instance : DecidableRel H0.Adj := inferInstanceAs (DecidableRel (graphOfRows 19 h0Rows).Adj)
instance : DecidableRel C0.Adj := inferInstanceAs (DecidableRel H0ᶜ.Adj)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem c0_tri_check :
    BoolCliqueCover.check rawC0Adj (fun _ => false) 3 (List.range 19) [] = true := by
  decide +kernel

theorem c0_edges_ok : ∀ i j : Fin 19, C0.Adj i j → rawC0Adj i.val j.val = true := by
  decide +kernel

theorem C0_maximal : Maximal (fun D => ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ D)) C0 :=
  maximal_of_BCC C0 rawC0Adj c0_edges_ok c0_tri_check (by decide +kernel)

def commonCountH0 (xs : List Nat) : Nat :=
  let mask := xs.foldl (fun acc u => acc &&& h0Rows.getD u 0) (2^19 - 1)
  ((List.range 19).filter mask.testBit).length

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem h0_b4_check :
    BoolCliqueCover.check rawH0Adj (fun xs => decide (commonCountH0 xs ≤ 3)) 4 (List.range 19) [] = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem h0_b5_check :
    BoolCliqueCover.check rawH0Adj (fun xs => decide (commonCountH0 xs ≤ 1)) 5 (List.range 19) [] = true := by
  decide +kernel

theorem h0_edges_ok : ∀ i j : Fin 19, H0.Adj i j → rawH0Adj i.val j.val = true := by
  decide +kernel

lemma commonCountH0_ge (s : Finset (Fin 19)) (out : List Nat)
    (hout : out.toFinset = s.map Fin.valEmbedding) :
    (commonSet H0 univ s).card ≤ commonCountH0 out := by
  have hsub : (commonSet H0 univ s).map Fin.valEmbedding ⊆
      (List.range 19).toFinset.filter (fun v => (out.foldl (fun acc u => acc &&& h0Rows.getD u 0) (2^19 - 1)).testBit v) := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hw
    simp only [CommonObstruction.commonSet, mem_filter, mem_univ, true_and] at hv
    simp only [mem_filter, List.mem_toFinset, List.mem_range]
    refine ⟨v.isLt, ?_⟩
    have hfold : ∀ (l : List Nat) (init k : Nat),
        (l.foldl (fun acc u => acc &&& h0Rows.getD u 0) init).testBit k =
          (init.testBit k && l.all fun u => (h0Rows.getD u 0).testBit k) := by
      intro l
      induction l with
      | nil => intro init k; simp
      | cons x xs ih =>
        intro init k
        simp only [List.foldl_cons, ih, Nat.testBit_and, List.all_cons, Bool.and_assoc]
    have h19 : (2^19 - 1 : Nat).testBit v.val = true :=
      (by decide : ∀ k < 19, (2^19 - 1 : Nat).testBit k = true) v.val v.isLt
    change (out.foldl (fun acc u => acc &&& h0Rows.getD u 0) (2^19 - 1)).testBit v.val = true
    rw [hfold, h19, Bool.true_and, List.all_eq_true]
    intro u hu
    have hum : u ∈ s.map Fin.valEmbedding := hout ▸ List.mem_toFinset.mpr hu
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hum
    exact h0_edges_ok x v (hv x hx)
  have hcard := card_le_card hsub
  rw [card_map] at hcard
  refine hcard.trans ?_
  rw [commonCountH0]
  have hnd : ((List.range 19).filter (fun v => (out.foldl (fun acc u => acc &&& h0Rows.getD u 0) (2^19 - 1)).testBit v)).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  apply card_le_card
  intro w hw
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, mem_filter] at hw ⊢
  exact ⟨hw.1, hw.2⟩

lemma H0_common_bound (k b : Nat)
    (hchk : BoolCliqueCover.check rawH0Adj (fun xs => decide (commonCountH0 xs ≤ b)) k (List.range 19) [] = true)
    (s : Finset (Fin 19)) (hs : H0.IsNClique k s) :
    (commonSet H0 univ s).card ≤ b := by
  have sub : s.map Fin.valEmbedding ⊆ (List.range 19).toFinset := by
    intro v hv; obtain ⟨x, _, rfl⟩ := mem_map.mp hv; simp [x.isLt]
  have he : ∀ v w : Nat, (H0.map Fin.valEmbedding).Adj v w → rawH0Adj v w = true := by
    rintro v w h
    obtain ⟨x, y, hxy, rfl, rfl⟩ := (map_adj Fin.valEmbedding H0 v w).mp h
    exact h0_edges_ok x y hxy
  have hs_map : (H0.map Fin.valEmbedding).IsNClique k (s.map Fin.valEmbedding) := by
    refine ⟨fun a ha b hb hne => ?_, by simp [hs.card_eq]⟩
    obtain ⟨x, hx, rfl⟩ := mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hb
    exact (map_adj _ _ _ _).mpr ⟨x, y, hs.isClique hx hy (fun h => hne (congrArg _ h)), rfl, rfl⟩
  obtain ⟨out, ha, hout⟩ := BoolCliqueCover.complete (H0.map Fin.valEmbedding) rawH0Adj he
    (fun xs => decide (commonCountH0 xs ≤ b)) k (List.range 19) [] _ hchk sub hs_map
  exact (commonCountH0_ge s out (by simpa using hout)).trans (of_decide_eq_true ha)

theorem H0_bound4 (s : Finset (Fin 19)) (hs : C0ᶜ.IsNClique 4 s) :
    (commonSet C0ᶜ univ s).card ≤ 3 := by
  have hEq : C0ᶜ = H0 := compl_compl H0
  have hsub : commonSet C0ᶜ univ s = commonSet H0 univ s := by
    ext x; simp [commonSet, hEq]
  rw [hsub]
  exact H0_common_bound 4 3 h0_b4_check s (hEq ▸ hs)

theorem H0_bound5 (s : Finset (Fin 19)) (hs : C0ᶜ.IsNClique 5 s) :
    (commonSet C0ᶜ univ s).card ≤ 1 := by
  have hEq : C0ᶜ = H0 := compl_compl H0
  have hsub : commonSet C0ᶜ univ s = commonSet H0 univ s := by
    ext x; simp [commonSet, hEq]
  rw [hsub]
  exact H0_common_bound 5 1 h0_b5_check s (hEq ▸ hs)

theorem C0_noK10 : ¬ ((⊤ : SimpleGraph (Fin 10)) ⊑ C0ᶜ) := by
  let s : Finset (Fin 10) := {0, 1, 2, 3, 4}
  have hs : (⊤ : SimpleGraph (Fin 10)).IsNClique 5 s := by decide
  have hl : 1 < (commonSet (⊤ : SimpleGraph (Fin 10)) univ s).card := by decide
  exact no_embedding_common (⊤ : SimpleGraph (Fin 10)) C0ᶜ 5 1 H0_bound5 hs hl

def circGen (d : Fin 19) : Bool :=
  decide (d.val = 1 ∨ d.val = 4 ∨ d.val = 6 ∨ d.val = 13 ∨ d.val = 15 ∨ d.val = 18)

def C_circ : SimpleGraph (Fin 19) where
  Adj u v := circGen (u - v)
  symm := ⟨by
    have hs : ∀ d : Fin 19, circGen d = true → circGen (-d) = true := by decide
    intro u v huv
    simpa [neg_sub] using hs (u - v) huv⟩
  loopless := ⟨by decide⟩

instance : DecidableRel C_circ.Adj := fun _ _ => inferInstanceAs (Decidable (circGen _ = true))

def H_circ : SimpleGraph (Fin 19) := C_circᶜ
instance : DecidableRel H_circ.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ ¬ C_circ.Adj u v))

theorem C_circ_maximal : Maximal (fun D => ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ D)) C_circ := by
  refine maximal_of C_circ ?_ ?_
  · have ht : ∀ a b : Fin 19, circGen a = true → circGen b = true → circGen (a + b) = true → False := by decide
    intro u v w huv huw hvw
    apply ht (u - v) (v - w) huv hvw
    have huw' : circGen (u - w) = true := huw
    simpa [sub_add_sub_cancel] using huw'
  · have hc : ∀ d : Fin 19, d ≠ 0 → circGen d = false → ∃ a : Fin 19, circGen a = true ∧ circGen (d - a) = true := by decide
    have hsymm : ∀ d : Fin 19, circGen d = true → circGen (-d) = true := by decide
    intro u v hne huv
    have huv' : circGen (v - u) = false := Bool.eq_false_iff.mpr fun h =>
      huv (by simpa [C_circ, neg_sub] using hsymm _ h)
    obtain ⟨a, ha1, ha2⟩ := hc (v - u) (sub_ne_zero.mpr hne.symm) huv'
    refine ⟨u + a, ?_, ?_⟩
    · change circGen (u - (u + a)) = true
      rw [(by decide : ∀ u a : Fin 19, u - (u + a) = -a) u a]
      exact hsymm a ha1
    · change circGen (v - (u + a)) = true
      rw [(by decide : ∀ v u a : Fin 19, v - (u + a) = v - u - a) v u a]
      exact ha2

def hCircRows : List Nat := [221100, 442200, 360113, 195939, 391878, 259469, 518938, 513589, 502891, 481495, 438703, 353119, 181951, 363902, 203517, 407034, 289781, 55275, 110550]
def rawHCircAdj (u v : Nat) : Bool := (hCircRows.getD u 0).testBit v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem hcirc_k6_nbr_check :
    BoolCliqueCover.check rawHCircAdj (fun _ => false) 6 [2,3,5,7,8,9,10,11,12,14,16,17] [] = true := by
  decide +kernel

theorem hcirc_edges_ok : ∀ i j : Fin 19, H_circ.Adj i j → rawHCircAdj i.val j.val = true := by
  decide +kernel

theorem H_circ_rows_iff : ∀ u v : Fin 19, H_circ.Adj u v ↔ (hCircRows.getD u.val 0).testBit v.val = true := by
  decide +kernel

theorem H_circ_cliqueFree7 : H_circ.CliqueFree 7 := by
  intro s hs
  have hne : s.Nonempty := Finset.card_pos.mp (by rw [hs.card_eq]; decide)
  obtain ⟨v0, hv0⟩ := hne
  let τ : Fin 19 ≃ Fin 19 := Equiv.subRight v0
  have hτ : ∀ x y : Fin 19, H_circ.Adj x y → H_circ.Adj (τ x) (τ y) := by
    intro x y ⟨hxy, hn⟩
    refine ⟨τ.injective.ne hxy, ?_⟩
    simpa [τ, C_circ, sub_sub_sub_cancel_right] using hn
  let s' := s.map τ.toEmbedding
  have hs' : H_circ.IsNClique 7 s' := by
    refine ⟨fun x hx y hy hne => ?_, by simp [s', hs.card_eq]⟩
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    exact hτ a b (hs.isClique ha hb (fun h => hne (congrArg τ h)))
  have h0 : (0 : Fin 19) ∈ s' := mem_map.mpr ⟨v0, hv0, sub_self v0⟩
  let t := (s'.erase 0).map Fin.valEmbedding
  have ht_cl : (H_circ.map Fin.valEmbedding).IsNClique 6 t := by
    have hs_er := hs'.erase_of_mem h0
    refine ⟨fun a ha b hb hne => ?_, by change ((s'.erase 0).map Fin.valEmbedding).card = 6; rw [Finset.card_map]; exact hs_er.card_eq⟩
    obtain ⟨x, hx, rfl⟩ := mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hb
    exact (map_adj _ _ _ _).mpr ⟨x, y, hs_er.isClique hx hy (fun h => hne (congrArg _ h)), rfl, rfl⟩
  have ht_sub : t ⊆ ([2,3,5,7,8,9,10,11,12,14,16,17] : List Nat).toFinset := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hw
    obtain ⟨hx0, hxs⟩ := mem_erase.mp hx
    have hadj : H_circ.Adj 0 x := hs'.isClique h0 hxs hx0.symm
    have : x.val ∈ [2,3,5,7,8,9,10,11,12,14,16,17] := by
      have hbad : ∀ z : Fin 19, H_circ.Adj 0 z → z.val ∈ [2,3,5,7,8,9,10,11,12,14,16,17] := by decide
      exact hbad x hadj
    simpa using this
  have he : ∀ v w : Nat, (H_circ.map Fin.valEmbedding).Adj v w → rawHCircAdj v w = true := by
    rintro v w h
    obtain ⟨x, y, hxy, rfl, rfl⟩ := (map_adj Fin.valEmbedding H_circ v w).mp h
    exact hcirc_edges_ok x y hxy
  obtain ⟨_, ha, _⟩ := BoolCliqueCover.complete (H_circ.map Fin.valEmbedding) rawHCircAdj he
    (fun _ => false) 6 [2,3,5,7,8,9,10,11,12,14,16,17] [] t hcirc_k6_nbr_check ht_sub ht_cl
  cases ha

theorem C_circ_noK10 : ¬ ((⊤ : SimpleGraph (Fin 10)) ⊑ C_circᶜ) :=
  no_top_of_cliqueFree H_circ (by decide) H_circ_cliqueFree7

lemma H_circ_symm {G : SimpleGraph (Fin 10)} (v0 v1 : Fin 10) (hne : v0 ≠ v1)
    (e : G.Copy H_circ) :
    ∃ f : Fin 10 ↪ Fin 19, (∀ u v, G.Adj u v → H_circ.Adj (f u) (f v)) ∧
      (f v0).val = 0 ∧ 1 ≤ (f v1).val ∧ (f v1).val ≤ 9 := by
  let τ : Fin 19 ≃ Fin 19 := Equiv.subRight (e v0)
  let f1 : Fin 10 ↪ Fin 19 := e.toEmbedding.trans τ
  have hf1 : ∀ u v, G.Adj u v → H_circ.Adj (f1 u) (f1 v) := by
    intro u v huv
    have hadj := e.toHom.map_rel huv
    refine ⟨τ.injective.ne hadj.1, ?_⟩
    have hbad : circGen (e.toEmbedding u - e.toEmbedding v) = false := Bool.eq_false_iff.mpr hadj.2
    simpa [f1, τ, C_circ, sub_sub_sub_cancel_right] using hbad
  have hv0 : f1 v0 = 0 := sub_self (e v0)
  have hv1 : f1 v1 ≠ 0 := by
    intro h
    exact hne (f1.injective (h.trans hv0.symm)).symm
  by_cases hle : (f1 v1).val ≤ 9
  · refine ⟨f1, hf1, by simp [hv0], Nat.pos_of_ne_zero (fun hz => hv1 (Fin.ext hz)), hle⟩
  · let ρ : Fin 19 ≃ Fin 19 := Equiv.neg (Fin 19)
    let f2 : Fin 10 ↪ Fin 19 := f1.trans ρ
    have hneg : ∀ d : Fin 19, circGen d = true → circGen (-d) = true := by decide
    have hf2 : ∀ u v, G.Adj u v → H_circ.Adj (f2 u) (f2 v) := by
      intro u v huv
      have h1 := hf1 u v huv
      refine ⟨ρ.injective.ne h1.1, ?_⟩
      intro hbad
      apply h1.2
      have hneg_bad : circGen (-(f2 u - f2 v)) = true := hneg _ hbad
      have hfl : -(f2 u - f2 v) = f1 u - f1 v :=
        (by decide : ∀ x y : Fin 19, -((-x) - (-y)) = x - y) (f1 u) (f1 v)
      rwa [hfl] at hneg_bad
    have hpos : (f1 v1).val > 9 := Nat.lt_of_not_ge hle
    have hlt : (f1 v1).val < 19 := (f1 v1).isLt
    have hval : (f2 v1).val = 19 - (f1 v1).val := by
      simp [f2, ρ, Fin.val_neg, if_neg hv1]
    refine ⟨f2, hf2, by simp [f2, ρ, hv0], by omega, by omega⟩

def c1OrigRows : List Nat := [462080, 462080, 62208, 62208, 313728, 209216, 313504, 208976, 63, 461836, 61955, 12883, 265388, 265388, 197724, 197724, 49827, 49827, 12883]
def h1Rows : List Nat := [62206, 62205, 462075, 462071, 210543, 315039, 210719, 315183, 523968, 61939, 461308, 509356, 254803, 250707, 310179, 293795, 408924, 343388, 249260]
def rawC1Adj (u v : Nat) : Bool := (c1OrigRows.getD u 0).testBit v
def rawH1Adj (u v : Nat) : Bool := (h1Rows.getD u 0).testBit v

def H1 : SimpleGraph (Fin 19) := graphOfRows 19 h1Rows
def C1 : SimpleGraph (Fin 19) := H1ᶜ
instance : DecidableRel H1.Adj := inferInstanceAs (DecidableRel (graphOfRows 19 h1Rows).Adj)
instance : DecidableRel C1.Adj := inferInstanceAs (DecidableRel H1ᶜ.Adj)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem c1_tri_check :
    BoolCliqueCover.check rawC1Adj (fun _ => false) 3 (List.range 19) [] = true := by
  decide +kernel

theorem c1_edges_ok : ∀ i j : Fin 19, C1.Adj i j → rawC1Adj i.val j.val = true := by
  decide +kernel

theorem C1_maximal : Maximal (fun D => ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ D)) C1 :=
  maximal_of_BCC C1 rawC1Adj c1_edges_ok c1_tri_check (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem h1_k8_check :
    BoolCliqueCover.check rawH1Adj (fun _ => false) 8 (List.range 19) [] = true := by
  decide +kernel

theorem h1_edges_ok : ∀ i j : Fin 19, H1.Adj i j → rawH1Adj i.val j.val = true := by
  decide +kernel

theorem H1_rows_iff : ∀ u v : Fin 19, H1.Adj u v ↔ (h1Rows.getD u.val 0).testBit v.val = true := by
  decide +kernel

theorem H1_cliqueFree8 : H1.CliqueFree 8 :=
  cliqueFree_of_BCC H1 rawH1Adj 8 h1_edges_ok h1_k8_check

theorem C1_noK10 : ¬ ((⊤ : SimpleGraph (Fin 10)) ⊑ C1ᶜ) := by
  have hEq : C1ᶜ = H1 := compl_compl H1
  rw [hEq]
  exact no_top_of_cliqueFree H1 (by decide) H1_cliqueFree8

def h1Auts : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],[2,3,0,1,5,4,7,6,8,10,9,12,11,18,16,17,14,15,13],[1,0,3,2,5,4,7,6,8,9,10,16,14,15,12,13,11,18,17],[3,2,1,0,4,5,6,7,8,10,9,14,16,17,11,18,12,13,15],[0,1,3,2,5,4,7,6,8,9,10,16,14,15,13,12,18,11,17],[1,0,2,3,4,5,6,7,8,9,10,18,13,12,14,15,16,17,11],[2,3,1,0,5,4,7,6,8,10,9,13,18,11,16,17,14,15,12],[3,2,0,1,4,5,6,7,8,10,9,14,16,17,18,11,13,12,15],[0,1,2,3,5,4,7,6,8,9,10,17,15,14,12,13,11,18,16],[0,1,3,2,4,5,6,7,8,9,10,18,12,13,15,14,17,16,11],[1,0,2,3,5,4,7,6,8,9,10,17,15,14,12,13,18,11,16],[1,0,3,2,4,5,6,7,8,9,10,11,12,13,15,14,17,16,18],[2,3,0,1,4,5,6,7,8,10,9,15,17,16,11,18,12,13,14],[2,3,1,0,4,5,6,7,8,10,9,15,17,16,18,11,12,13,14],[3,2,0,1,5,4,7,6,8,10,9,12,18,11,17,16,15,14,13],[3,2,1,0,5,4,7,6,8,10,9,12,11,18,17,16,15,14,13],[0,1,2,3,4,5,6,7,8,9,10,11,13,12,14,15,16,17,18],[1,0,2,3,5,4,7,6,8,9,10,16,14,15,13,12,11,18,17],[2,3,0,1,5,4,7,6,8,10,9,13,11,18,16,17,14,15,12],[2,3,1,0,4,5,6,7,8,10,9,14,16,17,11,18,13,12,15]]
def h1PairList : List (Nat × Nat) := [(0,8022),(4,7137),(6,7089),(8,2641),(9,7509),(11,350197)]

def isAut19 (rows : List Nat) (p : List Nat) : Bool :=
  p.length == 19 &&
  (List.range 19).all (fun i => p.getD i 0 < 19) &&
  (List.range 19).all (fun i => (List.range 19).all fun j =>
    decide (i = j) || (decide (p.getD i 0 ≠ p.getD j 0) &&
      ((rows.getD i 0).testBit j == (rows.getD (p.getD i 0) 0).testBit (p.getD j 0))))

def validH1Pair (u v : Nat) : Bool :=
  match h1PairList.find? (fun p => p.1 == u) with
  | some (_, m) => m.testBit v
  | none => false

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem h1Auts_valid : h1Auts.all (isAut19 h1Rows) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem h1Auts_cover :
    (List.range 19).all (fun u => (List.range 19).all fun v =>
      decide (u = v) || h1Auts.any (fun p => validH1Pair (p.getD u 0) (p.getD v 0))) = true := by
  decide +kernel

lemma mem_and_pred_of_find? {α : Type*} (p : α → Bool) :
    ∀ (l : List α) {r : α}, l.find? p = some r → r ∈ l ∧ p r = true
  | [], _, h => by simp at h
  | x :: xs, r, h => by
    simp only [List.find?] at h
    split at h
    · cases h; exact ⟨List.mem_cons_self, ‹_›⟩
    · obtain ⟨hm, hp⟩ := mem_and_pred_of_find? p xs h
      exact ⟨List.mem_cons_of_mem _ hm, hp⟩

lemma H1_symm {G : SimpleGraph (Fin 10)} (v0 v1 : Fin 10) (hne : v0 ≠ v1)
    (e : G.Copy H1) :
    ∃ f : Fin 10 ↪ Fin 19, (∀ u v, G.Adj u v → H1.Adj (f u) (f v)) ∧
      ∃ r ∈ h1PairList, (f v0).val = r.1 ∧ r.2.testBit (f v1).val = true := by
  have hcov := List.all_eq_true.mp (List.all_eq_true.mp h1Auts_cover (e v0).val (List.mem_range.mpr (e v0).isLt))
    (e v1).val (List.mem_range.mpr (e v1).isLt)
  have hene : e v0 ≠ e v1 := fun h => hne (e.injective h)
  have hneval : (e v0).val ≠ (e v1).val := fun h => hene (Fin.ext h)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hcov
  obtain ⟨p, hp, hvalid⟩ := hcov.resolve_left hneval
  have hp_ok := List.all_eq_true.mp h1Auts_valid p hp
  simp only [isAut19, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true] at hp_ok
  rcases hp_ok with ⟨⟨_, hp_lt⟩, hp_adj⟩
  let g : Fin 19 → Fin 19 := fun x => ⟨p.getD x.val 0, hp_lt x.val x.isLt⟩
  have hg_inj : Function.Injective g := by
    intro a b hab
    by_contra hneab
    have h1 := (hp_adj a.val a.isLt b.val b.isLt).resolve_left (fun heq => hneab (Fin.ext heq))
    have hne_val : p.getD a.val 0 ≠ p.getD b.val 0 := h1.1
    exact hne_val (congrArg Fin.val hab)
  let f : Fin 10 ↪ Fin 19 := e.toEmbedding.trans ⟨g, hg_inj⟩
  have hf : ∀ u v, G.Adj u v → H1.Adj (f u) (f v) := by
    intro u v huv
    have hH := e.toHom.map_rel huv
    have hneuv : e u ≠ e v := hH.1
    have hpair := (hp_adj (e u).val (e u).isLt (e v).val (e v).isLt).resolve_left (fun heq => hneuv (Fin.ext heq))
    have hbit := beq_iff_eq.mp hpair.2
    have hpair' := (hp_adj (e v).val (e v).isLt (e u).val (e u).isLt).resolve_left (fun heq => hneuv.symm (Fin.ext heq))
    have hbit2 := beq_iff_eq.mp hpair'.2
    refine ⟨hg_inj.ne hneuv, ?_, ?_⟩
    · have h1 : (h1Rows.getD (p.getD (e u).val 0) 0).testBit (p.getD (e v).val 0) = true :=
        hbit.symm.trans hH.2.1
      change (h1Rows.getD (f u).val 0).testBit (f v).val = true at h1
      exact h1
    · have h2 : (h1Rows.getD (p.getD (e v).val 0) 0).testBit (p.getD (e u).val 0) = true :=
        hbit2.symm.trans hH.2.2
      change (h1Rows.getD (f v).val 0).testBit (f u).val = true at h2
      exact h2
  refine ⟨f, hf, ?_⟩
  unfold validH1Pair at hvalid
  cases hfind : h1PairList.find? (fun q => q.1 == p.getD (e v0).val 0) with
  | none => rw [hfind] at hvalid; contradiction
  | some r =>
    rw [hfind] at hvalid
    obtain ⟨hr_mem, hr_pred⟩ := mem_and_pred_of_find? (fun q => q.1 == p.getD (e v0).val 0) h1PairList hfind
    have hr1 : r.1 = p.getD (e v0).val 0 := beq_iff_eq.mp hr_pred
    exact ⟨r, hr_mem, hr1.symm, hvalid⟩

end Hosts


/- Normalization inside bal19ᶜ (adapted from R3.H2.R1.H3.R1.H4) -/

section Normalize

def fiberSize {V I : Type*} [Fintype V] [DecidableEq I] (color : V → I) (i : I) : ℕ :=
  Fintype.card {v : V // color v = i}

noncomputable def fiberEquiv {V I : Type*} [Fintype V] [DecidableEq I] (color : V → I) :
    V ≃ Σ i : I, Fin (fiberSize color i) :=
  (Equiv.sigmaFiberEquiv color).symm.trans
    (Equiv.sigmaCongrRight fun i => Fintype.equivFin {v : V // color v = i})

@[simp] lemma fiberEquiv_color {V I : Type*} [Fintype V] [DecidableEq I] (color : V → I) (v : V) :
    (fiberEquiv color v).1 = color v := rfl

lemma sum_fiberSize {V I : Type*} [Fintype V] [Fintype I] [DecidableEq I] (color : V → I) :
    ∑ i, fiberSize color i = Fintype.card V := by
  have hc := Fintype.card_congr (fiberEquiv color)
  simpa only [Fintype.card_sigma, Fintype.card_fin] using hc.symm

lemma fiberSize_le {V W I : Type*} [Fintype V] [Fintype W] [DecidableEq I]
    (color : W → I) (f : V ↪ W) (i : I) :
    fiberSize (color ∘ f) i ≤ fiberSize color i := by
  let g : {v : V // color (f v) = i} → {w : W // color w = i} := fun v => ⟨f v.val, v.property⟩
  apply Fintype.card_le_of_injective g
  intro v w h
  exact Subtype.ext (f.injective (congrArg Subtype.val h))

def canonical (L : SimpleGraph (Fin 5)) (a : Fin 5 → ℕ) : SimpleGraph (Σ i : Fin 5, Fin (a i)) :=
  (L.comap (fun v => v.1))ᶜ

instance (L : SimpleGraph (Fin 5)) [DecidableRel L.Adj] (a : Fin 5 → ℕ) :
    DecidableRel (canonical L a).Adj := by
  unfold canonical; infer_instance

noncomputable def placementIso (L : SimpleGraph (Fin 5)) {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    (color : W → Fin 5) (f : V ↪ W) :
    ((L.comap color)ᶜ.comap f) ≃g canonical L (fiberSize (color ∘ f)) where
  toEquiv := fiberEquiv (color ∘ f)
  map_rel_iff' := by
    intro v w
    simp only [canonical, compl_adj, comap_adj, fiberEquiv_color,
      (fiberEquiv (color ∘ f)).injective.ne_iff, f.injective.ne_iff, Function.comp_apply]

lemma normalized_subgraph (L : SimpleGraph (Fin 5)) {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    (color : W → Fin 5) (f : V ↪ W) (G : SimpleGraph V) (hG : G ≤ (L.comap color)ᶜ.comap f) :
    G.map (fiberEquiv (color ∘ f)).toEmbedding ≤ canonical L (fiberSize (color ∘ f)) := by
  rw [map_le_iff_le_comap]
  intro v w h
  exact (placementIso L color f).map_rel_iff.mpr (hG h)

lemma normalized_edge_bound (L : SimpleGraph (Fin 5)) [DecidableRel L.Adj]
    {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    (color : W → Fin 5) (f : V ↪ W) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G ≤ (L.comap color)ᶜ.comap f) :
    G.edgeFinset.card ≤ (canonical L (fiberSize (color ∘ f))).edgeFinset.card := by
  classical
  have h := card_le_card (edgeFinset_mono (normalized_subgraph L color f G hG))
  rwa [card_edgeFinset_map] at h

def flatCanonical (L : SimpleGraph (Fin 5)) (a : Fin 5 → ℕ) :
    SimpleGraph (Fin (∑ i, a i)) :=
  (L.comap (fun v => ((finSigmaFinEquiv (n := a)).symm v).1))ᶜ

instance (L : SimpleGraph (Fin 5)) [DecidableRel L.Adj] (a : Fin 5 → ℕ) :
    DecidableRel (flatCanonical L a).Adj := by
  unfold flatCanonical; infer_instance

def flattenIso (L : SimpleGraph (Fin 5)) (a : Fin 5 → ℕ) :
    canonical L a ≃g flatCanonical L a where
  toEquiv := finSigmaFinEquiv
  map_rel_iff' := by
    intro v w
    simp only [canonical, flatCanonical, compl_adj, comap_adj, finSigmaFinEquiv.injective.ne_iff,
      Equiv.symm_apply_apply]

def allocationEquiv (a b : Fin 5 → ℕ) (e : Fin 5 ≃ Fin 5) (h : ∀ i, a i = b (e i)) :
    (Σ i : Fin 5, Fin (a i)) ≃ Σ i : Fin 5, Fin (b i) :=
  Equiv.sigmaCongr e (fun i => finCongr (h i))

@[simp] lemma allocationEquiv_color (a b : Fin 5 → ℕ) (e : Fin 5 ≃ Fin 5)
    (h : ∀ i, a i = b (e i)) (v : Σ i : Fin 5, Fin (a i)) :
    (allocationEquiv a b e h v).1 = e v.1 := rfl

def allocationIso (L : SimpleGraph (Fin 5)) (a b : Fin 5 → ℕ) (e : L ≃g L)
    (h : ∀ i, a i = b (e i)) : canonical L a ≃g canonical L b where
  toEquiv := allocationEquiv a b e.toEquiv h
  map_rel_iff' := by
    intro v w
    simp only [canonical, compl_adj, comap_adj, allocationEquiv_color,
      (allocationEquiv a b e.toEquiv h).injective.ne_iff, RelIso.coe_fn_toEquiv, e.map_rel_iff]

lemma cycle5_canonical_edges (a : Fin 5 → ℕ) :
    (canonical cycle5 a).edgeFinset.card =
      (∑ i, a i).choose 2 - ∑ i, a i * a (i + 1) := by
  let s : Finset (Sym2 (Σ i : Fin 5, Fin (a i))) := Finset.univ.filter fun e =>
    Sym2.lift ⟨fun u v => decide (u ≠ v ∧ cycle5.Adj u.1 v.1), by
      intro u v; simp only [ne_comm, cycle5.adj_comm]⟩ e = true
  have hdisj : Disjoint (canonical cycle5 a).edgeFinset s := by
    rw [Finset.disjoint_left]
    intro e he hs
    obtain ⟨⟨u, v⟩, rfl⟩ := Quot.exists_rep e
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    simp only [canonical, compl_adj, comap_adj] at he
    simp only [mem_filter, mem_univ, true_and, s, Sym2.lift_mk, decide_eq_true_eq] at hs
    exact he.2 hs.2
  have hunion : (canonical cycle5 a).edgeFinset ∪ s = (⊤ : SimpleGraph (Σ i, Fin (a i))).edgeFinset := by
    ext e
    obtain ⟨⟨u, v⟩, rfl⟩ := Quot.exists_rep e
    have hmem1 : s(u, v) ∈ (canonical cycle5 a).edgeFinset ↔ u ≠ v ∧ ¬ cycle5.Adj u.1 v.1 := by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; rfl
    have hmem2 : s(u, v) ∈ (⊤ : SimpleGraph (Σ i, Fin (a i))).edgeFinset ↔ u ≠ v := by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; rfl
    simp only [mem_union, hmem1, hmem2, s, mem_filter, mem_univ, true_and, Sym2.lift_mk, decide_eq_true_eq]
    by_cases h : cycle5.Adj u.1 v.1 <;> simp [h]
  have hsum : (canonical cycle5 a).edgeFinset.card + s.card = (∑ i, a i).choose 2 := by
    rw [← card_union_of_disjoint hdisj, hunion, card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_sigma]
    simp
  have hscard : s.card = ∑ i : Fin 5, a i * a (i + 1) := by
    let g : (Σ i : Fin 5, Fin (a i) × Fin (a (i + 1))) → Sym2 (Σ i : Fin 5, Fin (a i)) :=
      fun ⟨i, x, y⟩ => s(⟨i, x⟩, ⟨i + 1, y⟩)
    have hginj : Function.Injective g := by
      rintro ⟨i, x, y⟩ ⟨j, x', y'⟩ h
      simp only [g, Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hij : i = j := congrArg Sigma.fst h1
        subst hij
        obtain rfl : x = x' := eq_of_heq (Sigma.ext_iff.mp h1).2
        obtain rfl : y = y' := eq_of_heq (Sigma.ext_iff.mp h2).2
        rfl
      · have h1' : i = j + 1 := congrArg Sigma.fst h1
        have h2' : i + 1 = j := congrArg Sigma.fst h2
        exfalso
        have hbad : ∀ k : Fin 5, k + 1 + 1 ≠ k := by decide
        exact hbad i (by rw [h2', ← h1'])
    have hgrange : (Finset.univ.image g) = s := by
      ext e
      obtain ⟨⟨u, v⟩, rfl⟩ := Quot.exists_rep e
      simp only [mem_image, mem_univ, true_and, Sigma.exists, Prod.exists, s, mem_filter,
        Sym2.lift_mk, decide_eq_true_eq]
      constructor
      · rintro ⟨i, x, y, h⟩
        simp only [g, Sym2.eq_iff] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨fun he => (by decide : ∀ k : Fin 5, k ≠ k + 1) i (congrArg Sigma.fst he), Or.inl rfl⟩
        · exact ⟨fun he => (by decide : ∀ k : Fin 5, k + 1 ≠ k) i (congrArg Sigma.fst he), Or.inr rfl⟩
      · rintro ⟨hne, h | h⟩
        · rcases u with ⟨i, x⟩; rcases v with ⟨j, y⟩; dsimp only at h; subst h
          exact ⟨i, x, y, by simp [g]⟩
        · rcases u with ⟨i, x⟩; rcases v with ⟨j, y⟩; dsimp only at h; subst h
          exact ⟨j, y, x, by simp [g, Sym2.eq_swap]⟩
    rw [← hgrange, card_image_of_injective _ hginj]
    simp [Fintype.card_sigma, Fintype.card_prod]
  omega

def d5Map (t : Fin 10) (i : Fin 5) : Fin 5 :=
  if h : t.val < 5 then i + ⟨t.val, h⟩ else ⟨t.val - 5, by have := t.isLt; omega⟩ - i

def d5InvMap (t : Fin 10) (i : Fin 5) : Fin 5 :=
  if h : t.val < 5 then i - ⟨t.val, h⟩ else d5Map t i

lemma d5_left_inv (t : Fin 10) (i : Fin 5) : d5InvMap t (d5Map t i) = i := by
  revert t i; decide

lemma d5_right_inv (t : Fin 10) (i : Fin 5) : d5Map t (d5InvMap t i) = i := by
  revert t i; decide

lemma d5_map_rel (t : Fin 10) (a b : Fin 5) :
    cycle5.Adj (d5Map t a) (d5Map t b) ↔ cycle5.Adj a b := by
  revert t a b; decide

def d5Equiv (t : Fin 10) : Fin 5 ≃ Fin 5 where
  toFun := d5Map t
  invFun := d5InvMap t
  left_inv := d5_left_inv t
  right_inv := d5_right_inv t

def d5Iso (t : Fin 10) : cycle5 ≃g cycle5 where
  toEquiv := d5Equiv t
  map_rel_iff' := fun {a b} => d5_map_rel t a b

def balCap : Fin 5 → ℕ := ![4, 4, 4, 4, 3]
lemma balCap_exact : ∀ i : Fin 5, fiberSize balancedColor i ≤ balCap i := by decide

def reindexAlloc (a : Fin 5 → Fin 6) (t : Fin 10) : Fin 5 → Fin 6 := fun i => a ((d5Equiv t).symm i)
def allowed10 : Finset (Fin 5 → Fin 6) := {![0,2,4,0,4], ![0,3,3,0,4], ![0,4,1,1,4]}

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem allocCheck45 :
    ∀ a : Fin 5 → Fin 6, (∑ i, (a i).val) = 10 → (∀ i, (a i).val ≤ balCap i) →
      (10 : ℕ).choose 2 ≤ (10 : ℕ).choose 2 - ∑ i, (a i).val * (a (i + 1)).val → False := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem allocCheck34 :
    ∀ a : Fin 5 → Fin 6, (∑ i, (a i).val) = 10 → (∀ i, (a i).val ≤ balCap i) →
      34 ≤ (10 : ℕ).choose 2 - ∑ i, (a i).val * (a (i + 1)).val →
      ∃ t : Fin 10, reindexAlloc a t ∈ allowed10 := by
  decide +kernel

theorem bal19_noK10 : ¬ ((⊤ : SimpleGraph (Fin 10)) ⊑ bal19ᶜ) := by
  rintro ⟨e⟩
  let a := fiberSize (balancedColor ∘ e.toEmbedding)
  have hsum : (∑ i, a i) = 10 := by simpa using sum_fiberSize (balancedColor ∘ e.toEmbedding)
  have hsize : ∀ i, a i ≤ balCap i := fun i => (fiberSize_le balancedColor e.toEmbedding i).trans (balCap_exact i)
  have hle : (⊤ : SimpleGraph (Fin 10)) ≤ bal19ᶜ.comap e.toEmbedding := fun u v h => e.toHom.map_rel h
  have hedge := normalized_edge_bound cycle5 balancedColor e.toEmbedding ⊤ hle
  rw [cycle5_canonical_edges, hsum, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at hedge
  let af : Fin 5 → Fin 6 := fun i => ⟨a i, Nat.lt_succ_of_le ((hsize i).trans (by revert i; decide))⟩
  exact allocCheck45 af hsum hsize hedge

def B1_rows : List Nat := [962, 961, 1016, 1012, 1004, 988, 959, 895, 767, 511]
def B2_rows : List Nat := [966, 965, 963, 1008, 1000, 984, 959, 895, 767, 511]
def B3_rows : List Nat := [1006, 1005, 1003, 999, 960, 15, 927, 863, 735, 479]

def B1_graph : SimpleGraph (Fin 10) := graphOfRows 10 B1_rows
def B2_graph : SimpleGraph (Fin 10) := graphOfRows 10 B2_rows
def B3_graph : SimpleGraph (Fin 10) := graphOfRows 10 B3_rows

instance : DecidableRel B1_graph.Adj := inferInstanceAs (DecidableRel (graphOfRows 10 B1_rows).Adj)
instance : DecidableRel B2_graph.Adj := inferInstanceAs (DecidableRel (graphOfRows 10 B2_rows).Adj)
instance : DecidableRel B3_graph.Adj := inferInstanceAs (DecidableRel (graphOfRows 10 B3_rows).Adj)

lemma flat_eq_B1 :
    (flatCanonical cycle5 (fun i => ((![0,2,4,0,4] : Fin 5 → Fin 6) i).val)).map
      (finCongr (by decide : (∑ i, ((![0,2,4,0,4] : Fin 5 → Fin 6) i).val) = 10)).toEmbedding = B1_graph := by
  ext u v; revert u v; decide +kernel

lemma flat_eq_B2 :
    (flatCanonical cycle5 (fun i => ((![0,3,3,0,4] : Fin 5 → Fin 6) i).val)).map
      (finCongr (by decide : (∑ i, ((![0,3,3,0,4] : Fin 5 → Fin 6) i).val) = 10)).toEmbedding = B2_graph := by
  ext u v; revert u v; decide +kernel

lemma flat_eq_B3 :
    (flatCanonical cycle5 (fun i => ((![0,4,1,1,4] : Fin 5 → Fin 6) i).val)).map
      (finCongr (by decide : (∑ i, ((![0,4,1,1,4] : Fin 5 → Fin 6) i).val) = 10)).toEmbedding = B3_graph := by
  ext u v; revert u v; decide +kernel

lemma normalize_case (G : SimpleGraph (Fin 10)) (hG : G.edgeSet.ncard = 34)
    (e : G.Copy bal19ᶜ) (t : Fin 10) (target : Fin 5 → Fin 6)
    (ht : reindexAlloc (fun i => ⟨fiberSize (balancedColor ∘ e.toEmbedding) i,
      Nat.lt_succ_of_le ((fiberSize_le balancedColor e.toEmbedding i).trans
        ((balCap_exact i).trans (by revert i; decide)))⟩) t = target)
    (B : SimpleGraph (Fin 10))
    (hsum : (∑ i, (target i).val) = 10)
    (hflat : (flatCanonical cycle5 (fun i => (target i).val)).map (finCongr hsum).toEmbedding = B) :
    ∃ H : SimpleGraph (Fin 10), Nonempty (G ≃g H) ∧ H.edgeSet.ncard = 34 ∧ H ≤ B := by
  classical
  let a := fiberSize (balancedColor ∘ e.toEmbedding)
  let c : Fin 5 → ℕ := fun i => (target i).val
  have heq : ∀ i, a i = c ((d5Iso t) i) := by
    intro i
    have hi := congrArg (fun f => (f ((d5Equiv t) i)).val) ht
    dsimp only [reindexAlloc] at hi
    rw [Equiv.symm_apply_apply] at hi
    exact hi
  let iso1 := ((placementIso cycle5 balancedColor e.toEmbedding).trans
    (allocationIso cycle5 a c (d5Iso t) heq)).trans
    (flattenIso cycle5 c)
  let iso := iso1.toEquiv.trans (finCongr hsum)
  have hG_le : G ≤ bal19ᶜ.comap e.toEmbedding := fun u v h => e.toHom.map_rel h
  have hcard_G : G.edgeFinset.card = 34 := by rw [← edgeNumber]; exact hG
  refine ⟨G.map iso.toEmbedding, ⟨SimpleGraph.Iso.map iso G⟩, by
    rw [edgeNumber]
    have hcard_map : #(G.map iso.toEmbedding).edgeFinset = #G.edgeFinset := by
      convert card_edgeFinset_map _ _ <;> infer_instance
    exact hcard_map.trans hcard_G, ?_⟩
  rw [← hflat]
  intro u v huv
  obtain ⟨x, y, hxy, rfl, rfl⟩ := (map_adj iso.toEmbedding G _ _).mp huv
  rw [map_adj]
  exact ⟨iso1 x, iso1 y, iso1.map_rel_iff.mpr (hG_le hxy), rfl, rfl⟩

theorem normalize_bal19 (G : SimpleGraph (Fin 10)) (hG : G.edgeSet.ncard = 34) (he : G ⊑ bal19ᶜ) :
    ∃ H : SimpleGraph (Fin 10), Nonempty (G ≃g H) ∧ H.edgeSet.ncard = 34 ∧
      (H ≤ B1_graph ∨ H ≤ B2_graph ∨ H ≤ B3_graph) := by
  classical
  obtain ⟨e⟩ := he
  let a := fiberSize (balancedColor ∘ e.toEmbedding)
  have hsum : (∑ i, a i) = 10 := by simpa using sum_fiberSize (balancedColor ∘ e.toEmbedding)
  have hsize : ∀ i, a i ≤ balCap i := fun i => (fiberSize_le balancedColor e.toEmbedding i).trans (balCap_exact i)
  have hG_le : G ≤ bal19ᶜ.comap e.toEmbedding := fun u v h => e.toHom.map_rel h
  have hedge : 34 ≤ (canonical cycle5 a).edgeFinset.card := by
    have hb := normalized_edge_bound cycle5 balancedColor e.toEmbedding G hG_le
    rw [← edgeNumber, hG] at hb; exact hb
  rw [cycle5_canonical_edges, hsum] at hedge
  let af : Fin 5 → Fin 6 := fun i => ⟨a i, Nat.lt_succ_of_le ((hsize i).trans (by revert i; decide))⟩
  obtain ⟨t, ht⟩ := allocCheck34 af hsum hsize hedge
  simp only [allowed10, mem_insert, mem_singleton] at ht
  rcases ht with hb | hb | hb
  · obtain ⟨H, hiso, hnc, hle⟩ := normalize_case G hG e t ![0,2,4,0,4] hb B1_graph (by decide) flat_eq_B1
    exact ⟨H, hiso, hnc, Or.inl hle⟩
  · obtain ⟨H, hiso, hnc, hle⟩ := normalize_case G hG e t ![0,3,3,0,4] hb B2_graph (by decide) flat_eq_B2
    exact ⟨H, hiso, hnc, Or.inr (Or.inl hle)⟩
  · obtain ⟨H, hiso, hnc, hle⟩ := normalize_case G hG e t ![0,4,1,1,4] hb B3_graph (by decide) flat_eq_B3
    exact ⟨H, hiso, hnc, Or.inr (Or.inr hle)⟩

end Normalize


/- Generic Orbit Coverage, C0 Obstruction Checker, and EmbeddingDFS -/

section OrbitCover

def sameSet (xs ys : List Nat) : Bool :=
  xs.length == ys.length && xs.all ys.contains && ys.all xs.contains

lemma mem_toFinset_of_sameSet {xs ys : List Nat} (h : sameSet xs ys = true) :
    xs.toFinset = ys.toFinset := by
  simp only [sameSet, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  ext x; simp only [List.mem_toFinset]
  exact ⟨fun hx => h.1.2 x hx, fun hx => h.2 x hx⟩

def applyGen (genEperm : List (List Nat)) (g : Nat) (xs : List Nat) : List Nat :=
  if g < genEperm.length then
    let ep := genEperm.getD g []
    xs.map (fun e => ep.getD e 0)
  else xs

def applyWord (genEperm : List (List Nat)) (word : Nat) (xs : List Nat) : List Nat :=
  if h : word == 0 then xs
  else applyWord genEperm (word / 16) (applyGen genEperm ((word % 16) - 1) xs)
termination_by word
decreasing_by
  have : word ≠ 0 := by simpa using h
  omega

def checkParent (m : Nat) (genEperm : List (List Nat)) (layers routes : List (List (List Nat))) (k r : Nat) : Bool :=
  let rep := (layers.getD k []).getD r []
  let nextLayer := layers.getD (k + 1) []
  let rRoutes := (routes.getD k []).getD r []
  (List.range m).all fun e =>
    if rep.contains e then true
    else
      let code := rRoutes.getD e 0
      (code % 256 < nextLayer.length) &&
      sameSet (applyWord genEperm (code / 256) (e :: rep)) (nextLayer.getD (code % 256) [])

def checkOrbitCover (m depth : Nat) (genEperm : List (List Nat)) (layers routes : List (List (List Nat))) : Bool :=
  (layers.getD 0 []) == [[]] &&
  (layers.all (fun l => l.all (fun rep => rep.all (· < m)))) &&
  (List.range depth).all (fun k =>
    let len := (layers.getD k []).length
    (List.range len).all (fun r => checkParent m genEperm layers routes k r))

def mkEdge (p : Nat × Nat) : Sym2 (Fin 10) :=
  s(⟨p.1 % 10, Nat.mod_lt _ (by decide)⟩, ⟨p.2 % 10, Nat.mod_lt _ (by decide)⟩)

def swapPerm (ab : Nat × Nat) : Equiv.Perm (Fin 10) :=
  Equiv.swap ⟨ab.1 % 10, Nat.mod_lt _ (by decide)⟩ ⟨ab.2 % 10, Nat.mod_lt _ (by decide)⟩

def checkBaseEdges (B : SimpleGraph (Fin 10)) [DecidableRel B.Adj] (m : Nat) (edgePairs : List (Nat × Nat)) : Bool :=
  edgePairs.length == m &&
  (List.range m).all (fun i =>
    (List.range m).all fun j => decide (i = j) || decide (mkEdge (edgePairs.getD i (0,0)) ≠ mkEdge (edgePairs.getD j (0,0)))) &&
  (List.range m).all (fun i => decide (mkEdge (edgePairs.getD i (0,0)) ∈ B.edgeFinset)) &&
  (B.edgeFinset.card == m)

def checkSwaps (B : SimpleGraph (Fin 10)) [DecidableRel B.Adj] (m : Nat)
    (edgePairs : List (Nat × Nat)) (swaps : List (Nat × Nat)) (genEperm : List (List Nat)) : Bool :=
  genEperm.length == swaps.length &&
  (List.range swaps.length).all (fun g =>
    let sp := swapPerm (swaps.getD g (0,0))
    let ep := genEperm.getD g []
    ep.length == m &&
    (List.range 10).all (fun u => (List.range 10).all fun v =>
      let fu : Fin 10 := Fin.ofNat 10 u
      let fv : Fin 10 := Fin.ofNat 10 v
      decide (B.Adj (sp fu) (sp fv) ↔ B.Adj fu fv)) &&
    (List.range m).all (fun i =>
      ep.getD i 0 < m &&
      decide (mkEdge (edgePairs.getD (ep.getD i 0) (0,0)) == Sym2.map sp (mkEdge (edgePairs.getD i (0,0))))))

def repEdgeFinset (edgePairs : List (Nat × Nat)) (rep : List Nat) : Finset (Sym2 (Fin 10)) :=
  (rep.map (fun e => mkEdge (edgePairs.getD e (0,0)))).toFinset

def deleteEdgesRows (baseRows : List Nat) (edgePairs : List (Nat × Nat)) (rep : List Nat) : List Nat :=
  (List.range 10).map fun u =>
    let r0 := baseRows.getD u 0
    rep.foldl (fun acc ei =>
      let (a, b) := edgePairs.getD ei (0, 0)
      if u == a then acc &&& (1023 ^^^ (1 <<< b))
      else if u == b then acc &&& (1023 ^^^ (1 <<< a))
      else acc) r0

def checkC0Witness (rows : List Nat) (w : Bool × List Nat) : Bool :=
  let (is5, vs) := w
  vs.length == (if is5 then 5 else 4) &&
  vs.all (fun v => v < 10) &&
  vs.Nodup &&
  vs.all (fun u => vs.all fun v => u == v || (rows.getD u 0).testBit v) &&
  let common := (List.range 10).filter (fun c => vs.all fun u => (rows.getD u 0).testBit c)
  common.length ≥ (if is5 then 2 else 4)

def checkFinalLayer (baseRows : List Nat) (edgePairs : List (Nat × Nat))
    (finalLayer : List (List Nat)) (witnesses : List (Bool × List Nat)) (survIdx : List Nat) : Bool :=
  witnesses.length == finalLayer.length &&
  (List.range finalLayer.length).all fun j =>
    survIdx.contains j ||
      checkC0Witness (deleteEdgesRows baseRows edgePairs (finalLayer.getD j [])) (witnesses.getD j (false, []))

def sym2Perm (σ : Fin 10 ≃ Fin 10) : Sym2 (Fin 10) ≃ Sym2 (Fin 10) where
  toFun := Sym2.map σ
  invFun := Sym2.map σ.symm
  left_inv s := by obtain ⟨⟨x, y⟩, rfl⟩ := Quot.exists_rep s; change s(σ.symm (σ x), σ.symm (σ y)) = s(x, y); simp
  right_inv s := by obtain ⟨⟨x, y⟩, rfl⟩ := Quot.exists_rep s; change s(σ (σ.symm x), σ (σ.symm y)) = s(x, y); simp

@[simp] lemma sym2Perm_apply (σ : Fin 10 ≃ Fin 10) (s : Sym2 (Fin 10)) :
    sym2Perm σ s = Sym2.map σ s := rfl

@[simp] lemma sym2Perm_emb_apply (σ : Fin 10 ≃ Fin 10) (s : Sym2 (Fin 10)) :
    (sym2Perm σ).toEmbedding s = Sym2.map σ s := rfl

@[simp] lemma sym2Perm_refl :
    (sym2Perm (Equiv.refl (Fin 10))).toEmbedding = Function.Embedding.refl _ := by
  ext s; obtain ⟨⟨x, y⟩, rfl⟩ := Quot.exists_rep s; rfl

lemma sym2Perm_trans (σ₁ σ₂ : Fin 10 ≃ Fin 10) :
    (sym2Perm (σ₁.trans σ₂)).toEmbedding =
      (sym2Perm σ₁).toEmbedding.trans (sym2Perm σ₂).toEmbedding := by
  ext s; obtain ⟨⟨x, y⟩, rfl⟩ := Quot.exists_rep s; rfl

lemma applyGen_eq_map (B : SimpleGraph (Fin 10)) [DecidableRel B.Adj] (m : Nat)
    (edgePairs : List (Nat × Nat)) (swaps : List (Nat × Nat)) (genEperm : List (List Nat))
    (hsw : checkSwaps B m edgePairs swaps genEperm = true)
    (g : Nat) (xs : List Nat) (hxs : ∀ e ∈ xs, e < m) :
    (∀ e ∈ applyGen genEperm g xs, e < m) ∧
      ∃ φ : B ≃g B, repEdgeFinset edgePairs (applyGen genEperm g xs) =
        (repEdgeFinset edgePairs xs).map (sym2Perm φ.toEquiv).toEmbedding := by
  have hlen_eq : genEperm.length = swaps.length := by
    simp only [checkSwaps, Bool.and_eq_true, beq_iff_eq] at hsw; exact hsw.1
  by_cases hg : g < swaps.length
  · simp only [checkSwaps, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hsw
    have hspec := hsw.2 g hg
    rcases hspec with ⟨⟨_, hadj⟩, hact⟩
    let sp := swapPerm (swaps.getD g (0,0))
    let φ : B ≃g B := {
      toEquiv := sp
      map_rel_iff' := fun {u v} => by
        have hu : Fin.ofNat 10 u.val = u := Fin.ext (Nat.mod_eq_of_lt u.isLt)
        have hv : Fin.ofNat 10 v.val = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
        have h := hadj u.val u.isLt v.val v.isLt
        rwa [hu, hv] at h
    }
    have hg' : g < genEperm.length := hlen_eq ▸ hg
    refine ⟨?_, φ, ?_⟩
    · intro y hy; simp only [applyGen, if_pos hg', List.mem_map] at hy
      obtain ⟨e, he, rfl⟩ := hy; exact (hact e (hxs e he)).1
    · ext s
      simp only [repEdgeFinset, applyGen, if_pos hg', List.mem_toFinset, List.mem_map, mem_map,
        sym2Perm_emb_apply]
      constructor
      · rintro ⟨x, ⟨e, he, rfl⟩, rfl⟩
        exact ⟨mkEdge (edgePairs.getD e (0,0)), ⟨e, he, rfl⟩, (hact e (hxs e he)).2.symm⟩
      · rintro ⟨s0, ⟨e, he, rfl⟩, rfl⟩
        exact ⟨(genEperm.getD g []).getD e 0, ⟨e, he, rfl⟩, (hact e (hxs e he)).2⟩
  · have hg' : ¬ g < genEperm.length := hlen_eq ▸ hg
    refine ⟨?_, SimpleGraph.Iso.refl, ?_⟩
    · intro y hy; simp only [applyGen, if_neg hg'] at hy; exact hxs y hy
    · have hrefl : (SimpleGraph.Iso.refl : B ≃g B).toEquiv = Equiv.refl (Fin 10) := rfl
      rw [hrefl, sym2Perm_refl, Finset.map_refl]
      simp [applyGen, if_neg hg']

lemma applyWord_eq_map (B : SimpleGraph (Fin 10)) [DecidableRel B.Adj] (m : Nat)
    (edgePairs : List (Nat × Nat)) (swaps : List (Nat × Nat)) (genEperm : List (List Nat))
    (hsw : checkSwaps B m edgePairs swaps genEperm = true) :
    ∀ (word : Nat) (xs : List Nat), (∀ e ∈ xs, e < m) →
      (∀ e ∈ applyWord genEperm word xs, e < m) ∧
        ∃ φ : B ≃g B, repEdgeFinset edgePairs (applyWord genEperm word xs) =
          (repEdgeFinset edgePairs xs).map (sym2Perm φ.toEquiv).toEmbedding := by
  intro word
  induction word using Nat.strong_induction_on with
  | h word ih =>
    intro xs hxs
    by_cases hw : word == 0
    · rw [applyWord, dif_pos hw]
      refine ⟨hxs, SimpleGraph.Iso.refl, ?_⟩
      have hrefl : (SimpleGraph.Iso.refl : B ≃g B).toEquiv = Equiv.refl (Fin 10) := rfl
      rw [hrefl, sym2Perm_refl, Finset.map_refl]
    · have hne : word ≠ 0 := by simpa using hw
      have hlt : word / 16 < word := Nat.div_lt_self (Nat.pos_of_ne_zero hne) (by decide)
      obtain ⟨hxs1, φ1, hmap1⟩ := applyGen_eq_map B m edgePairs swaps genEperm hsw ((word % 16) - 1) xs hxs
      obtain ⟨hxs2, φ2, hmap2⟩ := ih (word / 16) hlt (applyGen genEperm ((word % 16) - 1) xs) hxs1
      rw [applyWord, dif_neg hw]
      refine ⟨hxs2, φ1.trans φ2, ?_⟩
      rw [hmap2, hmap1, Finset.map_map]
      have htr : (φ1.trans φ2).toEquiv = φ1.toEquiv.trans φ2.toEquiv := rfl
      rw [htr, sym2Perm_trans]

lemma repEdgeFinset_congr (edgePairs : List (Nat × Nat)) {xs ys : List Nat}
    (h : xs.toFinset = ys.toFinset) :
    repEdgeFinset edgePairs xs = repEdgeFinset edgePairs ys := by
  ext s; simp only [repEdgeFinset, List.mem_toFinset, List.mem_map]
  constructor <;> rintro ⟨e, he, rfl⟩
  · exact ⟨e, List.mem_toFinset.mp (h ▸ List.mem_toFinset.mpr he), rfl⟩
  · exact ⟨e, List.mem_toFinset.mp (h.symm ▸ List.mem_toFinset.mpr he), rfl⟩

lemma baseEdges_eq (B : SimpleGraph (Fin 10)) [DecidableRel B.Adj] (m : Nat) (edgePairs : List (Nat × Nat))
    (hb : checkBaseEdges B m edgePairs = true) :
    (∀ i < m, mkEdge (edgePairs.getD i (0,0)) ∈ B.edgeFinset) ∧
    (∀ i < m, ∀ j < m, mkEdge (edgePairs.getD i (0,0)) = mkEdge (edgePairs.getD j (0,0)) → i = j) ∧
    (∀ s ∈ B.edgeFinset, ∃ i < m, mkEdge (edgePairs.getD i (0,0)) = s) := by
  simp only [checkBaseEdges, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq] at hb
  rcases hb with ⟨⟨⟨_, hinj⟩, hmem⟩, hcard⟩
  refine ⟨fun i hi => hmem i hi, fun i hi j hj heq => ?_, ?_⟩
  · by_contra hne; exact (hinj i hi j hj).resolve_left hne heq
  · let f : Fin m → Sym2 (Fin 10) := fun i => mkEdge (edgePairs.getD i.val (0,0))
    have hfinj : Function.Injective f := by
      intro a b hab; by_contra hne
      exact (hinj a.val a.isLt b.val b.isLt).resolve_left (fun h => hne (Fin.ext h)) hab
    have himg : Finset.univ.image f ⊆ B.edgeFinset := by
      intro s hs; obtain ⟨i, _, rfl⟩ := mem_image.mp hs; exact hmem i.val i.isLt
    have heq_set : Finset.univ.image f = B.edgeFinset :=
      eq_of_subset_of_card_le himg (by rw [card_image_of_injective _ hfinj, card_fin, hcard])
    intro s hs; rw [← heq_set] at hs; obtain ⟨i, _, rfl⟩ := mem_image.mp hs; exact ⟨i.val, i.isLt, rfl⟩

lemma orbitCover_complete (B : SimpleGraph (Fin 10)) [DecidableRel B.Adj] (m depth : Nat)
    (edgePairs : List (Nat × Nat)) (swaps : List (Nat × Nat)) (genEperm : List (List Nat))
    (layers routes : List (List (List Nat)))
    (hb : checkBaseEdges B m edgePairs = true)
    (hsw : checkSwaps B m edgePairs swaps genEperm = true)
    (hcov : checkOrbitCover m depth genEperm layers routes = true) :
    ∀ k ≤ depth, ∀ D : Finset (Sym2 (Fin 10)), D ⊆ B.edgeFinset → D.card = k →
      ∃ j < (layers.getD k []).length, ∃ φ : B ≃g B,
        D.map (sym2Perm φ.toEquiv).toEmbedding = repEdgeFinset edgePairs ((layers.getD k []).getD j []) := by
  obtain ⟨hmem, hinj, hsurj⟩ := baseEdges_eq B m edgePairs hb
  have hcov' := hcov
  simp only [checkOrbitCover, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hcov'
  have h0 : layers.getD 0 [] = [[]] := hcov'.1.1
  have hlt_all : ∀ k, k < layers.length → ∀ rep ∈ layers.getD k [], ∀ e ∈ rep, e < m := by
    intro k hk rep hrep e he
    have hk' := hcov'.1.2 (layers.getD k []) (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem hk)
    exact of_decide_eq_true (hk' rep hrep e he)
  have hstep : ∀ k < depth, ∀ r < (layers.getD k []).length,
      checkParent m genEperm layers routes k r = true := hcov'.2
  intro k hk
  induction k with
  | zero =>
    intro D _ hcard; have hDe : D = ∅ := card_eq_zero.mp hcard; subst hDe
    refine ⟨0, ?_, SimpleGraph.Iso.refl, ?_⟩
    · rw [h0]; decide
    · rw [h0]; simp [repEdgeFinset]
  | succ k ih =>
    intro D hDB hcard
    have hne : D.Nonempty := card_pos.mp (by omega)
    obtain ⟨s, hsD⟩ := hne
    let D' := D.erase s
    have hD'B : D' ⊆ B.edgeFinset := Subset.trans (erase_subset s D) hDB
    have hD'card : D'.card = k := by rw [card_erase_of_mem hsD, hcard]; omega
    obtain ⟨r, hr, φ1, hmap1⟩ := ih (Nat.le_of_succ_le hk) D' hD'B hD'card
    let s1 := sym2Perm φ1.toEquiv s
    have hs1_in_B : s1 ∈ B.edgeFinset := by
      have hsB : s ∈ B.edgeFinset := hDB hsD
      rw [mem_edgeFinset] at hsB ⊢
      obtain ⟨⟨u, v⟩, huv⟩ := Quot.exists_rep s; subst huv; exact φ1.map_rel_iff.mpr hsB
    obtain ⟨e, he, hes⟩ := hsurj s1 hs1_in_B
    let rep := (layers.getD k []).getD r []
    have hs1_not_in : s1 ∉ repEdgeFinset edgePairs rep := by
      rw [← hmap1]; intro hmem1; obtain ⟨s0, hs0, heqs⟩ := mem_map.mp hmem1
      exact (mem_erase.mp hs0).1 ((sym2Perm φ1.toEquiv).injective heqs)
    have he_not_in : e ∉ rep := by
      intro hmem_rep; apply hs1_not_in
      simp only [repEdgeFinset, List.mem_toFinset, List.mem_map]; exact ⟨e, hmem_rep, hes⟩
    have hpar := hstep k hk r hr
    simp only [checkParent, List.all_eq_true, List.mem_range] at hpar
    have hpar_e := hpar e he
    rw [if_neg (by rw [List.contains_iff_mem]; exact he_not_in)] at hpar_e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpar_e
    let code := ((routes.getD k []).getD r []).getD e 0
    let j := code % 256
    let word := code / 256
    have hj_lt : j < (layers.getD (k + 1) []).length := hpar_e.1
    have hsame := mem_toFinset_of_sameSet hpar_e.2
    have hrep_lt : ∀ x ∈ e :: rep, x < m := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxrep
      · exact he
      · by_cases hk_len : k < layers.length
        · apply hlt_all k hk_len rep _ x hxrep
          dsimp only [rep]
          rw [@List.getD_eq_getElem?_getD _ (layers.getD k []) r [], List.getElem?_eq_getElem hr]
          exact List.getElem_mem hr
        · have : layers.getD k [] = [] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hk_len)]; rfl
          rw [this] at hr; simp at hr
    obtain ⟨_, φ2, hmap2⟩ := applyWord_eq_map B m edgePairs swaps genEperm hsw word (e :: rep) hrep_lt
    refine ⟨j, hj_lt, φ1.trans φ2, ?_⟩
    have hD_eq : D = insert s D' := (insert_erase hsD).symm
    rw [hD_eq, Finset.map_insert]
    have hmap_comp : (insert s D').map (sym2Perm (φ1.trans φ2).toEquiv).toEmbedding =
        ((insert s D').map (sym2Perm φ1.toEquiv).toEmbedding).map (sym2Perm φ2.toEquiv).toEmbedding := by
      have htr : (φ1.trans φ2).toEquiv = φ1.toEquiv.trans φ2.toEquiv := rfl
      rw [Finset.map_map, htr, sym2Perm_trans]
    rw [← Finset.map_insert, hmap_comp, Finset.map_insert, hmap1]
    have hins : insert s1 (repEdgeFinset edgePairs rep) = repEdgeFinset edgePairs (e :: rep) := by
      ext z; simp only [mem_insert, repEdgeFinset, List.mem_toFinset, List.mem_map, List.mem_cons]
      constructor
      · rintro (rfl | ⟨x, hx, rfl⟩)
        · exact ⟨e, Or.inl rfl, hes⟩
        · exact ⟨x, Or.inr hx, rfl⟩
      · rintro ⟨x, rfl | hx, rfl⟩
        · exact Or.inl hes
        · exact Or.inr ⟨x, hx, rfl⟩
    have hs1_eq : (sym2Perm φ1.toEquiv).toEmbedding s = s1 := rfl
    rw [hs1_eq, hins, ← hmap2]
    exact repEdgeFinset_congr edgePairs hsame

lemma deleteEdges_of_le (B H : SimpleGraph (Fin 10)) [DecidableRel B.Adj] [DecidableRel H.Adj]
    (hHB : H ≤ B) :
    H = B.deleteEdges (B.edgeFinset \ H.edgeFinset : Finset (Sym2 (Fin 10))) := by
  ext u v; simp only [deleteEdges_adj, mem_coe, mem_sdiff, mem_edgeFinset]
  constructor
  · intro huv; exact ⟨hHB huv, fun h => h.2 huv⟩
  · rintro ⟨hB, hn⟩; by_contra hH; exact hn ⟨hB, hH⟩

def deleteEdges_iso_of_perm (B : SimpleGraph (Fin 10)) (D D' : Set (Sym2 (Fin 10)))
    (φ : B ≃g B) (hD : D' = (sym2Perm φ.toEquiv) '' D) :
    (B.deleteEdges D) ≃g (B.deleteEdges D') where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro u v
    simp only [deleteEdges_adj, RelIso.coe_fn_toEquiv, φ.map_rel_iff, hD, Set.mem_image,
      sym2Perm_apply]
    constructor
    · rintro ⟨hB, hn⟩; refine ⟨hB, ?_⟩; intro hmem; exact hn ⟨s(u, v), hmem, rfl⟩
    · rintro ⟨hB, hn⟩; refine ⟨hB, ?_⟩; rintro ⟨s, hs, hs_eq⟩; apply hn
      have : s = s(u, v) := (sym2Perm φ.toEquiv).injective hs_eq
      rwa [← this]

lemma deleteEdgesRows_eq (B : SimpleGraph (Fin 10)) [DecidableRel B.Adj]
    (baseRows : List Nat) (edgePairs : List (Nat × Nat))
    (hB : ∀ u v : Fin 10, B.Adj u v ↔ (baseRows.getD u.val 0).testBit v.val = true)
    (hep : ∀ e ∈ edgePairs, e.1 < 10 ∧ e.2 < 10 ∧ e.1 ≠ e.2)
    (rep : List Nat) (hrep : ∀ e ∈ rep, e < edgePairs.length) :
    ∀ u v : Fin 10,
      (B.deleteEdges (repEdgeFinset edgePairs rep)).Adj u v ↔
        ((deleteEdgesRows baseRows edgePairs rep).getD u.val 0).testBit v.val = true := by
  intro u v
  have hfold : ∀ (l : List Nat), (∀ ei ∈ l, ei < edgePairs.length) → ∀ (init : Nat),
      (l.foldl (fun acc ei =>
        let (a, b) := edgePairs.getD ei (0, 0)
        if u.val == a then acc &&& (1023 ^^^ (1 <<< b))
        else if u.val == b then acc &&& (1023 ^^^ (1 <<< a))
        else acc) init).testBit v.val =
        (init.testBit v.val && l.all fun ei => decide (s(u, v) ≠ mkEdge (edgePairs.getD ei (0,0)))) := by
    intro l
    induction l with
    | nil => intro _ init; simp
    | cons ei ls ih =>
      intro hl init
      have hei := hl ei List.mem_cons_self
      have hls : ∀ x ∈ ls, x < edgePairs.length := fun x hx => hl x (List.mem_cons_of_mem _ hx)
      have hget : edgePairs.getD ei (0,0) = edgePairs[ei] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hei]
      have hep_ei := hget ▸ hep _ (List.getElem_mem hei)
      rcases hpair : edgePairs.getD ei (0, 0) with ⟨a, b⟩
      rw [hpair] at hep_ei
      have ha : a < 10 := hep_ei.1
      have hb : b < 10 := hep_ei.2.1
      have hab : a ≠ b := hep_ei.2.2
      have hstep :
          (match edgePairs.getD ei (0, 0) with
            | (a, b) =>
              if u.val == a then init &&& (1023 ^^^ (1 <<< b))
              else if u.val == b then init &&& (1023 ^^^ (1 <<< a))
              else init).testBit v.val =
            (init.testBit v.val && decide (s(u, v) ≠ mkEdge (edgePairs.getD ei (0, 0)))) := by
        rw [hpair]; dsimp only
        have hpow : ∀ b < 10, ∀ k < 10, ((1023 ^^^ (1 <<< b))).testBit k = decide (k ≠ b) := by decide
        by_cases hua : u.val = a
        · rw [if_pos (beq_iff_eq.mpr hua)]
          rw [Nat.testBit_and, hpow b hb v.val v.isLt]; congr 1
          simp only [ne_eq, mkEdge, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
            Sym2.eq_iff, Fin.ext_iff, hua, hab, true_and, false_and, or_false]
        · rw [if_neg (by simpa [beq_iff_eq] using hua)]
          by_cases hub : u.val = b
          · rw [if_pos (beq_iff_eq.mpr hub)]
            rw [Nat.testBit_and, hpow a ha v.val v.isLt]; congr 1
            simp only [ne_eq, mkEdge, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
              Sym2.eq_iff, Fin.ext_iff, hub, hab.symm, true_and, false_and, false_or]
          · rw [if_neg (by simpa [beq_iff_eq] using hub)]
            have hne_mk : decide (s(u, v) ≠ mkEdge (a, b)) = true := by
              simp only [decide_eq_true_eq, ne_eq, mkEdge, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
                Sym2.eq_iff, Fin.ext_iff, hua, hub, false_and, or_self, not_false_eq_true]
            rw [hne_mk, Bool.and_true]
      simp only [List.foldl_cons, ih hls, List.all_cons, hstep, Bool.and_assoc]
  have hrow : (deleteEdgesRows baseRows edgePairs rep).getD u.val 0 =
      rep.foldl (fun acc ei =>
        let (a, b) := edgePairs.getD ei (0, 0)
        if u.val == a then acc &&& (1023 ^^^ (1 <<< b))
        else if u.val == b then acc &&& (1023 ^^^ (1 <<< a))
        else acc) (baseRows.getD u.val 0) := by
    simp [deleteEdgesRows, List.getD_eq_getElem?_getD, u.isLt]
  rw [hrow, hfold rep hrep (baseRows.getD u.val 0), deleteEdges_adj, hB u v]
  simp only [repEdgeFinset, mem_coe, List.mem_toFinset, List.mem_map, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨h1, fun ei hei heq => h2 ⟨ei, hei, heq.symm⟩⟩
  · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rintro ⟨ei, hei, heq⟩; exact h2 ei hei heq.symm

lemma checkC0Witness_sound (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj]
    (rows : List Nat) (hrows : ∀ u v : Fin 10, G.Adj u v ↔ (rows.getD u.val 0).testBit v.val = true)
    (w : Bool × List Nat) (hw : checkC0Witness rows w = true) :
    ¬ (G ⊑ C0ᶜ) := by
  rcases w with ⟨is5, vs⟩
  simp only [checkC0Witness, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, ge_iff_le] at hw
  rcases hw with ⟨⟨⟨⟨hlen, hlt⟩, hnd⟩, hadj⟩, hcommon⟩
  let s : Finset (Fin 10) := Finset.univ.filter (fun x : Fin 10 => vs.contains x.val)
  have hs_iff : ∀ x : Fin 10, x ∈ s ↔ x.val ∈ vs := fun x => by simp [s]
  have hs_card : s.card = vs.length := by
    let f : Fin vs.length → Fin 10 := fun i => ⟨vs.get i, hlt _ (List.get_mem _ i)⟩
    have hfinj : Function.Injective f := fun a b hab =>
      List.nodup_iff_injective_get.mp hnd (congrArg Fin.val hab)
    have himg : Finset.univ.image f = s := by
      ext x; simp only [mem_image, mem_univ, true_and, hs_iff]
      constructor
      · rintro ⟨i, rfl⟩; exact List.get_mem _ i
      · intro hx; obtain ⟨i, hi⟩ := List.mem_iff_get.mp hx; exact ⟨i, Fin.ext hi⟩
    rw [← himg, card_image_of_injective _ hfinj, card_fin]
  have hcl : G.IsNClique (if is5 then 5 else 4) s := by
    refine ⟨?_, hs_card.trans hlen⟩
    intro u hu v hv hne; rw [mem_coe, hs_iff] at hu hv
    exact (hrows u v).mpr ((hadj u.val hu v.val hv).resolve_left (fun h => hne (Fin.ext h)))
  let cset : Finset (Fin 10) := Finset.univ.filter (fun c : Fin 10 => vs.all fun u => (rows.getD u 0).testBit c.val)
  have hcset_sub : cset ⊆ CommonObstruction.commonSet G univ s := by
    intro c hc; simp only [cset, mem_filter, mem_univ, true_and, List.all_eq_true] at hc
    simp only [CommonObstruction.commonSet, mem_filter, mem_univ, true_and]
    intro u hu; rw [hs_iff] at hu; exact (hrows u c).mpr (hc u.val hu)
  have hcset_card : ((List.range 10).filter (fun c => vs.all fun u => (rows.getD u 0).testBit c)).length ≤ cset.card := by
    have hndc : ((List.range 10).filter (fun c => vs.all fun u => (rows.getD u 0).testBit c)).Nodup :=
      List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hndc]
    refine card_le_card_of_injOn (fun n => ⟨n % 10, Nat.mod_lt _ (by decide)⟩) ?_ ?_
    · intro n hn
      rw [mem_coe, List.mem_toFinset, List.mem_filter, List.mem_range] at hn
      rw [mem_coe, mem_filter]; refine ⟨mem_univ _, ?_⟩
      simpa [Nat.mod_eq_of_lt hn.1] using hn.2
    · intro a ha b hb heq
      rw [mem_coe, List.mem_toFinset, List.mem_filter, List.mem_range] at ha hb
      have hval : a % 10 = b % 10 := congrArg Fin.val heq
      rwa [Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at hval
  have hlarge : (if is5 then 1 else 3) < (CommonObstruction.commonSet G univ s).card := by
    have hle := hcset_card.trans (card_le_card hcset_sub)
    cases is5
    · rw [if_neg Bool.false_ne_true] at hcommon ⊢; omega
    · rw [if_pos rfl] at hcommon ⊢; omega
  cases is5
  · exact CommonObstruction.no_embedding_common G C0ᶜ 4 3 H0_bound4 hcl hlarge
  · exact CommonObstruction.no_embedding_common G C0ᶜ 5 1 H0_bound5 hcl hlarge

lemma orbit_reduction (B : SimpleGraph (Fin 10)) [DecidableRel B.Adj] (m depth : Nat)
    (baseRows : List Nat) (edgePairs : List (Nat × Nat)) (swaps : List (Nat × Nat))
    (genEperm : List (List Nat)) (layers routes : List (List (List Nat)))
    (witnesses : List (Bool × List Nat)) (survIdx : List Nat)
    (hB : ∀ u v : Fin 10, B.Adj u v ↔ (baseRows.getD u.val 0).testBit v.val = true)
    (hep : ∀ e ∈ edgePairs, e.1 < 10 ∧ e.2 < 10 ∧ e.1 ≠ e.2)
    (hb : checkBaseEdges B m edgePairs = true)
    (hsw : checkSwaps B m edgePairs swaps genEperm = true)
    (hcov : checkOrbitCover m depth genEperm layers routes = true)
    (hfin : checkFinalLayer baseRows edgePairs (layers.getD depth []) witnesses survIdx = true)
    (hm34 : m - 34 = depth)
    (H : SimpleGraph (Fin 10))
    (hHB : H ≤ B) (hncard : H.edgeSet.ncard = 34) (hC0 : H ⊑ C0ᶜ) :
    ∃ j ∈ survIdx, Nonempty (H ≃g B.deleteEdges (repEdgeFinset edgePairs ((layers.getD depth []).getD j []))) := by
  classical
  have hcard : H.edgeFinset.card = 34 := by rw [← edgeNumber]; exact hncard
  let D := B.edgeFinset \ H.edgeFinset
  have hDB : D ⊆ B.edgeFinset := sdiff_subset
  have hHB_edge : H.edgeFinset ⊆ B.edgeFinset := edgeFinset_mono hHB
  have hBcard : B.edgeFinset.card = m := by
    have := hb; simp only [checkBaseEdges, Bool.and_eq_true, beq_iff_eq] at this; exact this.2
  have hDcard : D.card = depth := by
    rw [card_sdiff_of_subset hHB_edge, hBcard, hcard, hm34]
  obtain ⟨j, hj_lt, φ, hD_eq⟩ := orbitCover_complete B m depth edgePairs swaps genEperm layers routes hb hsw hcov depth le_rfl D hDB hDcard
  let rep := (layers.getD depth []).getD j []
  have hH_eq : H = B.deleteEdges (D : Set (Sym2 (Fin 10))) := deleteEdges_of_le B H hHB
  have hiso : H ≃g B.deleteEdges (repEdgeFinset edgePairs rep) := by
    rw [hH_eq]
    exact deleteEdges_iso_of_perm B _ _ φ (by rw [← hD_eq, coe_map]; rfl)
  have hH_rows : ∀ u v : Fin 10, (B.deleteEdges (repEdgeFinset edgePairs rep)).Adj u v ↔
      ((deleteEdgesRows baseRows edgePairs rep).getD u.val 0).testBit v.val = true := by
    apply deleteEdgesRows_eq B baseRows edgePairs hB hep rep
    have hcov' := hcov
    simp only [checkOrbitCover, Bool.and_eq_true] at hcov'
    by_cases hd_len : depth < layers.length
    · have hk' := List.all_eq_true.mp hcov'.1.2 (layers.getD depth []) (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd_len]; exact List.getElem_mem hd_len)
      have hrep_mem : rep ∈ layers.getD depth [] := by
        dsimp only [rep]
        simp only [List.getD_eq_getElem?_getD] at hj_lt ⊢
        rw [List.getElem?_eq_getElem hj_lt]
        exact List.getElem_mem hj_lt
      intro e he
      have hm_eq : m = edgePairs.length := by
        simp only [checkBaseEdges, Bool.and_eq_true, beq_iff_eq] at hb; exact hb.1.1.1.symm
      exact hm_eq ▸ of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hk' rep hrep_mem) e he)
    · have : layers.getD depth [] = [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hd_len)]; rfl
      rw [this] at hj_lt; simp at hj_lt
  simp only [checkFinalLayer, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    List.contains_iff_mem] at hfin
  rcases hfin.2 j hj_lt with hsurv | hwit
  · exact ⟨j, hsurv, ⟨hiso⟩⟩
  · exfalso
    have hrepC0 : (B.deleteEdges (repEdgeFinset edgePairs rep)) ⊑ C0ᶜ := by
      obtain ⟨eC0⟩ := hC0
      exact ⟨{ toHom := eC0.toHom.comp hiso.symm.toHom
               injective' := eC0.injective.comp hiso.symm.injective }⟩
    exact checkC0Witness_sound _ _ hH_rows _ hwit hrepC0

end OrbitCover


/- Seeded EmbeddingDFS (adapted from R3.H2.R1.H3.R1.H4) -/

namespace EmbeddingDFS

def withNat {α : Sort*} (n : Nat) (k : Nat → α) : α :=
  match n with | 0 => k 0 | d + 1 => k (d + 1)

theorem withNat_eq {α : Sort*} (n : Nat) (k : Nat → α) : withNat n k = k n := by
  cases n <;> rfl

def withDomains {α : Sort*} : List (Nat × Nat) → (List (Nat × Nat) → α) → α
  | [], k => k []
  | (v, d) :: rest, k => withNat d (fun d => withDomains rest (fun rest => k ((v, d) :: rest)))

theorem withDomains_eq {α : Sort*} (todo : List (Nat × Nat))
    (k : List (Nat × Nat) → α) : withDomains todo k = k todo := by
  induction todo generalizing k with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨v, d⟩; simp only [withDomains, withNat_eq, ih]

def available (m w : ℕ) : ℕ := (2^m - 1) ^^^ 2^w

theorem available_testBit (m w x : ℕ) (hx : x < m) (hne : x ≠ w) :
    (available m w).testBit x = true := by
  simp [available, Nat.testBit_xor, hx, Ne.symm hne]

def propagate (source target : ℕ → ℕ) (m v w : ℕ)
    (todo : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let av := available m w
  let tgt := target w
  let src := source v
  todo.map fun (u, dom) =>
    (u, (if src.testBit u then dom &&& tgt else dom) &&& av)

def unionMask : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, dom) :: rest => dom ||| unionMask rest

theorem unionMask_bit_of_mem (todo : List (ℕ × ℕ)) (v dom x : ℕ)
    (hmem : (v, dom) ∈ todo) (hbit : dom.testBit x = true) :
    (unionMask todo).testBit x = true := by
  induction todo with
  | nil => simp at hmem
  | cons pair rest ih =>
    rcases pair with ⟨u, d⟩
    rcases List.mem_cons.mp hmem with h | h
    · cases h; simp [unionMask, Nat.testBit_or, hbit]
    · simp [unionMask, Nat.testBit_or, ih h]

def capacity (m : ℕ) (todo : List (ℕ × ℕ)) : ℕ :=
  withNat (unionMask todo) (fun mask => ((List.range m).filter mask.testBit).length)

def feasible (m : ℕ) (todo : List (ℕ × ℕ)) : Bool :=
  (todo.all fun p => decide (p.2 ≠ 0)) && decide (todo.length ≤ capacity m todo)

theorem feasible_of_embedding (m : ℕ) (valid : ℕ → Prop) (f : ℕ → ℕ)
    (hinj : ∀ u, valid u → ∀ v, valid v → u ≠ v → f u ≠ f v)
    (todo : List (ℕ × ℕ)) (hn : (todo.map Prod.fst).Nodup)
    (hv : ∀ v dom, (v, dom) ∈ todo → valid v)
    (hd : ∀ v dom, (v, dom) ∈ todo → f v < m ∧ dom.testBit (f v) = true) :
    feasible m todo = true := by
  have hvalid : ∀ v ∈ todo.map Prod.fst, valid v := by
    intro v hmem; obtain ⟨⟨u, dom⟩, hu, heq⟩ := List.mem_map.mp hmem; cases heq; exact hv u dom hu
  have himage : ((todo.map Prod.fst).map f).Nodup := by
    apply List.Nodup.map_on _ hn; intro u hu v hv' heq; by_contra hne
    exact hinj u (hvalid u hu) v (hvalid v hv') hne heq
  have hsub : ((todo.map Prod.fst).map f) ⊆ (List.range m).filter (unionMask todo).testBit := by
    intro x hx; obtain ⟨v, hvkey, rfl⟩ := List.mem_map.mp hx
    obtain ⟨⟨u, dom⟩, hu, heq⟩ := List.mem_map.mp hvkey; cases heq
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (hd u dom hu).1,
      unionMask_bit_of_mem todo u dom (f u) hu (hd u dom hu).2⟩
  unfold feasible; apply Bool.and_eq_true_iff.mpr; constructor
  · simp only [List.all_eq_true, decide_eq_true_eq]
    rintro ⟨v, dom⟩ hmem hz; have hbit := (hd v dom hmem).2
    change dom = 0 at hz; rw [hz] at hbit; simp at hbit
  · apply decide_eq_true_eq.mpr
    simpa only [List.length_map, capacity, withNat_eq] using himage.length_le_of_subset hsub

def bitSearch (source target : ℕ → ℕ) (m : ℕ) :
    ℕ → List (ℕ × ℕ) → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | fuel + 1, (v, dom) :: rest =>
    if feasible m ((v, dom) :: rest) then
      (List.range m).any fun w => dom.testBit w &&
        withDomains (propagate source target m v w rest) (fun child =>
          feasible m (child.filter fun pair => (source v).testBit pair.1) &&
          bitSearch source target m fuel child)
    else false

@[simp] theorem propagate_keys (source target : ℕ → ℕ) (m v w : ℕ)
    (todo : List (ℕ × ℕ)) :
    (propagate source target m v w todo).map Prod.fst = todo.map Prod.fst := by
  simp [propagate, List.map_map]

theorem bitSearch_complete (source target : ℕ → ℕ) (m : ℕ)
    (valid : ℕ → Prop) (f : ℕ → ℕ)
    (hinj : ∀ u, valid u → ∀ v, valid v → u ≠ v → f u ≠ f v)
    (hadj : ∀ u, valid u → ∀ v, valid v →
      (source u).testBit v = true → (target (f u)).testBit (f v) = true)
    (fuel : ℕ) (todo : List (ℕ × ℕ))
    (hn : (todo.map Prod.fst).Nodup)
    (hv : ∀ v dom, (v, dom) ∈ todo → valid v)
    (hd : ∀ v dom, (v, dom) ∈ todo → f v < m ∧ dom.testBit (f v) = true) :
    bitSearch source target m fuel todo = true := by
  induction fuel generalizing todo with
  | zero => rfl
  | succ fuel ih =>
    cases todo with
    | nil => rfl
    | cons pair rest =>
      rcases pair with ⟨v, dom⟩
      have hhead : (v, dom) ∈ (v, dom) :: rest := by simp
      have hdom := hd v dom hhead
      have hfeasible := feasible_of_embedding m valid f hinj ((v, dom) :: rest) hn hv hd
      let child := propagate source target m v (f v) rest
      have hnc : (child.map Prod.fst).Nodup := by simpa [child] using hn.tail
      have hvc : ∀ u d, (u, d) ∈ child → valid u := by
        intro u d hu; obtain ⟨⟨x, dx⟩, hx, hpair⟩ := List.mem_map.mp hu; cases hpair; exact hv u dx (by simp [hx])
      have hdc : ∀ u d, (u, d) ∈ child → f u < m ∧ d.testBit (f u) = true := by
        intro u d hu; obtain ⟨⟨x, dx⟩, hx, hpair⟩ := List.mem_map.mp hu; cases hpair
        have hxall : (u, dx) ∈ (v, dom) :: rest := by simp [hx]
        have hdx := hd u dx hxall
        have hxne : u ≠ v := by
          intro h; subst u; exact (List.nodup_cons.mp hn).1 (List.mem_map.mpr ⟨(v, dx), hx, rfl⟩)
        have hfn := hinj u (hv u dx hxall) v (hv v dom hhead) hxne
        refine ⟨hdx.1, ?_⟩
        rw [Nat.testBit_and, available_testBit m (f v) (f u) hdx.1 hfn]; simp only [Bool.and_true]
        split
        · rename_i hsource
          rw [Nat.testBit_and, hdx.2, hadj v (hv v dom hhead) u (hv u dx hxall) hsource]; rfl
        · exact hdx.2
      have hneighbor : feasible m (child.filter fun pair => (source v).testBit pair.1) = true := by
        apply feasible_of_embedding m valid f hinj
        · exact hnc.sublist (List.filter_sublist.map Prod.fst)
        · intro u d hmem; exact hvc u d (List.mem_of_mem_filter hmem)
        · intro u d hmem; exact hdc u d (List.mem_of_mem_filter hmem)
      rw [bitSearch, if_pos hfeasible, List.any_eq_true]
      refine ⟨f v, List.mem_range.mpr hdom.1, Bool.and_eq_true_iff.mpr ⟨hdom.2, ?_⟩⟩
      rw [withDomains_eq]
      exact Bool.and_eq_true_iff.mpr ⟨hneighbor, ih child hnc hvc hdc⟩

def extendMap {n m : ℕ} (f : Fin n ↪ Fin m) (v : ℕ) : ℕ :=
  if h : v < n then (f ⟨v, h⟩).val else 0

theorem bitSearch_seeded_false_no_embedding
    (G : SimpleGraph (Fin 10)) (H : SimpleGraph (Fin 19))
    (source target : ℕ → ℕ)
    (hg : ∀ u v : Fin 10, G.Adj u v ↔ (source u.val).testBit v.val = true)
    (hh : ∀ u v : Fin 19, H.Adj u v ↔ (target u.val).testBit v.val = true)
    (todo : List (ℕ × ℕ)) (hn : (todo.map Prod.fst).Nodup)
    (hv : ∀ p ∈ todo, p.1 < 10)
    (hfalse : bitSearch source target 19 10 todo = false)
    (f : Fin 10 ↪ Fin 19) (hadj : ∀ u v, G.Adj u v → H.Adj (f u) (f v))
    (hseed : ∀ p ∈ todo, p.2.testBit (extendMap f p.1) = true) : False := by
  have hi : ∀ u, u < 10 → ∀ v, v < 10 → u ≠ v → extendMap f u ≠ extendMap f v := by
    intro u hu v hv hne heq; simp only [extendMap, dif_pos hu, dif_pos hv] at heq
    exact hne (congrArg Fin.val (f.injective (Fin.ext heq)))
  have hadj' : ∀ u, u < 10 → ∀ v, v < 10 →
      (source u).testBit v = true → (target (extendMap f u)).testBit (extendMap f v) = true := by
    intro u hu v hv hbit; simp only [extendMap, dif_pos hu, dif_pos hv]
    exact (hh _ _).mp (hadj _ _ ((hg ⟨u, hu⟩ ⟨v, hv⟩).mpr hbit))
  have htrue := bitSearch_complete source target 19 (fun v => v < 10) (extendMap f)
    hi hadj' 10 todo hn (fun v dom hmem => hv (v, dom) hmem)
    (fun v dom hmem => ⟨by
      have hv10 := hv (v, dom) hmem
      simp [extendMap, dif_pos hv10], hseed (v, dom) hmem⟩)
  rw [hfalse] at htrue; contradiction

end EmbeddingDFS

namespace B1_orbit
def m : Nat := 37
def depth : Nat := 3
def edgePairs : List (Nat × Nat) := [(0,1),(0,6),(0,7),(0,8),(0,9),(1,6),(1,7),(1,8),(1,9),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(4,5),(4,6),(4,7),(4,8),(4,9),(5,6),(5,7),(5,8),(5,9),(6,7),(6,8),(6,9),(7,8),(7,9),(8,9)]
def swaps : List (Nat × Nat) := [(0,1),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5),(6,7),(6,8),(6,9),(7,8),(7,9),(8,9)]
def genEperm : List (List Nat) := [[0,5,6,7,8,1,2,3,4,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36],[0,1,2,3,4,5,6,7,8,9,16,17,18,19,20,21,10,11,12,13,14,15,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36],[0,1,2,3,4,5,6,7,8,16,10,22,23,24,25,26,9,17,18,19,20,21,11,12,13,14,15,27,28,29,30,31,32,33,34,35,36],[0,1,2,3,4,5,6,7,8,17,22,11,27,28,29,30,16,9,18,19,20,21,10,23,24,25,26,12,13,14,15,31,32,33,34,35,36],[0,1,2,3,4,5,6,7,8,10,9,11,12,13,14,15,16,22,23,24,25,26,17,18,19,20,21,27,28,29,30,31,32,33,34,35,36],[0,1,2,3,4,5,6,7,8,11,10,9,12,13,14,15,22,17,27,28,29,30,16,23,24,25,26,18,19,20,21,31,32,33,34,35,36],[0,1,2,3,4,5,6,7,8,9,11,10,12,13,14,15,17,16,18,19,20,21,22,27,28,29,30,23,24,25,26,31,32,33,34,35,36],[0,2,1,3,4,6,5,7,8,9,10,11,13,12,14,15,16,17,19,18,20,21,22,24,23,25,26,28,27,29,30,31,34,35,32,33,36],[0,3,2,1,4,7,6,5,8,9,10,11,14,13,12,15,16,17,20,19,18,21,22,25,24,23,26,29,28,27,30,34,32,36,31,35,33],[0,4,2,3,1,8,6,7,5,9,10,11,15,13,14,12,16,17,21,19,20,18,22,26,24,25,23,30,28,29,27,35,36,33,34,31,32],[0,1,3,2,4,5,7,6,8,9,10,11,12,14,13,15,16,17,18,20,19,21,22,23,25,24,26,27,29,28,30,32,31,33,34,36,35],[0,1,4,3,2,5,8,7,6,9,10,11,12,15,14,13,16,17,18,21,20,19,22,23,26,25,24,27,30,29,28,33,32,31,36,35,34],[0,1,2,4,3,5,6,8,7,9,10,11,12,13,15,14,16,17,18,19,21,20,22,23,24,26,25,27,28,30,29,31,33,32,35,34,36]]
def layers : List (List (List Nat)) := [[[]],[[0],[1],[9],[12],[31]],[[0,1],[0,9],[0,12],[0,31],[1,2],[1,5],[1,6],[1,9],[1,12],[1,13],[1,31],[1,34],[9,10],[9,12],[9,22],[9,23],[9,31],[12,13],[12,18],[12,19],[12,31],[12,34],[31,32],[31,36]],[[0,1,2],[0,1,5],[0,1,6],[0,1,9],[0,1,12],[0,1,13],[0,1,31],[0,1,34],[0,9,10],[0,9,12],[0,9,22],[0,9,23],[0,9,31],[0,12,13],[0,12,18],[0,12,19],[0,12,31],[0,12,34],[0,31,32],[0,31,36],[1,2,3],[1,2,5],[1,2,7],[1,2,9],[1,2,12],[1,2,14],[1,2,31],[1,2,32],[1,2,36],[1,5,9],[1,5,12],[1,5,13],[1,5,31],[1,5,34],[1,6,9],[1,6,12],[1,6,14],[1,6,31],[1,6,32],[1,6,36],[1,9,10],[1,9,12],[1,9,13],[1,9,22],[1,9,23],[1,9,24],[1,9,31],[1,9,34],[1,12,13],[1,12,18],[1,12,19],[1,12,31],[1,12,34],[1,13,14],[1,13,19],[1,13,20],[1,13,31],[1,13,32],[1,13,34],[1,13,36],[1,31,32],[1,31,34],[1,31,36],[1,34,35],[9,10,11],[9,10,12],[9,10,16],[9,10,17],[9,10,18],[9,10,27],[9,10,31],[9,12,13],[9,12,18],[9,12,19],[9,12,22],[9,12,23],[9,12,24],[9,12,31],[9,12,34],[9,22,31],[9,23,24],[9,23,27],[9,23,28],[9,23,31],[9,23,34],[9,31,32],[9,31,36],[12,13,14],[12,13,18],[12,13,20],[12,13,31],[12,13,32],[12,13,36],[12,18,23],[12,18,24],[12,18,31],[12,18,34],[12,19,25],[12,19,31],[12,19,32],[12,19,36],[12,31,32],[12,31,34],[12,31,36],[12,34,35],[31,32,33],[31,32,34],[31,32,35]]]
def routes : List (List (List Nat)) := [[[0,1,2049,2305,2561,257,33025,37121,41217,2,1282,1538,3,2051,2307,2563,770,1026,515,33283,37379,41475,25346,771,33539,37635,41731,1027,33795,37891,41987,4,2820,3076,2308,2564,51460]],[[0,0,2048,2304,2560,256,33024,37120,41216,1,1281,1537,2,2050,2306,2562,769,1025,514,33282,37378,41474,25345,770,33538,37634,41730,1026,33794,37890,41986,3,2819,3075,2307,2563,51459],[0,0,4,2820,3076,5,6,2822,3078,7,1287,1543,8,9,2825,3081,775,1031,520,521,45577,49673,25351,776,777,45833,49929,1032,1033,46089,50185,10,2826,3082,11,3339,3083],[1,7,2055,2311,2567,263,33031,37127,41223,0,12,1804,13,2061,2317,2573,524,29196,525,33293,37389,41485,14,15,2063,2319,2575,1807,34575,38671,42767,16,2832,3088,2320,2576,51472],[2,8,2057,38921,43017,264,33033,622857,688393,13,1293,1549,0,17,2833,3089,783,17167,18,19,2835,3091,25359,1298,1299,46355,50451,1554,1555,46611,50707,20,2836,3092,21,3349,3093],[3,10,2058,2315,43275,266,33034,37131,692491,16,1296,1552,20,2068,2325,43285,784,1040,532,33300,37397,692757,25360,788,33556,37653,693013,1044,33812,37909,693269,0,22,3350,2070,55318,23]],[[0,0,0,2816,3072,1,2,2818,3074,3,1283,1539,4,5,2821,3077,771,1027,516,517,45573,49669,25347,772,773,45829,49925,1028,1029,46085,50181,6,2822,3078,7,3335,3079],[0,3,2051,2307,2563,259,33027,37123,41219,0,8,1800,9,2057,2313,2569,520,29192,521,33289,37385,41481,10,11,2059,2315,2571,1803,34571,38667,42763,12,2828,3084,2316,2572,51468],[0,4,2053,38917,43013,260,33029,622853,688389,9,1289,1545,0,13,2829,3085,779,17163,14,15,2831,3087,25355,1294,1295,46351,50447,1550,1551,46607,50703,16,2832,3088,17,3345,3089],[0,6,2054,2311,43271,262,33030,37127,692487,12,1292,1548,16,2064,2321,43281,780,1036,528,33296,37393,692753,25356,784,33552,37649,693009,1040,33808,37905,693265,0,18,3346,2066,55314,19],[0,0,0,20,3348,21,2069,22,3350,23,1303,1559,24,2072,25,3353,791,1047,536,33304,537,53785,25367,792,33560,793,54041,1048,33816,1049,54297,26,27,3355,2075,55323,28],[1,0,21,2837,3093,0,277,45333,49429,29,1309,1565,30,31,2847,3103,797,1053,542,543,45599,49695,25373,798,799,45855,49951,1054,1055,46111,50207,32,2848,3104,33,3361,3105],[2,0,2069,2838,51990,277,0,37142,692502,34,1314,1570,35,33059,36,3364,802,1058,547,532771,548,53796,25378,803,536867,804,54052,1059,540963,1060,54308,37,38,3366,33062,885030,39],[3,0,23,2839,3095,29,34,2850,3106,0,40,1832,41,42,2858,3114,552,29224,553,554,45610,49706,43,44,45,2861,3117,1836,1837,46893,50989,46,2862,3118,47,3375,3119],[4,0,24,2840,3096,30,35,2851,3107,41,1321,1577,0,48,2864,3120,812,17196,49,50,2866,3122,25388,1329,1330,46386,50482,1585,1586,46642,50738,51,2867,3123,52,3380,3124],[5,0,2072,2841,51993,31,33059,2852,52004,42,1322,1578,48,0,53,3381,813,17197,562,54,55,3383,25389,12850,1334,1335,54583,16946,1590,1591,54839,56,57,3385,58,3386,59],[6,0,26,2843,51995,32,37,2854,52006,46,1326,1582,51,56,2873,52025,814,1070,563,568,45625,832057,25390,819,824,45881,832313,1075,1080,46137,832569,0,60,3388,61,3389,62],[7,0,2075,38939,3100,33,33062,622886,3111,47,1327,1583,52,58,2874,3131,815,1071,564,570,45626,49723,25391,820,826,45882,49979,1076,1082,46138,50235,61,2877,3134,0,63,2879],[8,40,2088,2344,2600,296,33064,37160,41256,0,0,64,65,2113,2369,2625,66,67,68,2116,2372,2628,1347,1348,34116,38212,42308,69,2117,2373,2629,70,2886,3142,2374,2630,51526],[9,41,2090,38954,43050,297,33066,622890,688426,0,65,1857,0,71,2887,3143,580,29252,72,73,2889,3145,74,75,76,2892,3148,1867,1868,46924,51020,77,2893,3149,78,3406,3150],[10,43,2091,2347,2603,299,33067,37163,41259,0,1347,16963,74,2122,2378,2634,21059,1091,586,33354,37450,41546,0,25418,549706,615242,680778,21578,545866,611402,676938,79,2895,3151,2383,2639,51535],[11,44,2093,38957,43053,300,33069,622893,688429,0,1348,1861,75,2124,38988,43084,21060,29253,587,33356,623180,688716,25418,0,80,2896,3152,81,82,2898,3154,83,2899,3155,84,3412,3156],[12,46,2094,2351,43311,302,33070,37167,692527,0,70,1862,77,2125,2382,43342,582,29254,589,33357,37454,692814,79,83,2131,2388,43348,1875,34643,38740,694100,0,85,3413,2133,55381,86],[13,48,2096,2357,43317,304,33072,37173,692533,71,1351,1607,0,0,87,3415,848,17232,88,2136,89,3417,25424,1368,34136,1369,54617,1624,34392,1625,54873,90,91,3419,2139,55387,92],[14,49,2102,38966,43062,305,33078,622902,688438,72,1355,25931,0,88,2904,3160,21067,414283,0,600,45656,49752,25425,93,94,2910,3166,1885,1886,46942,51038,95,2911,3167,96,3424,3168],[15,50,33330,37431,692791,306,532786,598327,11084087,73,1356,25932,0,2136,2905,52057,545356,8802892,600,0,37465,692825,25426,1374,33630,97,3425,25950,541534,1889,55137,98,99,3427,33379,885347,100],[16,51,2104,38970,694330,307,33080,622906,11108666,77,1357,1613,0,90,2907,52059,851,17235,95,98,2915,52067,25427,1375,1378,46435,832867,1631,1634,46691,833123,0,101,3429,102,3430,103],[17,52,2105,38969,43067,308,33081,622905,688443,78,1358,1614,0,2139,39003,3164,852,17236,96,33379,623203,3172,25428,1376,537187,9974371,50532,1632,541283,9978467,50788,102,2918,3175,0,104,2920],[18,60,2109,38973,43071,316,33085,622909,688447,85,1365,1621,101,2150,39014,43112,853,1109,613,33382,623206,688744,25429,869,33638,623462,689000,1125,33894,623718,689256,0,0,105,106,107,2923],[19,62,2110,51518,47678,318,33086,823614,762174,86,1366,1622,103,2151,51559,47719,854,1110,615,33383,823911,762471,25430,871,33639,824167,762727,1127,33895,824423,762983,0,2923,43115,47211,2667,0]]]
def witnesses : List (Bool × List Nat) := [(false,[2,3,4,5]),(false,[2,3,4,5]),(false,[2,3,4,5]),(false,[4,5,6,7]),(false,[3,4,5,7]),(false,[3,4,5,6]),(false,[2,3,4,5]),(false,[2,3,4,5]),(false,[5,6,7,8]),(false,[4,5,7,8]),(false,[6,7,8,9]),(false,[5,7,8,9]),(false,[4,5,8,9]),(false,[3,4,5,8]),(false,[4,5,7,8]),(false,[4,5,8,9]),(false,[3,4,5,8]),(false,[3,4,5,9]),(false,[2,3,4,5]),(false,[2,3,4,5]),(false,[2,3,4,5]),(false,[2,3,4,5]),(false,[2,3,4,5]),(false,[4,5,6,7]),(false,[3,4,5,7]),(false,[3,4,5,6]),(false,[2,3,4,5]),(false,[2,3,4,5]),(false,[2,3,4,5]),(false,[4,5,6,7]),(false,[3,4,5,7]),(false,[3,4,5,6]),(false,[2,3,4,5]),(false,[2,3,4,5]),(false,[4,5,6,7]),(false,[3,4,5,7]),(false,[3,4,5,6]),(false,[2,3,4,5]),(false,[2,3,4,5]),(false,[2,3,4,5]),(false,[5,6,7,8]),(false,[4,5,7,8]),(false,[4,5,6,8]),(false,[6,7,8,9]),(false,[5,7,8,9]),(false,[5,6,8,9]),(false,[4,5,8,9]),(false,[4,5,6,9]),(false,[3,4,5,8]),(false,[4,5,7,8]),(false,[4,5,8,9]),(false,[3,4,5,8]),(false,[3,4,5,9]),(false,[3,4,5,6]),(false,[4,5,6,8]),(false,[4,5,6,9]),(false,[3,4,5,8]),(false,[3,4,5,9]),(false,[3,4,5,6]),(false,[3,4,5,6]),(false,[2,3,4,5]),(false,[2,3,4,5]),(false,[2,3,4,5]),(false,[2,3,4,5]),(false,[6,7,8,9]),(false,[5,7,8,9]),(false,[5,6,7,8]),(false,[6,7,8,9]),(false,[5,7,8,9]),(false,[6,7,8,9]),(true,[3,4,5,8,9]),(false,[4,5,8,9]),(false,[4,5,7,8]),(false,[4,5,8,9]),(false,[6,7,8,9]),(false,[5,7,8,9]),(false,[6,7,8,9]),(false,[4,5,8,9]),(true,[3,4,5,6,9]),(false,[]),(false,[6,7,8,9]),(false,[6,7,8,9]),(false,[6,7,8,9]),(true,[4,5,7,8,9]),(false,[]),(true,[4,5,7,8,9]),(false,[]),(false,[3,4,5,9]),(false,[4,5,8,9]),(false,[6,7,8,9]),(false,[3,4,5,8]),(false,[3,4,5,9]),(true,[3,4,5,6,7]),(false,[5,7,8,9]),(true,[2,3,5,8,9]),(false,[4,5,8,9]),(true,[2,3,4,5,9]),(false,[]),(false,[4,5,8,9]),(true,[2,4,5,8,9]),(false,[]),(false,[3,4,5,9]),(false,[3,4,5,9]),(true,[2,3,4,5,7]),(true,[3,4,5,8,9]),(false,[2,3,4,5]),(false,[2,3,4,5]),(false,[2,3,4,5])]
def survIdx : List Nat := [79, 84, 86, 97, 100]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem base_ok : checkBaseEdges B1_graph m edgePairs = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem swaps_ok : checkSwaps B1_graph m edgePairs swaps genEperm = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cover_ok : checkOrbitCover m depth genEperm layers routes = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem witnesses_ok : checkFinalLayer B1_rows edgePairs (layers.getD depth []) witnesses survIdx = true := by decide +kernel
theorem base_rows_ok : ∀ u v : Fin 10, B1_graph.Adj u v ↔ (B1_rows.getD u.val 0).testBit v.val = true := by decide +kernel
theorem ep_ok : ∀ e ∈ edgePairs, e.1 < 10 ∧ e.2 < 10 ∧ e.1 ≠ e.2 := by decide
end B1_orbit

namespace B2_orbit
def m : Nat := 36
def depth : Nat := 2
def edgePairs : List (Nat × Nat) := [(0,1),(0,2),(0,6),(0,7),(0,8),(0,9),(1,2),(1,6),(1,7),(1,8),(1,9),(2,6),(2,7),(2,8),(2,9),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(4,5),(4,6),(4,7),(4,8),(4,9),(5,6),(5,7),(5,8),(5,9),(6,7),(6,8),(6,9),(7,8),(7,9),(8,9)]
def swaps : List (Nat × Nat) := [(0,1),(0,2),(1,2),(3,4),(3,5),(4,5),(6,7),(6,8),(6,9),(7,8),(7,9),(8,9)]
def genEperm : List (List Nat) := [[0,6,7,8,9,10,1,2,3,4,5,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35],[6,1,11,12,13,14,0,7,8,9,10,2,3,4,5,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35],[1,0,2,3,4,5,6,11,12,13,14,7,8,9,10,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,21,22,23,24,25,16,17,18,19,20,26,27,28,29,30,31,32,33,34,35],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,21,16,26,27,28,29,15,22,23,24,25,17,18,19,20,30,31,32,33,34,35],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,15,17,18,19,20,21,26,27,28,29,22,23,24,25,30,31,32,33,34,35],[0,1,3,2,4,5,6,8,7,9,10,12,11,13,14,15,16,18,17,19,20,21,23,22,24,25,27,26,28,29,30,33,34,31,32,35],[0,1,4,3,2,5,6,9,8,7,10,13,12,11,14,15,16,19,18,17,20,21,24,23,22,25,28,27,26,29,33,31,35,30,34,32],[0,1,5,3,4,2,6,10,8,9,7,14,12,13,11,15,16,20,18,19,17,21,25,23,24,22,29,27,28,26,34,35,32,33,30,31],[0,1,2,4,3,5,6,7,9,8,10,11,13,12,14,15,16,17,19,18,20,21,22,24,23,25,26,28,27,29,31,30,32,33,35,34],[0,1,2,5,4,3,6,7,10,9,8,11,14,13,12,15,16,17,20,19,18,21,22,25,24,23,26,29,28,27,32,31,30,35,34,33],[0,1,2,3,5,4,6,7,8,10,9,11,12,14,13,15,16,17,18,20,19,21,22,23,25,24,26,27,29,28,30,32,31,34,33,35]]
def layers : List (List (List Nat)) := [[[]],[[0],[2],[15],[17],[30]],[[0,1],[0,2],[0,11],[0,15],[0,17],[0,30],[2,3],[2,7],[2,8],[2,15],[2,17],[2,18],[2,30],[2,33],[15,16],[15,17],[15,26],[15,30],[17,18],[17,22],[17,23],[17,30],[17,33],[30,31],[30,35]]]
def routes : List (List (List Nat)) := [[[0,768,1,1793,2049,2305,512,257,28929,33025,37121,513,29185,33281,37377,2,1538,3,1795,2051,2307,1282,1027,29699,33795,37891,1283,29955,34051,38147,4,2564,2820,2052,2308,47108]],[[0,0,1,1793,2049,2305,256,257,28929,33025,37121,2,1794,2050,2306,3,1539,4,1796,2052,2308,1283,1028,29700,33796,37892,1284,29956,34052,38148,5,2565,2821,2053,2309,47109],[1,769,0,6,2566,2822,514,7,8,2568,2824,775,776,41736,45832,9,1545,10,11,2571,2827,1289,1034,1035,41995,46091,1290,1291,42251,46347,12,2572,2828,13,3085,2829],[3,771,9,1801,2057,2313,515,265,28937,33033,37129,521,29193,33289,37385,0,14,15,1807,2063,2319,1038,1039,29711,33807,37903,16,1808,2064,2320,17,2577,2833,2065,2321,47121],[4,772,10,1803,34571,38667,516,266,28939,553227,618763,522,29195,553483,619019,15,1551,0,18,2578,2834,1296,19,20,2580,2836,1555,1556,42516,46612,21,2581,2837,22,3094,2838],[5,773,12,1804,2061,38925,517,268,28940,33037,622861,524,29196,33293,623117,17,1553,21,1813,2070,38934,1297,1045,29717,33814,623638,1301,29973,34070,623894,0,23,3095,1815,50967,24]]]
def witnesses : List (Bool × List Nat) := [(false,[6,7,8,9]),(false,[6,7,8,9]),(false,[6,7,8,9]),(false,[6,7,8,9]),(false,[6,7,8,9]),(true,[3,4,5,8,9]),(false,[6,7,8,9]),(false,[6,7,8,9]),(false,[6,7,8,9]),(false,[6,7,8,9]),(false,[6,7,8,9]),(false,[6,7,8,9]),(true,[3,4,5,8,9]),(true,[3,4,5,6,9]),(false,[6,7,8,9]),(false,[6,7,8,9]),(false,[6,7,8,9]),(true,[0,1,2,8,9]),(false,[6,7,8,9]),(false,[6,7,8,9]),(false,[6,7,8,9]),(true,[0,1,2,8,9]),(true,[0,1,2,6,9]),(false,[]),(false,[])]
def survIdx : List Nat := [23, 24]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem base_ok : checkBaseEdges B2_graph m edgePairs = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem swaps_ok : checkSwaps B2_graph m edgePairs swaps genEperm = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cover_ok : checkOrbitCover m depth genEperm layers routes = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem witnesses_ok : checkFinalLayer B2_rows edgePairs (layers.getD depth []) witnesses survIdx = true := by decide +kernel
theorem base_rows_ok : ∀ u v : Fin 10, B2_graph.Adj u v ↔ (B2_rows.getD u.val 0).testBit v.val = true := by decide +kernel
theorem ep_ok : ∀ e ∈ edgePairs, e.1 < 10 ∧ e.2 < 10 ∧ e.1 ≠ e.2 := by decide
end B2_orbit

namespace B3_orbit
def m : Nat := 36
def depth : Nat := 2
def edgePairs : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(0,8),(0,9),(1,2),(1,3),(1,5),(1,6),(1,7),(1,8),(1,9),(2,3),(2,5),(2,6),(2,7),(2,8),(2,9),(3,5),(3,6),(3,7),(3,8),(3,9),(4,6),(4,7),(4,8),(4,9),(6,7),(6,8),(6,9),(7,8),(7,9),(8,9)]
def swaps : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(6,7),(6,8),(6,9),(7,8),(7,9),(8,9)]
def genEperm : List (List Nat) := [[0,8,9,10,11,12,13,14,1,2,3,4,5,6,7,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35],[8,1,15,16,17,18,19,20,0,9,10,11,12,13,14,2,3,4,5,6,7,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35],[9,15,2,21,22,23,24,25,8,0,10,11,12,13,14,1,16,17,18,19,20,3,4,5,6,7,26,27,28,29,30,31,32,33,34,35],[1,0,2,3,4,5,6,7,8,15,16,17,18,19,20,9,10,11,12,13,14,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35],[2,1,0,3,4,5,6,7,15,9,21,22,23,24,25,8,16,17,18,19,20,10,11,12,13,14,26,27,28,29,30,31,32,33,34,35],[0,2,1,3,4,5,6,7,9,8,10,11,12,13,14,15,21,22,23,24,25,16,17,18,19,20,26,27,28,29,30,31,32,33,34,35],[0,1,2,3,5,4,6,7,8,9,10,12,11,13,14,15,16,18,17,19,20,21,23,22,24,25,27,26,28,29,30,33,34,31,32,35],[0,1,2,3,6,5,4,7,8,9,10,13,12,11,14,15,16,19,18,17,20,21,24,23,22,25,28,27,26,29,33,31,35,30,34,32],[0,1,2,3,7,5,6,4,8,9,10,14,12,13,11,15,16,20,18,19,17,21,25,23,24,22,29,27,28,26,34,35,32,33,30,31],[0,1,2,3,4,6,5,7,8,9,10,11,13,12,14,15,16,17,19,18,20,21,22,24,23,25,26,28,27,29,31,30,32,33,35,34],[0,1,2,3,4,7,6,5,8,9,10,11,14,13,12,15,16,17,20,19,18,21,22,25,24,23,26,29,28,27,32,31,30,35,34,33],[0,1,2,3,4,5,7,6,8,9,10,11,12,14,13,15,16,17,18,20,19,21,22,23,25,24,26,27,29,28,30,32,31,34,33,35]]
def layers : List (List (List Nat)) := [[[]],[[0],[3],[4],[26],[30]],[[0,1],[0,3],[0,4],[0,15],[0,16],[0,17],[0,26],[0,30],[3,4],[3,10],[3,11],[3,26],[3,30],[4,5],[4,11],[4,12],[4,26],[4,27],[4,30],[4,33],[26,27],[26,30],[26,33],[30,31],[30,35]]]
def routes : List (List (List Nat)) := [[[0,1024,1280,1,2,1794,2050,2306,512,768,257,258,28930,33026,37122,20992,513,514,29186,33282,37378,769,770,29442,33538,37634,3,1795,2051,2307,4,2564,2820,2052,2308,47108]],[[0,0,1536,1,2,1794,2050,2306,256,24832,257,258,28930,33026,37122,3,4,5,1797,2053,2309,1540,1541,30213,34309,38405,6,1798,2054,2310,7,2567,2823,2055,2311,47111],[1,1025,1281,0,8,1800,2056,2312,516,12804,9,10,1802,2058,2314,20996,1033,1034,29706,33802,37898,1289,1290,29962,34058,38154,11,1803,2059,2315,12,2572,2828,2060,2316,47116],[2,1026,1282,8,0,13,2573,2829,517,12805,266,14,15,2575,2831,20997,8458,1038,1039,41999,46095,12554,1294,1295,42255,46351,16,17,2577,2833,18,2578,2834,19,3091,2835],[6,1030,1286,11,16,1809,34577,38673,518,774,267,272,28945,553233,618769,20998,523,528,29201,553489,619025,779,784,29457,553745,619281,0,20,2580,2836,21,2581,2837,22,3094,2838],[7,1031,1287,12,18,1810,2067,38931,519,775,268,274,28946,33043,622867,20999,524,530,29202,33299,623123,780,786,29458,33555,623379,21,1813,2070,38934,0,23,3095,1815,50967,24]]]
def witnesses : List (Bool × List Nat) := [(false,[3,6,7,8]),(false,[2,3,6,7]),(false,[2,3,7,8]),(false,[6,7,8,9]),(false,[2,3,6,7]),(false,[3,7,8,9]),(false,[2,3,6,7]),(false,[2,3,8,9]),(false,[1,2,3,7]),(false,[0,1,2,3]),(false,[0,2,3,7]),(false,[0,1,2,3]),(false,[0,1,2,3]),(false,[1,2,3,8]),(false,[0,1,2,3]),(false,[2,3,8,9]),(false,[0,1,2,3]),(false,[0,1,2,3]),(false,[0,1,2,3]),(false,[0,1,2,3]),(false,[0,1,2,3]),(false,[0,1,2,3]),(false,[0,1,2,3]),(false,[0,1,2,3]),(false,[0,1,2,3])]
def survIdx : List Nat := []
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem base_ok : checkBaseEdges B3_graph m edgePairs = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem swaps_ok : checkSwaps B3_graph m edgePairs swaps genEperm = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem cover_ok : checkOrbitCover m depth genEperm layers routes = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem witnesses_ok : checkFinalLayer B3_rows edgePairs (layers.getD depth []) witnesses survIdx = true := by decide +kernel
theorem base_rows_ok : ∀ u v : Fin 10, B3_graph.Adj u v ↔ (B3_rows.getD u.val 0).testBit v.val = true := by decide +kernel
theorem ep_ok : ∀ e ∈ edgePairs, e.1 < 10 ∧ e.2 < 10 ∧ e.1 ≠ e.2 := by decide
end B3_orbit


section Leaves
open EmbeddingDFS

lemma leaf_no_Hcirc (G : SimpleGraph (Fin 10)) (src : ℕ → ℕ)
    (hrows : ∀ u v : Fin 10, G.Adj u v ↔ (src u.val).testBit v.val = true)
    (v0 v1 : ℕ) (hv0_lt : v0 < 10) (hv1_lt : v1 < 10) (hne : v0 ≠ v1) (rest : List ℕ)
    (hnodup : (((v0, 1) :: (v1, 1022) :: (rest.map fun v => (v, 524287))).map Prod.fst).Nodup)
    (hrest : ∀ v ∈ rest, v < 10)
    (hsearch : bitSearch src (fun v => hCircRows.getD v 0) 19 10
      ((v0, 1) :: (v1, 1022) :: (rest.map fun v => (v, 524287))) = false) :
    ¬ (G ⊑ C_circᶜ) := by
  rintro ⟨e⟩
  have hHc : C_circᶜ = H_circ := rfl
  obtain ⟨f, hf, hv0, hv1_lo, hv1_hi⟩ := H_circ_symm ⟨v0, hv0_lt⟩ ⟨v1, hv1_lt⟩ (fun h => hne (congrArg Fin.val h)) (hHc ▸ e)
  refine bitSearch_seeded_false_no_embedding G H_circ src (fun v => hCircRows.getD v 0)
    hrows H_circ_rows_iff ((v0, 1) :: (v1, 1022) :: (rest.map fun v => (v, 524287))) hnodup ?_ hsearch f hf ?_
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hv0_lt
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact hv1_lt
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp; exact hrest v hv
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · simp [extendMap, hv0_lt, hv0]
    · rcases List.mem_cons.mp hp with rfl | hp
      · simp only [extendMap, dif_pos hv1_lt]
        have h1022 : ∀ x : Nat, 1 ≤ x → x ≤ 9 → (1022 : Nat).testBit x = true := by decide
        exact h1022 _ hv1_lo hv1_hi
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
        have hv10 := hrest v hv
        simp only [extendMap, dif_pos hv10]
        have h524287 : ∀ x : Nat, x < 19 → (524287 : Nat).testBit x = true := by decide
        exact h524287 _ (f ⟨v, hv10⟩).isLt

lemma leaf_no_H1 (G : SimpleGraph (Fin 10)) (src : ℕ → ℕ)
    (hrows : ∀ u v : Fin 10, G.Adj u v ↔ (src u.val).testBit v.val = true)
    (v0 v1 : ℕ) (hv0_lt : v0 < 10) (hv1_lt : v1 < 10) (hne : v0 ≠ v1) (rest : List ℕ)
    (hnodup : (v0 :: v1 :: rest).Nodup)
    (hrest : ∀ v ∈ rest, v < 10)
    (hsearch : (h1PairList.all fun (r, m1) =>
      !bitSearch src (fun v => h1Rows.getD v 0) 19 10
        ((v0, 1 <<< r) :: (v1, m1) :: (rest.map fun v => (v, 524287)))) = true) :
    ¬ (G ⊑ C1ᶜ) := by
  rintro ⟨e⟩
  have hH1c : C1ᶜ = H1 := compl_compl H1
  obtain ⟨f, hf, r, hr_mem, hr0, hr1⟩ := H1_symm ⟨v0, hv0_lt⟩ ⟨v1, hv1_lt⟩ (fun h => hne (congrArg Fin.val h)) (hH1c ▸ e)
  have hchk := List.all_eq_true.mp hsearch r hr_mem
  simp only [Bool.not_eq_true'] at hchk
  have hnd : (((v0, 1 <<< r.1) :: (v1, r.2) :: (rest.map fun v => (v, 524287))).map Prod.fst).Nodup := by
    simpa [List.map_map, Function.comp_def] using hnodup
  refine bitSearch_seeded_false_no_embedding G H1 src (fun v => h1Rows.getD v 0)
    hrows H1_rows_iff ((v0, 1 <<< r.1) :: (v1, r.2) :: (rest.map fun v => (v, 524287))) hnd ?_ hchk f hf ?_
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hv0_lt
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact hv1_lt
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp; exact hrest v hv
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · simp [extendMap, hv0_lt, hr0]
    · rcases List.mem_cons.mp hp with rfl | hp
      · simpa [extendMap, hv1_lt] using hr1
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
        have hv10 := hrest v hv
        simp only [extendMap, dif_pos hv10]
        have h524287 : ∀ x : Nat, x < 19 → (524287 : Nat).testBit x = true := by decide
        exact h524287 _ (f ⟨v, hv10⟩).isLt


def B2_a_rows : List Nat := deleteEdgesRows B2_rows B2_orbit.edgePairs ((B2_orbit.layers.getD B2_orbit.depth []).getD 23 [])
def B2_a_src (v : Nat) : Nat := B2_a_rows.getD v 0
def B2_a_graph : SimpleGraph (Fin 10) := B2_graph.deleteEdges (repEdgeFinset B2_orbit.edgePairs ((B2_orbit.layers.getD B2_orbit.depth []).getD 23 []))
instance : DecidableRel B2_a_graph.Adj := inferInstanceAs (DecidableRel (B2_graph.deleteEdges _).Adj)

lemma B2_a_rows_ok : ∀ u v : Fin 10, B2_a_graph.Adj u v ↔ (B2_a_src u.val).testBit v.val = true :=
  deleteEdgesRows_eq B2_graph B2_rows B2_orbit.edgePairs B2_orbit.base_rows_ok B2_orbit.ep_ok _ (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem B2_a_search : bitSearch B2_a_src (fun v => hCircRows.getD v 0) 19 10 ((9, 1) :: (7, 1022) :: ([8, 0, 1, 2, 6, 3, 4, 5].map fun v => (v, 524287))) = false := by
  decide +kernel

theorem B2_a_no_Hcirc : ¬ (B2_a_graph ⊑ C_circᶜ) :=
  leaf_no_Hcirc B2_a_graph B2_a_src B2_a_rows_ok 9 7 (by decide) (by decide) (by decide) [8, 0, 1, 2, 6, 3, 4, 5] (by decide) (by decide) B2_a_search

def B2_b_rows : List Nat := deleteEdgesRows B2_rows B2_orbit.edgePairs ((B2_orbit.layers.getD B2_orbit.depth []).getD 24 [])
def B2_b_src (v : Nat) : Nat := B2_b_rows.getD v 0
def B2_b_graph : SimpleGraph (Fin 10) := B2_graph.deleteEdges (repEdgeFinset B2_orbit.edgePairs ((B2_orbit.layers.getD B2_orbit.depth []).getD 24 []))
instance : DecidableRel B2_b_graph.Adj := inferInstanceAs (DecidableRel (B2_graph.deleteEdges _).Adj)

lemma B2_b_rows_ok : ∀ u v : Fin 10, B2_b_graph.Adj u v ↔ (B2_b_src u.val).testBit v.val = true :=
  deleteEdgesRows_eq B2_graph B2_rows B2_orbit.edgePairs B2_orbit.base_rows_ok B2_orbit.ep_ok _ (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem B2_b_search : bitSearch B2_b_src (fun v => hCircRows.getD v 0) 19 10 ((0, 1) :: (6, 1022) :: ([8, 1, 2, 7, 9, 3, 4, 5].map fun v => (v, 524287))) = false := by
  decide +kernel

theorem B2_b_no_Hcirc : ¬ (B2_b_graph ⊑ C_circᶜ) :=
  leaf_no_Hcirc B2_b_graph B2_b_src B2_b_rows_ok 0 6 (by decide) (by decide) (by decide) [8, 1, 2, 7, 9, 3, 4, 5] (by decide) (by decide) B2_b_search

def B1_1_rows : List Nat := deleteEdgesRows B1_rows B1_orbit.edgePairs ((B1_orbit.layers.getD B1_orbit.depth []).getD 79 [])
def B1_1_src (v : Nat) : Nat := B1_1_rows.getD v 0
def B1_1_graph : SimpleGraph (Fin 10) := B1_graph.deleteEdges (repEdgeFinset B1_orbit.edgePairs ((B1_orbit.layers.getD B1_orbit.depth []).getD 79 []))
instance : DecidableRel B1_1_graph.Adj := inferInstanceAs (DecidableRel (B1_graph.deleteEdges _).Adj)

lemma B1_1_rows_ok : ∀ u v : Fin 10, B1_1_graph.Adj u v ↔ (B1_1_src u.val).testBit v.val = true :=
  deleteEdgesRows_eq B1_graph B1_rows B1_orbit.edgePairs B1_orbit.base_rows_ok B1_orbit.ep_ok _ (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem B1_1_search : bitSearch B1_1_src (fun v => hCircRows.getD v 0) 19 10 ((8, 1) :: (9, 1022) :: ([6, 2, 4, 7, 3, 5, 0, 1].map fun v => (v, 524287))) = false := by
  decide +kernel

theorem B1_1_no_Hcirc : ¬ (B1_1_graph ⊑ C_circᶜ) :=
  leaf_no_Hcirc B1_1_graph B1_1_src B1_1_rows_ok 8 9 (by decide) (by decide) (by decide) [6, 2, 4, 7, 3, 5, 0, 1] (by decide) (by decide) B1_1_search

def B1_2_rows : List Nat := deleteEdgesRows B1_rows B1_orbit.edgePairs ((B1_orbit.layers.getD B1_orbit.depth []).getD 84 [])
def B1_2_src (v : Nat) : Nat := B1_2_rows.getD v 0
def B1_2_graph : SimpleGraph (Fin 10) := B1_graph.deleteEdges (repEdgeFinset B1_orbit.edgePairs ((B1_orbit.layers.getD B1_orbit.depth []).getD 84 []))
instance : DecidableRel B1_2_graph.Adj := inferInstanceAs (DecidableRel (B1_graph.deleteEdges _).Adj)

lemma B1_2_rows_ok : ∀ u v : Fin 10, B1_2_graph.Adj u v ↔ (B1_2_src u.val).testBit v.val = true :=
  deleteEdgesRows_eq B1_graph B1_rows B1_orbit.edgePairs B1_orbit.base_rows_ok B1_orbit.ep_ok _ (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem B1_2_search : bitSearch B1_2_src (fun v => hCircRows.getD v 0) 19 10 ((2, 1) :: (9, 1022) :: ([6, 7, 5, 8, 3, 4, 0, 1].map fun v => (v, 524287))) = false := by
  decide +kernel

theorem B1_2_no_Hcirc : ¬ (B1_2_graph ⊑ C_circᶜ) :=
  leaf_no_Hcirc B1_2_graph B1_2_src B1_2_rows_ok 2 9 (by decide) (by decide) (by decide) [6, 7, 5, 8, 3, 4, 0, 1] (by decide) (by decide) B1_2_search

def B1_3_rows : List Nat := deleteEdgesRows B1_rows B1_orbit.edgePairs ((B1_orbit.layers.getD B1_orbit.depth []).getD 86 [])
def B1_3_src (v : Nat) : Nat := B1_3_rows.getD v 0
def B1_3_graph : SimpleGraph (Fin 10) := B1_graph.deleteEdges (repEdgeFinset B1_orbit.edgePairs ((B1_orbit.layers.getD B1_orbit.depth []).getD 86 []))
instance : DecidableRel B1_3_graph.Adj := inferInstanceAs (DecidableRel (B1_graph.deleteEdges _).Adj)

lemma B1_3_rows_ok : ∀ u v : Fin 10, B1_3_graph.Adj u v ↔ (B1_3_src u.val).testBit v.val = true :=
  deleteEdgesRows_eq B1_graph B1_rows B1_orbit.edgePairs B1_orbit.base_rows_ok B1_orbit.ep_ok _ (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem B1_3_search : bitSearch B1_3_src (fun v => hCircRows.getD v 0) 19 10 ((0, 1) :: (6, 1022) :: ([8, 1, 7, 9, 4, 5, 2, 3].map fun v => (v, 524287))) = false := by
  decide +kernel

theorem B1_3_no_Hcirc : ¬ (B1_3_graph ⊑ C_circᶜ) :=
  leaf_no_Hcirc B1_3_graph B1_3_src B1_3_rows_ok 0 6 (by decide) (by decide) (by decide) [8, 1, 7, 9, 4, 5, 2, 3] (by decide) (by decide) B1_3_search

def B1_4_rows : List Nat := deleteEdgesRows B1_rows B1_orbit.edgePairs ((B1_orbit.layers.getD B1_orbit.depth []).getD 97 [])
def B1_4_src (v : Nat) : Nat := B1_4_rows.getD v 0
def B1_4_graph : SimpleGraph (Fin 10) := B1_graph.deleteEdges (repEdgeFinset B1_orbit.edgePairs ((B1_orbit.layers.getD B1_orbit.depth []).getD 97 []))
instance : DecidableRel B1_4_graph.Adj := inferInstanceAs (DecidableRel (B1_graph.deleteEdges _).Adj)

lemma B1_4_rows_ok : ∀ u v : Fin 10, B1_4_graph.Adj u v ↔ (B1_4_src u.val).testBit v.val = true :=
  deleteEdgesRows_eq B1_graph B1_rows B1_orbit.edgePairs B1_orbit.base_rows_ok B1_orbit.ep_ok _ (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem B1_4_search : (h1PairList.all fun (r, m1) =>
    !bitSearch B1_4_src (fun v => h1Rows.getD v 0) 19 10 ((9, 1 <<< r) :: (6, m1) :: ([7, 8, 5, 2, 3, 4, 0, 1].map fun v => (v, 524287)))) = true := by
  decide +kernel

theorem B1_4_no_H1 : ¬ (B1_4_graph ⊑ C1ᶜ) :=
  leaf_no_H1 B1_4_graph B1_4_src B1_4_rows_ok 9 6 (by decide) (by decide) (by decide) [7, 8, 5, 2, 3, 4, 0, 1] (by decide) (by decide) B1_4_search

def B1_5_rows : List Nat := deleteEdgesRows B1_rows B1_orbit.edgePairs ((B1_orbit.layers.getD B1_orbit.depth []).getD 100 [])
def B1_5_src (v : Nat) : Nat := B1_5_rows.getD v 0
def B1_5_graph : SimpleGraph (Fin 10) := B1_graph.deleteEdges (repEdgeFinset B1_orbit.edgePairs ((B1_orbit.layers.getD B1_orbit.depth []).getD 100 []))
instance : DecidableRel B1_5_graph.Adj := inferInstanceAs (DecidableRel (B1_graph.deleteEdges _).Adj)

lemma B1_5_rows_ok : ∀ u v : Fin 10, B1_5_graph.Adj u v ↔ (B1_5_src u.val).testBit v.val = true :=
  deleteEdgesRows_eq B1_graph B1_rows B1_orbit.edgePairs B1_orbit.base_rows_ok B1_orbit.ep_ok _ (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem B1_5_search : (h1PairList.all fun (r, m1) =>
    !bitSearch B1_5_src (fun v => h1Rows.getD v 0) 19 10 ((4, 1 <<< r) :: (6, m1) :: ([7, 8, 5, 9, 2, 3, 0, 1].map fun v => (v, 524287)))) = true := by
  decide +kernel

theorem B1_5_no_H1 : ¬ (B1_5_graph ⊑ C1ᶜ) :=
  leaf_no_H1 B1_5_graph B1_5_src B1_5_rows_ok 4 6 (by decide) (by decide) (by decide) [7, 8, 5, 9, 2, 3, 0, 1] (by decide) (by decide) B1_5_search
end Leaves


lemma not_embed_of_iso {V W : Type*} (G H : SimpleGraph V) (T : SimpleGraph W)
    (e : G ≃g H) (h : G ⊑ T) : H ⊑ T := by
  obtain ⟨f⟩ := h
  exact ⟨{ toHom := f.toHom.comp e.symm.toHom
           injective' := f.injective.comp e.symm.injective }⟩

theorem main_proof : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R2_H2_R1.H2 := by
  intro G _ hGe
  by_cases hbal : G ⊑ bal19ᶜ
  · by_cases hC0 : G ⊑ C0ᶜ
    · by_cases hCirc : G ⊑ C_circᶜ
      · by_cases hC1 : G ⊑ C1ᶜ
        · exfalso
          obtain ⟨H, ⟨eGH⟩, hHcard, hsub⟩ := normalize_bal19 G hGe hbal
          have hH_C0 : H ⊑ C0ᶜ := not_embed_of_iso G H C0ᶜ eGH hC0
          have hH_Circ : H ⊑ C_circᶜ := not_embed_of_iso G H C_circᶜ eGH hCirc
          have hH_C1 : H ⊑ C1ᶜ := not_embed_of_iso G H C1ᶜ eGH hC1
          rcases hsub with hB1 | hB2 | hB3
          · obtain ⟨j, hj, ⟨eHR⟩⟩ := orbit_reduction B1_graph B1_orbit.m B1_orbit.depth
              B1_rows B1_orbit.edgePairs B1_orbit.swaps B1_orbit.genEperm B1_orbit.layers B1_orbit.routes
              B1_orbit.witnesses B1_orbit.survIdx B1_orbit.base_rows_ok B1_orbit.ep_ok
              B1_orbit.base_ok B1_orbit.swaps_ok B1_orbit.cover_ok B1_orbit.witnesses_ok (by decide)
              H hB1 hHcard hH_C0
            simp only [B1_orbit.survIdx, List.mem_cons, List.not_mem_nil, or_false] at hj
            rcases hj with rfl | rfl | rfl | rfl | rfl
            · exact B1_1_no_Hcirc (not_embed_of_iso H B1_1_graph C_circᶜ eHR hH_Circ)
            · exact B1_2_no_Hcirc (not_embed_of_iso H B1_2_graph C_circᶜ eHR hH_Circ)
            · exact B1_3_no_Hcirc (not_embed_of_iso H B1_3_graph C_circᶜ eHR hH_Circ)
            · exact B1_4_no_H1 (not_embed_of_iso H B1_4_graph C1ᶜ eHR hH_C1)
            · exact B1_5_no_H1 (not_embed_of_iso H B1_5_graph C1ᶜ eHR hH_C1)
          · obtain ⟨j, hj, ⟨eHR⟩⟩ := orbit_reduction B2_graph B2_orbit.m B2_orbit.depth
              B2_rows B2_orbit.edgePairs B2_orbit.swaps B2_orbit.genEperm B2_orbit.layers B2_orbit.routes
              B2_orbit.witnesses B2_orbit.survIdx B2_orbit.base_rows_ok B2_orbit.ep_ok
              B2_orbit.base_ok B2_orbit.swaps_ok B2_orbit.cover_ok B2_orbit.witnesses_ok (by decide)
              H hB2 hHcard hH_C0
            simp only [B2_orbit.survIdx, List.mem_cons, List.not_mem_nil, or_false] at hj
            rcases hj with rfl | rfl
            · exact B2_a_no_Hcirc (not_embed_of_iso H B2_a_graph C_circᶜ eHR hH_Circ)
            · exact B2_b_no_Hcirc (not_embed_of_iso H B2_b_graph C_circᶜ eHR hH_Circ)
          · obtain ⟨j, hj, _⟩ := orbit_reduction B3_graph B3_orbit.m B3_orbit.depth
              B3_rows B3_orbit.edgePairs B3_orbit.swaps B3_orbit.genEperm B3_orbit.layers B3_orbit.routes
              B3_orbit.witnesses B3_orbit.survIdx B3_orbit.base_rows_ok B3_orbit.ep_ok
              B3_orbit.base_ok B3_orbit.swaps_ok B3_orbit.cover_ok B3_orbit.witnesses_ok (by decide)
              H hB3 hHcard hH_C0
            simp [B3_orbit.survIdx] at hj
        · exact ⟨C1, C1_maximal, C1_noK10, hC1⟩
      · exact ⟨C_circ, C_circ_maximal, C_circ_noK10, hCirc⟩
    · exact ⟨C0, C0_maximal, C0_noK10, hC0⟩
  · exact ⟨bal19, bal19_maximal, bal19_noK10, hbal⟩

end OMA.E1182R1H2

theorem OMA.solution :
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R2_H2_R1.H2 :=
  OMA.E1182R1H2.main_proof
