import OMAReductions.R_wp_grunbaum_nash_williams_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
基于 Qiyuan Gu 的 Grünbaum–Nash-Williams 形式证明。
-- Source: https://github.com/fireflySentinel-experiments/wp-open-math-problem-llm-experiment/tree/e82b1d1a946eb6dc9b2e9f09ea427e180d38e438/grunbaum-nash-williams/lean
-- Source: https://github.com/lefttosolve2/open-math-agents/tree/2b50d9c72ac9542b4c96b67cf435c977102487cc/reductions
-- Credit: @Folqr (statement), @laurilehtinen (Lean 4.33.1 port in R2).
Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
R1 重新组织依赖，沿几何论证拆分证明。把交替路径的存在性与沿交替路径重接分开。
-/

-- === MOD 229: GNW.DiscLinkOfDigraph ===
section
open Classical
namespace GNW
namespace DLinkDg
variable {V : Type*}
public noncomputable def nx (R : V → V → Prop) (v : V) : V :=
  if h : ∃ w, R v w then h.choose else v
lemma nx_spec {R : V → V → Prop} {v : V} (h : ∃ w, R v w) : R v (nx R v) := by
  unfold nx; rw [dif_pos h]; exact h.choose_spec
public noncomputable def it (R : V → V → Prop) (a : V) (k : ℕ) : V := (nx R)^[k] a
lemma it_zero (R : V → V → Prop) (a : V) : it R a 0 = a := rfl
lemma it_succ (R : V → V → Prop) (a : V) (k : ℕ) : it R a (k + 1) = nx R (it R a k) :=
  Function.iterate_succ_apply' _ _ _
lemma it_eq {R : V → V → Prop} (hin : ∀ {u v w}, R u w → R v w → u = v)
    {a b : V} (ha : ∀ u, ¬ R u a) (hb : ∀ u, ¬ R u b) {ma mb : ℕ}
    (hla : ∀ j < ma, ∃ w, R (it R a j) w) (hlb : ∀ j < mb, ∃ w, R (it R b j) w) :
    ∀ j k, j ≤ ma → k ≤ mb → it R a j = it R b k → a = b ∧ j = k := by
  intro j
  induction j with
  | zero =>
    intro k _ hk h
    cases k with
    | zero => exact ⟨h, rfl⟩
    | succ k =>
      have hr := nx_spec (hlb k (by omega))
      rw [← it_succ, ← h, it_zero] at hr
      exact absurd hr (ha _)
  | succ j ih =>
    intro k hj hk h
    cases k with
    | zero =>
      have hr := nx_spec (hla j (by omega))
      rw [← it_succ, h, it_zero] at hr
      exact absurd hr (hb _)
    | succ k =>
      have hra := nx_spec (hla j (by omega))
      have hrb := nx_spec (hlb k (by omega))
      rw [← it_succ] at hra hrb
      rw [h] at hra
      obtain ⟨hab, hjk⟩ := ih k (by omega) (by omega) (hin hra hrb)
      exact ⟨hab, by omega⟩
lemma it_mem {G : PGraph V} {R : V → V → Prop} (hadj : ∀ {u v}, R u v → G.adj u v) {a : V}
    (ha : a ∈ G.verts) : ∀ k, (∀ j < k, ∃ w, R (it R a j) w) → it R a k ∈ G.verts
  | 0, _ => ha
  | k + 1, h => by
    rw [it_succ]; exact G.adj_mem' (hadj (nx_spec (h k (by omega))))
lemma it_stop {G : PGraph V} {R : V → V → Prop} (hadj : ∀ {u v}, R u v → G.adj u v)
    (hin : ∀ {u v w}, R u w → R v w → u = v) {a : V} (ha : a ∈ G.verts) (ha0 : ∀ u, ¬ R u a) :
    ∃ m, ¬ ∃ w, R (it R a m) w := by
  by_contra hcon
  push_neg at hcon
  have hinj : Set.InjOn (it R a) ((Finset.range (G.verts.card + 1) : Finset ℕ) : Set ℕ) := by
    intro j _ k _ h
    exact (it_eq (R := R) hin ha0 ha0 (ma := max j k) (mb := max j k) (fun i _ => hcon i)
      (fun i _ => hcon i) j k (le_max_left _ _) (le_max_right _ _) h).2
  have hmaps : Set.MapsTo (it R a) ((Finset.range (G.verts.card + 1) : Finset ℕ) : Set ℕ)
      (G.verts : Set V) := fun k _ => it_mem hadj ha k (fun i _ => hcon i)
  have := Finset.card_le_card_of_injOn (it R a) hmaps hinj
  rw [Finset.card_range] at this
  omega
public noncomputable def walk (R : V → V → Prop) (a : V) (m : ℕ) : List V :=
  (List.range (m + 1)).map (it R a)
lemma walk_head? (R : V → V → Prop) (a : V) (m : ℕ) : (walk R a m).head? = some a := by
  rw [walk, List.range_succ_eq_map, List.map_cons, List.head?_cons, it_zero]
lemma walk_getLast? (R : V → V → Prop) (a : V) (m : ℕ) :
    (walk R a m).getLast? = some (it R a m) := by
  simp [walk, List.range_succ]
lemma walk_chain {R : V → V → Prop} {a : V} {m : ℕ} (hl : ∀ j < m, ∃ w, R (it R a j) w) :
    (walk R a m).IsChain R := by
  rw [walk, List.isChain_map]
  refine (List.isChain_range_succ _ _).2 fun j hj => ?_
  show R (it R a j) (it R a (j + 1))
  rw [it_succ]
  exact nx_spec (hl j hj)
lemma walk_nodup {R : V → V → Prop} {a : V} {m : ℕ}
    (hinj : ∀ j k, j ≤ m → k ≤ m → it R a j = it R a k → j = k) : (walk R a m).Nodup := by
  rw [walk]
  refine List.Nodup.map_on ?_ List.nodup_range
  intro j hj k hk h
  rw [List.mem_range] at hj hk
  exact hinj j k (by omega) (by omega) h
lemma mem_walk {R : V → V → Prop} {a : V} {m : ℕ} {x : V} :
    x ∈ walk R a m ↔ ∃ k ≤ m, it R a k = x := by
  rw [walk, List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    exact ⟨k, by omega, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, by rw [List.mem_range]; omega, rfl⟩
lemma getLast?_of_noOut {R : V → V → Prop} {x : V} (hno : ∀ w, ¬ R x w) :
    ∀ l : List V, l.IsChain R → x ∈ l → l.getLast? = some x := by
  intro l
  induction l with
  | nil => intro _ hx; simp at hx
  | cons a r ih =>
    intro hc hx
    cases r with
    | nil => rw [List.mem_singleton.1 hx]; simp
    | cons b r =>
      rw [List.isChain_cons_cons] at hc
      rw [List.getLast?_cons_cons]
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact absurd hc.1 (hno b)
      · exact ih hc.2 hx'
lemma mem_of_transGen {R : V → V → Prop} (hout : ∀ {u v w}, R u v → R u w → v = w) :
    ∀ (l : List V) (a : V), (a :: l).IsChain R → (∀ e ∈ (a :: l).getLast?, ∀ w, ¬ R e w) →
      ∀ y, Relation.TransGen R a y → y ∈ l := by
  intro l
  induction l with
  | nil =>
    intro a _ hlast y hy
    obtain ⟨z, haz, -⟩ := Relation.TransGen.head'_iff.1 hy
    exact absurd haz (hlast a (by simp) z)
  | cons b r ih =>
    intro a hc hlast y hy
    rw [List.isChain_cons_cons] at hc
    obtain ⟨z, haz, hzy⟩ := Relation.TransGen.head'_iff.1 hy
    have hzb : z = b := hout haz hc.1
    subst hzb
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 hzy with rfl | h
    · exact List.mem_cons.2 (Or.inl rfl)
    · refine List.mem_cons.2 (Or.inr (ih z hc.2 ?_ y h))
      intro e he
      exact hlast e (by rwa [List.getLast?_cons_cons])
end DLinkDg
namespace PDisc
variable {V : Type*} {n : ℕ}
open DLinkDg
theorem exists_linkage_of_digraph (D : PDisc V n) (R : V → V → Prop)
    (hadj : ∀ {u v}, R u v → D.Γ.adj u v)
    (hω : ∀ u, ¬ R u D.ω)
    (hout : ∀ {u v w}, R u v → R u w → v = w)
    (hin : ∀ {u v w}, R u w → R v w → u = v)
    (hbal : ∀ v, (∀ i, D.t i ≠ v) → ((∃ u, R u v) ↔ ∃ w, R v w))
    (hend : ∀ i, (∃ u, R u (D.t i)) → ∀ w, ¬ R (D.t i) w) :
    ∃ (Q : Pairing n) (L : D.Linkage Q),
      (∀ i, (∃ w, R (D.t i) w) → (L.path i).IsChain R ∧ ∃ u, R u (D.t (Q.π i))) ∧
      (∀ i, (∃ u, R u (D.t i)) → (L.path i).reverse.IsChain R ∧ ∃ w, R (D.t (Q.π i)) w) ∧
      (∀ i, (∀ w, ¬ R (D.t i) w) → (∀ u, ¬ R u (D.t i)) → Q.π i = i) := by
  have tmem : ∀ i, D.t i ∈ D.Γ.verts := fun i => D.Γ.adj_mem' (D.t_adj i)
  have tne : ∀ i, D.t i ≠ D.ω := fun i => (D.Γ.adj_ne (D.t_adj i)).symm
  have src_in : ∀ i, (∃ w, R (D.t i) w) → ∀ u, ¬ R u (D.t i) :=
    fun i h u hu => hend i ⟨u, hu⟩ _ h.choose_spec
  have snk_out : ∀ i, (∃ u, R u (D.t i)) → ¬ ∃ w, R (D.t i) w :=
    fun i h ⟨w, hw⟩ => hend i h w hw
  have endpt : ∀ v, (∃ u, R u v) → (¬ ∃ w, R v w) → ∃ j, D.t j = v := by
    intro v h1 h2
    by_contra h
    push_neg at h
    exact h2 ((hbal v h).1 h1)
  have startpt : ∀ v, (∃ w, R v w) → (¬ ∃ u, R u v) → ∃ j, D.t j = v := by
    intro v h1 h2
    by_contra h
    push_neg at h
    exact h2 ((hbal v h).2 h1)
  have hM : ∀ i, ∃ m, (∃ w, R (D.t i) w) →
      (∀ j < m, ∃ w, R (it R (D.t i) j) w) ∧ ¬ ∃ w, R (it R (D.t i) m) w := by
    intro i
    by_cases h : ∃ w, R (D.t i) w
    · have hs := it_stop (R := R) hadj hin (tmem i) (src_in i h)
      exact ⟨Nat.find hs, fun _ => ⟨fun j hj => not_not.1 (Nat.find_min hs hj), Nat.find_spec hs⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose M hM using hM
  have hMpos : ∀ i, (∃ w, R (D.t i) w) → 0 < M i := by
    intro i h
    rcases Nat.eq_zero_or_pos (M i) with h0 | h0
    · exfalso
      have := (hM i h).2
      rw [h0, it_zero] at this
      exact this h
    · exact h0
  have hMin : ∀ i, (∃ w, R (D.t i) w) → ∃ u, R u (it R (D.t i) (M i)) := by
    intro i h
    refine ⟨it R (D.t i) (M i - 1), ?_⟩
    have hpos := hMpos i h
    have := nx_spec ((hM i h).1 (M i - 1) (by omega))
    rwa [← it_succ, Nat.sub_add_cancel hpos] at this
  have hE : ∀ i, ∃ j, (∃ w, R (D.t i) w) → D.t j = it R (D.t i) (M i) := by
    intro i
    by_cases h : ∃ w, R (D.t i) w
    · obtain ⟨j, hj⟩ := endpt _ (hMin i h) (hM i h).2
      exact ⟨j, fun _ => hj⟩
    · exact ⟨i, fun h' => absurd h' h⟩
  choose E hE using hE
  have E_snk : ∀ i, (∃ w, R (D.t i) w) → ∃ u, R u (D.t (E i)) := by
    intro i h; rw [hE i h]; exact hMin i h
  have E_inj : ∀ i i', (∃ w, R (D.t i) w) → (∃ w, R (D.t i') w) → E i = E i' → i = i' := by
    intro i i' h h' he
    have heq : it R (D.t i) (M i) = it R (D.t i') (M i') := by rw [← hE i h, ← hE i' h', he]
    exact D.t_inj (it_eq (R := R) hin (src_in i h) (src_in i' h') (hM i h).1 (hM i' h').1 _ _
      le_rfl le_rfl
      heq).1
  have hadj' : ∀ {u v}, flip R u v → D.Γ.adj u v := fun h => D.Γ.adj_symm (hadj h)
  have hin' : ∀ {u v w}, flip R u w → flip R v w → u = v := fun h1 h2 => hout h1 h2
  have hM' : ∀ i, ∃ m, (∃ u, R u (D.t i)) →
      (∀ j < m, ∃ w, flip R (it (flip R) (D.t i) j) w) ∧
        ¬ ∃ w, flip R (it (flip R) (D.t i) m) w := by
    intro i
    by_cases h : ∃ u, R u (D.t i)
    · have hs := it_stop (R := flip R) hadj' hin' (tmem i) (fun u hu => hend i h u hu)
      exact ⟨Nat.find hs, fun _ => ⟨fun j hj => not_not.1 (Nat.find_min hs hj), Nat.find_spec hs⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose M' hM' using hM'
  have hM'pos : ∀ i, (∃ u, R u (D.t i)) → 0 < M' i := by
    intro i h
    rcases Nat.eq_zero_or_pos (M' i) with h0 | h0
    · exfalso
      have := (hM' i h).2
      rw [h0, it_zero] at this
      exact this h
    · exact h0
  have hM'out : ∀ i, (∃ u, R u (D.t i)) → ∃ w, R (it (flip R) (D.t i) (M' i)) w := by
    intro i h
    have hpos := hM'pos i h
    refine ⟨it (flip R) (D.t i) (M' i - 1), ?_⟩
    have := nx_spec ((hM' i h).1 (M' i - 1) (by omega))
    rw [← it_succ, Nat.sub_add_cancel hpos] at this
    exact this
  have hS : ∀ i, ∃ s, (∃ u, R u (D.t i)) → D.t s = it (flip R) (D.t i) (M' i) := by
    intro i
    by_cases h : ∃ u, R u (D.t i)
    · have hno : ¬ ∃ u, R u (it (flip R) (D.t i) (M' i)) := (hM' i h).2
      obtain ⟨s, hs⟩ := startpt _ (hM'out i h) hno
      exact ⟨s, fun _ => hs⟩
    · exact ⟨i, fun h' => absurd h' h⟩
  choose S hS using hS
  have S_src : ∀ j, (∃ u, R u (D.t j)) → ∃ w, R (D.t (S j)) w := by
    intro j h; rw [hS j h]; exact hM'out j h
  have hback : ∀ j, (∃ u, R u (D.t j)) → ∀ k, k ≤ M' j →
      it R (D.t (S j)) k = it (flip R) (D.t j) (M' j - k) := by
    intro j h k
    induction k with
    | zero => intro _; rw [it_zero, Nat.sub_zero]; exact hS j h
    | succ k ih =>
      intro hk
      rw [it_succ, ih (by omega)]
      have hr := nx_spec ((hM' j h).1 (M' j - (k + 1)) (by omega))
      rw [← it_succ, show M' j - (k + 1) + 1 = M' j - k by omega] at hr
      have hr' : R (it (flip R) (D.t j) (M' j - k)) (it (flip R) (D.t j) (M' j - (k + 1))) := hr
      exact hout (nx_spec ⟨_, hr'⟩) hr'
  have S_E : ∀ j, (∃ u, R u (D.t j)) → E (S j) = j := by
    intro j h
    have hsrc := S_src j h
    have hlive : ∀ k < M' j, ∃ w, R (it R (D.t (S j)) k) w := by
      intro k hk
      rw [hback j h k hk.le]
      have := nx_spec ((hM' j h).1 (M' j - (k + 1)) (by omega))
      rw [← it_succ, show M' j - (k + 1) + 1 = M' j - k by omega] at this
      exact ⟨it (flip R) (D.t j) (M' j - (k + 1)), this⟩
    have hstopj : ¬ ∃ w, R (it R (D.t (S j)) (M' j)) w := by
      rw [hback j h _ le_rfl, Nat.sub_self, it_zero]; exact snk_out j h
    have hMeq : M (S j) = M' j := by
      rcases lt_trichotomy (M (S j)) (M' j) with hlt | heq | hgt
      · exact absurd (hlive _ hlt) (hM (S j) hsrc).2
      · exact heq
      · exact absurd ((hM (S j) hsrc).1 _ hgt) hstopj
    apply D.t_inj
    rw [hE (S j) hsrc, hMeq, hback j h _ le_rfl, Nat.sub_self, it_zero]
  have ES : ∀ i, (∃ w, R (D.t i) w) → S (E i) = i := by
    intro i h
    have hs := E_snk i h
    exact E_inj _ _ (S_src _ hs) h (S_E _ hs)
  obtain ⟨πQ, hπs, hπk, hπo⟩ : ∃ f : Fin n → Fin n, (∀ i, (∃ w, R (D.t i) w) → f i = E i) ∧
      (∀ i, (¬ ∃ w, R (D.t i) w) → (∃ u, R u (D.t i)) → f i = S i) ∧
      (∀ i, (¬ ∃ w, R (D.t i) w) → (¬ ∃ u, R u (D.t i)) → f i = i) := by
    refine ⟨fun i => if (∃ w, R (D.t i) w) then E i else if (∃ u, R u (D.t i)) then S i else i,
      ?_, ?_, ?_⟩
    · intro i h; simp [h]
    · intro i h1 h2; simp [h1, h2]
    · intro i h1 h2; simp [h1, h2]
  have hinv : ∀ i, πQ (πQ i) = i := by
    intro i
    by_cases h1 : ∃ w, R (D.t i) w
    · rw [hπs i h1]
      have hs := E_snk i h1
      rw [hπk _ (snk_out _ hs) hs, ES i h1]
    · by_cases h2 : ∃ u, R u (D.t i)
      · rw [hπk i h1 h2, hπs _ (S_src i h2), S_E i h2]
      · rw [hπo i h1 h2, hπo i h1 h2]
  obtain ⟨Q, hQ⟩ : ∃ Q : Pairing n, ∀ i, Q.π i = πQ i := ⟨⟨πQ, hinv⟩, fun _ => rfl⟩
  obtain ⟨path, hps, hpk, hpo⟩ : ∃ p : Fin n → List V,
      (∀ i, (∃ w, R (D.t i) w) → p i = walk R (D.t i) (M i)) ∧
      (∀ i, (¬ ∃ w, R (D.t i) w) → (∃ u, R u (D.t i)) →
        p i = (walk R (D.t (S i)) (M (S i))).reverse) ∧
      (∀ i, (¬ ∃ w, R (D.t i) w) → (¬ ∃ u, R u (D.t i)) → p i = [D.t i]) := by
    refine ⟨fun i => if (∃ w, R (D.t i) w) then walk R (D.t i) (M i) else
      if (∃ u, R u (D.t i)) then (walk R (D.t (S i)) (M (S i))).reverse else [D.t i], ?_, ?_, ?_⟩
    · intro i h; simp [h]
    · intro i h1 h2; simp [h1, h2]
    · intro i h1 h2; simp [h1, h2]
  have W_path : ∀ s, (∃ w, R (D.t s) w) →
      D.Γ.IsPathFT (walk R (D.t s) (M s)) (D.t s) (D.t (E s)) := by
    intro s h
    have hl := (hM s h).1
    refine ⟨⟨?_, ?_, ?_, ?_⟩, walk_head? _ _ _, ?_⟩
    · intro he
      have := walk_head? R (D.t s) (M s)
      rw [he] at this
      simp at this
    · exact (walk_chain hl).imp fun _ _ h => hadj h
    · exact walk_nodup fun j k hj hk he =>
        (it_eq (R := R) hin (src_in s h) (src_in s h) hl hl j k hj hk he).2
    · intro x hx
      obtain ⟨k, hk, rfl⟩ := mem_walk.1 hx
      exact it_mem (R := R) hadj (tmem s) k (fun j hj => hl j (by omega))
    · rw [walk_getLast?, hE s h]
  have W_avoid : ∀ s, (∃ w, R (D.t s) w) → D.ω ∉ walk R (D.t s) (M s) := by
    intro s h hω'
    obtain ⟨k, hk, hkx⟩ := mem_walk.1 hω'
    cases k with
    | zero => rw [it_zero] at hkx; exact tne s hkx
    | succ k =>
      have := nx_spec ((hM s h).1 k (by omega))
      rw [← it_succ, hkx] at this
      exact hω _ this
  have W_meet : ∀ s s', (∃ w, R (D.t s) w) → (∃ w, R (D.t s') w) → ∀ k k', k ≤ M s → k' ≤ M s' →
      it R (D.t s) k = it R (D.t s') k' → s = s' := fun s s' h h' k k' hk hk' he =>
    D.t_inj (it_eq (R := R) hin (src_in s h) (src_in s' h') (hM s h).1 (hM s' h').1 k k' hk hk' he).1
  have W_iso : ∀ s j, (∃ w, R (D.t s) w) → (¬ ∃ w, R (D.t j) w) → (¬ ∃ u, R u (D.t j)) →
      ∀ k ≤ M s, it R (D.t s) k ≠ D.t j := by
    intro s j h hj1 hj2 k hk he
    cases k with
    | zero =>
      rw [it_zero] at he
      obtain rfl := D.t_inj he
      exact hj1 h
    | succ k =>
      have := nx_spec ((hM s h).1 k (by omega))
      rw [← it_succ, he] at this
      exact hj2 ⟨_, this⟩
  have hmem : ∀ i x, x ∈ path i →
      (∃ s, (∃ w, R (D.t s) w) ∧ (s = i ∨ s = πQ i) ∧ ∃ k ≤ M s, it R (D.t s) k = x) ∨
      ((¬ ∃ w, R (D.t i) w) ∧ (¬ ∃ u, R u (D.t i)) ∧ x = D.t i) := by
    intro i x hx
    by_cases h1 : ∃ w, R (D.t i) w
    · rw [hps i h1] at hx
      exact Or.inl ⟨i, h1, Or.inl rfl, mem_walk.1 hx⟩
    · by_cases h2 : ∃ u, R u (D.t i)
      · rw [hpk i h1 h2, List.mem_reverse] at hx
        exact Or.inl ⟨S i, S_src i h2, Or.inr (hπk i h1 h2).symm, mem_walk.1 hx⟩
      · rw [hpo i h1 h2, List.mem_singleton] at hx
        exact Or.inr ⟨h1, h2, hx⟩
  have f1 : ∀ i, D.Γ.IsPathFT (path i) (D.t i) (D.t (Q.π i)) := by
    intro i
    rw [hQ]
    by_cases h1 : ∃ w, R (D.t i) w
    · rw [hps i h1, hπs i h1]; exact W_path i h1
    · by_cases h2 : ∃ u, R u (D.t i)
      · rw [hpk i h1 h2, hπk i h1 h2]
        have := (W_path (S i) (S_src i h2)).reverse
        rwa [S_E i h2] at this
      · rw [hpo i h1 h2, hπo i h1 h2]
        exact PGraph.isPathFT_singleton (tmem i)
  have f2 : ∀ i, path (Q.π i) = (path i).reverse := by
    intro i
    rw [hQ]
    by_cases h1 : ∃ w, R (D.t i) w
    · have hs := E_snk i h1
      rw [hπs i h1, hpk _ (snk_out _ hs) hs, ES i h1, hps i h1]
    · by_cases h2 : ∃ u, R u (D.t i)
      · rw [hπk i h1 h2, hps _ (S_src i h2), hpk i h1 h2, List.reverse_reverse]
      · rw [hπo i h1 h2, hpo i h1 h2, List.reverse_singleton]
  have f3 : ∀ i, D.ω ∉ path i := by
    intro i
    by_cases h1 : ∃ w, R (D.t i) w
    · rw [hps i h1]; exact W_avoid i h1
    · by_cases h2 : ∃ u, R u (D.t i)
      · rw [hpk i h1 h2, List.mem_reverse]; exact W_avoid _ (S_src i h2)
      · rw [hpo i h1 h2, List.mem_singleton]; exact (tne i).symm
  have f4 : ∀ i j, j ≠ i → j ≠ Q.π i → List.Disjoint (path i) (path j) := by
    intro i j hji hjπ
    rw [hQ] at hjπ
    intro x hxi hxj
    rcases hmem i x hxi with ⟨s, hs, hsi, k, hk, hkx⟩ | ⟨hi1, hi2, hxi'⟩ <;>
      rcases hmem j x hxj with ⟨s', hs', hsj, k', hk', hkx'⟩ | ⟨hj1, hj2, hxj'⟩
    · have hss := W_meet s s' hs hs' k k' hk hk' (hkx.trans hkx'.symm)
      rcases hsi with hsi | hsi <;> rcases hsj with hsj | hsj
      · exact hji (hsj.symm.trans (hss.symm.trans hsi))
      · have e : πQ j = i := hsj.symm.trans (hss.symm.trans hsi)
        apply hjπ
        rw [← e, hinv]
      · exact hjπ (hsj.symm.trans (hss.symm.trans hsi))
      · have e : πQ j = πQ i := hsj.symm.trans (hss.symm.trans hsi)
        apply hji
        have e2 := congrArg πQ e
        rwa [hinv, hinv] at e2
    · exact W_iso s j hs hj1 hj2 k hk (hkx.trans hxj')
    · exact W_iso s' i hs' hi1 hi2 k' hk' (hkx'.trans hxi')
    · exact hji (D.t_inj (hxj'.symm.trans hxi'))
  have c1 : ∀ i, (∃ w, R (D.t i) w) → (path i).IsChain R ∧ ∃ u, R u (D.t (Q.π i)) := by
    intro i h1
    rw [hQ, hps i h1, hπs i h1]
    exact ⟨walk_chain (hM i h1).1, E_snk i h1⟩
  have c2 : ∀ i, (∃ u, R u (D.t i)) → (path i).reverse.IsChain R ∧ ∃ w, R (D.t (Q.π i)) w := by
    intro i h2
    have h1 : ¬ ∃ w, R (D.t i) w := snk_out i h2
    rw [hQ, hpk i h1 h2, hπk i h1 h2, List.reverse_reverse]
    exact ⟨walk_chain (hM _ (S_src i h2)).1, S_src i h2⟩
  have c3 : ∀ i, (∀ w, ¬ R (D.t i) w) → (∀ u, ¬ R u (D.t i)) → Q.π i = i := by
    intro i h1 h2
    rw [hQ]
    exact hπo i (fun ⟨w, hw⟩ => h1 w hw) (fun ⟨u, hu⟩ => h2 u hu)
  exact ⟨Q, ⟨path, f1, f2, f3, f4⟩, c1, c2, c3⟩
end PDisc
end GNW
end

-- === MOD 230: GNW.TorusFiveDiscWFlip ===
section
namespace GNW.FiveFlip
variable {V : Type*}
public def flipR (E : V → V → Prop) (u v : ℕ → V) (t : ℕ) (a b : V) : Prop :=
  (E a b ∧ ∀ j < t, a ≠ u j) ∨ ∃ j < t, a = u (j + 1) ∧ b = v j ∧ u (j + 1) ≠ v j
variable {E : V → V → Prop} {u v : ℕ → V} {t : ℕ}
  (hout : ∀ a b c, E a b → E a c → b = c)
  (hin : ∀ a b c, E a c → E b c → a = b)
  (hE : ∀ j ≤ t, E (u j) (v j))
  (hu : ∀ i ≤ t, ∀ j ≤ t, u i = u j → i = j)
include hin hE hu in
lemma v_inj {i j : ℕ} (hi : i ≤ t) (hj : j ≤ t) (h : v i = v j) : i = j :=
  hu i hi j hj (hin _ _ _ (hE i hi) (h ▸ hE j hj))
include hout hin hE hu in
lemma flip_in_iff (c : V) :
    (∃ x, flipR E u v t x c) ↔ (∃ x, E x c) ∧ ¬ ∃ j < t, c = v j ∧ u (j + 1) = v j := by
  constructor
  · rintro ⟨x, ⟨hxc, hx⟩ | ⟨j, hj, rfl, rfl, hne⟩⟩
    · refine ⟨⟨x, hxc⟩, ?_⟩
      rintro ⟨j, hj, rfl, -⟩
      exact hx j hj (hin _ _ _ hxc (hE j hj.le))
    · refine ⟨⟨u j, hE j hj.le⟩, ?_⟩
      rintro ⟨j', hj', he, hl⟩
      have := v_inj hin hE hu hj.le hj'.le he
      subst this
      exact hne hl
  · rintro ⟨⟨x, hxc⟩, hnl⟩
    by_cases hx : ∀ j < t, x ≠ u j
    · exact ⟨x, Or.inl ⟨hxc, hx⟩⟩
    · push_neg at hx
      obtain ⟨j, hj, rfl⟩ := hx
      have hc : c = v j := hout _ _ _ hxc (hE j hj.le)
      subst hc
      exact ⟨u (j + 1), Or.inr ⟨j, hj, rfl, rfl, fun h => hnl ⟨j, hj, rfl, h⟩⟩⟩
include hE hu in
lemma flip_out_iff (ht : 1 ≤ t) (a : V) :
    (∃ w, flipR E u v t a w) ↔
      (∃ w, E a w) ∧ a ≠ u 0 ∧ ¬ ∃ j, j + 1 < t ∧ a = u (j + 1) ∧ u (j + 1) = v j := by
  constructor
  · rintro ⟨w, ⟨haw, ha⟩ | ⟨j, hj, rfl, rfl, hne⟩⟩
    · refine ⟨⟨w, haw⟩, ha 0 (by omega), ?_⟩
      rintro ⟨j, hj, rfl, -⟩
      exact ha (j + 1) hj rfl
    · refine ⟨⟨v (j + 1), hE (j + 1) (by omega)⟩, fun h => ?_, ?_⟩
      · have := hu (j + 1) (by omega) 0 (by omega) h
        omega
      · rintro ⟨j', hj', he, hl⟩
        have := hu (j + 1) (by omega) (j' + 1) (by omega) he
        have hjj : j = j' := by omega
        subst hjj
        exact hne hl
  · rintro ⟨⟨w, haw⟩, ha0, hnl⟩
    by_cases ha : ∀ j < t, a ≠ u j
    · exact ⟨w, Or.inl ⟨haw, ha⟩⟩
    · push_neg at ha
      obtain ⟨i, hi, rfl⟩ := ha
      have hi0 : i ≠ 0 := fun h => ha0 (by rw [h])
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      exact ⟨v j, Or.inr ⟨j, by omega, rfl, rfl, fun h => hnl ⟨j, hi, rfl, h⟩⟩⟩
include hout hin hE hu in
lemma flip_in_unique {a b c : V} (ha : flipR E u v t a c) (hb : flipR E u v t b c) : a = b := by
  rcases ha with ⟨hac, ha⟩ | ⟨j, hj, rfl, rfl, -⟩ <;>
    rcases hb with ⟨hbc, hb⟩ | ⟨j', hj', rfl, hc, -⟩
  · exact hin _ _ _ hac hbc
  · exact absurd (hin _ _ _ hac (hc ▸ hE j' hj'.le)) (ha j' hj')
  · exact absurd (hin _ _ _ hbc (hE j hj.le)) (hb j hj)
  · rw [v_inj hin hE hu hj.le hj'.le hc]
include hout hE hu in
lemma flip_out_unique {a b c : V} (hb : flipR E u v t a b) (hc : flipR E u v t a c) :
    b = c ∨ (a = u t ∧ ((b = v t ∧ c = v (t - 1)) ∨ (b = v (t - 1) ∧ c = v t))) := by
  rcases hb with ⟨hab, ha⟩ | ⟨j, hj, rfl, rfl, -⟩ <;>
    rcases hc with ⟨hac, ha'⟩ | ⟨j', hj', he, rfl, -⟩
  · exact Or.inl (hout _ _ _ hab hac)
  · have ht : j' + 1 = t := by
      by_contra hne
      exact ha (j' + 1) (by omega) he
    subst ht
    exact Or.inr ⟨he, Or.inl ⟨hout _ _ _ hab (he ▸ hE (j' + 1) le_rfl), by simp⟩⟩
  · have ht : j + 1 = t := by
      by_contra hne
      exact ha' (j + 1) (by omega) rfl
    subst ht
    exact Or.inr ⟨rfl, Or.inr ⟨by simp, hout _ _ _ hac (hE (j + 1) le_rfl)⟩⟩
  · have := hu (j + 1) (by omega) (j' + 1) (by omega) he
    have hjj : j = j' := by omega
    subst hjj
    exact Or.inl rfl
include hout hin hE hu in
lemma flip_bal (ht : 1 ≤ t) {a : V} (ha0 : a ≠ u 0) (hat : a ≠ u t)
    (hbal : (∃ x, E x a) ↔ ∃ w, E a w) :
    (∃ x, flipR E u v t x a) ↔ ∃ w, flipR E u v t a w := by
  rw [flip_in_iff hout hin hE hu, flip_out_iff hE hu ht, hbal]
  have hL : (∃ j < t, a = v j ∧ u (j + 1) = v j) ↔
      ∃ j, j + 1 < t ∧ a = u (j + 1) ∧ u (j + 1) = v j := by
    constructor
    · rintro ⟨j, hj, rfl, hl⟩
      refine ⟨j, ?_, hl.symm, hl⟩
      by_contra h
      have : j + 1 = t := by omega
      subst this
      exact hat hl.symm
    · rintro ⟨j, hj, rfl, hl⟩
      exact ⟨j, by omega, hl, hl⟩
  rw [hL]
  tauto
include hout hin hE hu in
lemma flip_end (ht : 1 ≤ t) {c : V} (hend : (∃ x, E x c) → ∀ w, ¬ E c w)
    (hc : ∃ x, flipR E u v t x c) (w : V) : ¬ flipR E u v t c w := by
  intro hcw
  have h1 := ((flip_in_iff hout hin hE hu c).1 hc).1
  have h2 := ((flip_out_iff hE hu ht c).1 ⟨w, hcw⟩).1
  obtain ⟨w', hw'⟩ := h2
  exact hend h1 w' hw'
include hout hin hE hu in
lemma flip_u0 (ht : 1 ≤ t) (hx : ∀ x, ¬ E x (u 0)) :
    (∀ w, ¬ flipR E u v t (u 0) w) ∧ ∀ x, ¬ flipR E u v t x (u 0) := by
  refine ⟨fun w hw => ((flip_out_iff hE hu ht (u 0)).1 ⟨w, hw⟩).2.1 rfl, fun x hx' => ?_⟩
  obtain ⟨⟨y, hy⟩, -⟩ := (flip_in_iff hout hin hE hu (u 0)).1 ⟨x, hx'⟩
  exact hx y hy
include hout hin hE hu in
lemma flip_ut (ht : 1 ≤ t) (hy : ∀ x, ¬ E x (u t)) :
    (∀ x, ¬ flipR E u v t x (u t)) ∧ flipR E u v t (u t) (v t) ∧
      flipR E u v t (u t) (v (t - 1)) ∧ v t ≠ v (t - 1) ∧
      ∀ w, flipR E u v t (u t) w → w = v t ∨ w = v (t - 1) := by
  have hne_u : ∀ j < t, u t ≠ u j := fun j hj h => by
    have := hu t le_rfl j hj.le h
    omega
  have hloop : u (t - 1 + 1) ≠ v (t - 1) := by
    rw [show t - 1 + 1 = t by omega]
    intro h
    exact hy (u (t - 1)) (h ▸ hE (t - 1) (by omega))
  have h1 : flipR E u v t (u t) (v t) := Or.inl ⟨hE t le_rfl, hne_u⟩
  have h2 : flipR E u v t (u t) (v (t - 1)) :=
    Or.inr ⟨t - 1, by omega, by rw [show t - 1 + 1 = t by omega], rfl, hloop⟩
  refine ⟨fun x hx => ?_, h1, h2, fun h => ?_, fun w hw => ?_⟩
  · obtain ⟨⟨y, hy'⟩, -⟩ := (flip_in_iff hout hin hE hu (u t)).1 ⟨x, hx⟩
    exact hy y hy'
  · have := v_inj hin hE hu le_rfl (by omega) h
    omega
  · rcases flip_out_unique hout hE hu hw h1 with h | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact Or.inl h
    · rcases flip_out_unique hout hE hu hw h2 with h' | ⟨-, ⟨h', -⟩ | ⟨h', -⟩⟩
      · exact Or.inr h'
      · exact Or.inl h'
      · exact Or.inr h'
    · exact Or.inr h
end GNW.FiveFlip
end

-- === MOD 231: GNW.DiscSplitEnd ===
section
open Classical
namespace GNW
namespace PDisc
variable {V : Type*} {n : ℕ} (D : PDisc V n) (j : Fin n)
public def spoke (i : ℕ) : V := (D.Γ.rot (D.t j))^[i] D.ω
public def SplitOK (p : ℕ) : Prop := 1 ≤ p ∧ ∀ i, 1 ≤ i → i ≤ p + 1 → D.spoke j i ≠ D.ω
public def InA (p : ℕ) (x : V) : Prop := ∃ i, 1 ≤ i ∧ i ≤ p ∧ D.spoke j i = x
public def InB (p : ℕ) (x : V) : Prop := D.Γ.adj (D.t j) x ∧ x ≠ D.ω ∧ ¬ D.InA j p x
public def splitProj : Option V → V
  | none => D.t j
  | some v => v
public noncomputable def splitSide (p : ℕ) (z : V) : Option V :=
  if D.InB j p z then none else some (D.t j)
public def splitAdj (p : ℕ) (x y : Option V) : Prop :=
  D.Γ.adj (D.splitProj j x) (D.splitProj j y) ∧
    (D.splitProj j x = D.t j → D.splitProj j y ≠ D.ω → x = D.splitSide j p (D.splitProj j y)) ∧
    (D.splitProj j y = D.t j → D.splitProj j x ≠ D.ω → y = D.splitSide j p (D.splitProj j x))
public noncomputable def splitRot (p : ℕ) : Option V → Option V → Option V
  | none, y => if D.splitProj j y = D.ω then some (D.spoke j (p + 1))
      else some (D.Γ.rot (D.t j) (D.splitProj j y))
  | some w, y =>
    if w = D.ω then (if y = some (D.t j) then none else some (D.Γ.rot D.ω (D.splitProj j y)))
    else if w = D.t j then
      (if D.splitProj j y = D.spoke j p then some D.ω else some (D.Γ.rot (D.t j) (D.splitProj j y)))
    else if D.Γ.rot w (D.splitProj j y) = D.t j then D.splitSide j p w
    else some (D.Γ.rot w (D.splitProj j y))
public def splitIdx (i : Fin (n + 1)) : Fin n :=
  ⟨if i.val ≤ j.val then i.val else i.val - 1, by
    have := i.isLt; have := j.isLt; split_ifs <;> omega⟩
public noncomputable def splitT (i : Fin (n + 1)) : Option V :=
  if i.val = j.val + 1 then none else some (D.t (splitIdx j i))
public noncomputable def splitLift (p : ℕ) (w z : V) : Option V :=
  if z = D.t j then D.splitSide j p w else some z
public def splitE (p : ℕ) (E' : Option V → Option V → Prop) (u v : V) : Prop :=
  if (u = D.t j ∧ v = D.ω) ∨ (u = D.ω ∧ v = D.t j) then
    ¬ (E' (some (D.t j)) (some D.ω) ↔ E' none (some D.ω))
  else E' (D.splitLift j p v u) (D.splitLift j p u v)
public noncomputable def splitS (p : ℕ) (s : V → V → Bool) (x y : Option V) : Bool :=
  if (x = some (D.t j) ∧ y = some D.ω) ∨ (x = some D.ω ∧ y = none) then s (D.spoke j p) (D.t j)
  else s (D.splitProj j x) (D.splitProj j y)
section spokes
variable {D j}
lemma sp_t_ne_ω : D.t j ≠ D.ω := by
  intro h
  have := D.t_adj j
  rw [h] at this
  exact D.Γ.adj_irrefl _ this
lemma sp_tk_ne_ω (k : Fin n) : D.t k ≠ D.ω := by
  intro h
  have := D.t_adj k
  rw [h] at this
  exact D.Γ.adj_irrefl _ this
lemma sp_adj_tω : D.Γ.adj (D.t j) D.ω := D.Γ.adj_symm (D.t_adj j)
lemma sp_ne_t_of_adj {v : V} (h : D.Γ.adj (D.t j) v) : v ≠ D.t j := (D.Γ.adj_ne h).symm
lemma spoke_zero : D.spoke j 0 = D.ω := rfl
lemma spoke_succ (i : ℕ) : D.spoke j (i + 1) = D.Γ.rot (D.t j) (D.spoke j i) :=
  Function.iterate_succ_apply' _ _ _
lemma spoke_adj (i : ℕ) : D.Γ.adj (D.t j) (D.spoke j i) := D.Γ.rot_iterate_adj sp_adj_tω i
lemma spoke_ne_t (i : ℕ) : D.spoke j i ≠ D.t j := sp_ne_t_of_adj (spoke_adj i)
lemma spoke_add (i k : ℕ) : (D.Γ.rot (D.t j))^[k] (D.spoke j i) = D.spoke j (i + k) := by
  unfold spoke; rw [← Function.iterate_add_apply, Nat.add_comm k i]
lemma spoke_period_ex : ∃ d, 0 < d ∧ D.spoke j d = D.ω := D.Γ.rot_period sp_adj_tω
end spokes
public noncomputable def spokeN : ℕ := Nat.find (spoke_period_ex (D := D) (j := j))
section spokes2
variable {D j}
lemma spokeN_pos : 0 < D.spokeN j := (Nat.find_spec (spoke_period_ex (D := D) (j := j))).1
lemma spoke_spokeN : D.spoke j (D.spokeN j) = D.ω :=
  (Nat.find_spec (spoke_period_ex (D := D) (j := j))).2
lemma spoke_ne_ω {i : ℕ} (h0 : 0 < i) (hi : i < D.spokeN j) : D.spoke j i ≠ D.ω :=
  fun h => Nat.find_min (spoke_period_ex (D := D) (j := j)) hi ⟨h0, h⟩
lemma spoke_mul_add (q r : ℕ) : D.spoke j (D.spokeN j * q + r) = D.spoke j r := by
  have hN : (D.Γ.rot (D.t j))^[D.spokeN j] D.ω = D.ω := spoke_spokeN
  show (D.Γ.rot (D.t j))^[D.spokeN j * q + r] D.ω = (D.Γ.rot (D.t j))^[r] D.ω
  rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_mul, Function.iterate_fixed hN]
lemma spoke_mod (i : ℕ) : D.spoke j (i % D.spokeN j) = D.spoke j i := by
  conv_rhs => rw [← Nat.div_add_mod i (D.spokeN j)]
  rw [spoke_mul_add]
lemma spoke_inj_lt {i k : ℕ} (hi : i < D.spokeN j) (hk : k < D.spokeN j)
    (h : D.spoke j i = D.spoke j k) : i = k := by
  wlog hik : i ≤ k generalizing i k
  · exact (this hk hi h.symm (by omega)).symm
  have h2 : (D.Γ.rot (D.t j))^[i] D.ω = (D.Γ.rot (D.t j))^[i] (D.spoke j (k - i)) := by
    rw [spoke_add, Nat.sub_add_cancel hik]; exact h
  have h3 := D.Γ.rot_iterate_inj sp_adj_tω (spoke_adj (k - i)) i h2
  by_contra hne
  exact spoke_ne_ω (D := D) (j := j) (i := k - i) (by omega) (by omega) h3.symm
lemma exists_spoke_lt {x : V} (hx : D.Γ.adj (D.t j) x) :
    ∃ i, i < D.spokeN j ∧ D.spoke j i = x := by
  obtain ⟨m, hm⟩ := D.Γ.rot_orbit sp_adj_tω hx
  exact ⟨m % D.spokeN j, Nat.mod_lt _ spokeN_pos, by rw [spoke_mod]; exact hm⟩
end spokes2
lemma sp_orbit_cover {α : Type*} (f : α → α) (o : α) {N : ℕ} (hN0 : 0 < N) (hN : f^[N] o = o)
    {u w : α} (hu : ∃ i, f^[i] o = u) (hw : ∃ i, f^[i] o = w) : ∃ k, f^[k] u = w := by
  obtain ⟨i, rfl⟩ := hu
  obtain ⟨i', rfl⟩ := hw
  have hfix : f^[N * i] o = o := by rw [Function.iterate_mul, Function.iterate_fixed hN]
  have hle : i ≤ N * i := Nat.le_mul_of_pos_left i hN0
  refine ⟨N * i - i + i', ?_⟩
  rw [← Function.iterate_add_apply]
  generalize N * i = M at hfix hle ⊢
  rw [show M - i + i' + i = i' + M by omega, Function.iterate_add_apply, hfix]
section sectors
variable {D j} {p : ℕ}
lemma inA_adj {x : V} (h : D.InA j p x) : D.Γ.adj (D.t j) x := by
  obtain ⟨i, -, -, rfl⟩ := h; exact spoke_adj i
lemma SplitOK.lt_N (hp : D.SplitOK j p) : p + 1 < D.spokeN j := by
  by_contra hc
  exact hp.2 (D.spokeN j) spokeN_pos (by omega) spoke_spokeN
lemma inA_ne_ω (hp : D.SplitOK j p) {x : V} (h : D.InA j p x) : x ≠ D.ω := by
  obtain ⟨i, hi1, hip, rfl⟩ := h; exact hp.2 i hi1 (by omega)
lemma spoke_inA {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ p) : D.InA j p (D.spoke j i) := ⟨i, h1, hi, rfl⟩
lemma not_inA_spoke (hp : D.SplitOK j p) {i : ℕ} (hi : p < i) (hiN : i < D.spokeN j) :
    ¬ D.InA j p (D.spoke j i) := by
  rintro ⟨k, hk1, hkp, hk⟩
  have := spoke_inj_lt (D := D) (j := j) (by have := hp.lt_N; omega) hiN hk
  omega
lemma spoke_inB (hp : D.SplitOK j p) {i : ℕ} (hi : p < i) (hiN : i < D.spokeN j) :
    D.InB j p (D.spoke j i) :=
  ⟨spoke_adj i, spoke_ne_ω (by omega) hiN, not_inA_spoke hp hi hiN⟩
lemma spoke_succ_inB (hp : D.SplitOK j p) : D.InB j p (D.spoke j (p + 1)) :=
  spoke_inB hp (by omega) hp.lt_N
lemma inB_spoke (hp : D.SplitOK j p) {x : V} (h : D.InB j p x) :
    ∃ i, p < i ∧ i < D.spokeN j ∧ D.spoke j i = x := by
  obtain ⟨hadj, hω, hA⟩ := h
  obtain ⟨i, hiN, rfl⟩ := exists_spoke_lt hadj
  refine ⟨i, ?_, hiN, rfl⟩
  by_contra hle
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · exact hω (by rw [h0]; rfl)
  · exact hA ⟨i, h0, by omega, rfl⟩
lemma inA_or_inB {x : V} (hx : D.Γ.adj (D.t j) x) (hxω : x ≠ D.ω) :
    D.InA j p x ∨ D.InB j p x := by
  by_cases h : D.InA j p x
  · exact Or.inl h
  · exact Or.inr ⟨hx, hxω, h⟩
lemma not_inB_of_inA {x : V} (h : D.InA j p x) : ¬ D.InB j p x := fun hB => hB.2.2 h
lemma rot_t_ne_ω_of_A (hp : D.SplitOK j p) {v : V} (hv : v = D.ω ∨ D.InA j p v)
    (hvp : v ≠ D.spoke j p) : D.Γ.rot (D.t j) v ≠ D.ω := by
  intro hr
  rcases hv with rfl | ⟨i, hi1, hip, rfl⟩
  · exact hp.2 1 le_rfl (by omega) hr
  · have hip' : i < p := lt_of_le_of_ne hip (fun e => hvp (by rw [e]))
    rw [← spoke_succ] at hr
    exact hp.2 (i + 1) (by omega) (by omega) hr
theorem exists_splitOK {a b : V} (ha : D.Γ.adj (D.t j) a) (hb : D.Γ.adj (D.t j) b)
    (haω : a ≠ D.ω) (hbω : b ≠ D.ω) (hab : a ≠ b) :
    ∃ p, D.SplitOK j p ∧ ((D.InA j p a ∧ D.InB j p b) ∨ (D.InA j p b ∧ D.InB j p a)) := by
  obtain ⟨ia, hia, rfl⟩ := exists_spoke_lt ha
  obtain ⟨ib, hib, rfl⟩ := exists_spoke_lt hb
  have hia0 : 0 < ia := Nat.pos_of_ne_zero (fun h => haω (by rw [h]; rfl))
  have hib0 : 0 < ib := Nat.pos_of_ne_zero (fun h => hbω (by rw [h]; rfl))
  have hne : ia ≠ ib := fun h => hab (by rw [h])
  have key : ∀ x y, 0 < x → x < y → y < D.spokeN j →
      D.SplitOK j x ∧ D.InA j x (D.spoke j x) ∧ D.InB j x (D.spoke j y) := by
    intro x y hx hxy hy
    have hok : D.SplitOK j x := ⟨hx, fun i hi1 hi2 => spoke_ne_ω (by omega) (by omega)⟩
    exact ⟨hok, ⟨x, hx, le_rfl, rfl⟩, spoke_inB hok hxy hy⟩
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨h1, h2, h3⟩ := key ia ib hia0 h hib
    exact ⟨ia, h1, Or.inl ⟨h2, h3⟩⟩
  · obtain ⟨h1, h2, h3⟩ := key ib ia hib0 h hia
    exact ⟨ib, h1, Or.inr ⟨h2, h3⟩⟩
end sectors
section adj
variable {D j} {p : ℕ}
@[simp] lemma splitProj_none : D.splitProj j none = D.t j := rfl
@[simp] lemma splitProj_some (v : V) : D.splitProj j (some v) = v := rfl
lemma splitProj_eq_t_iff {x : Option V} :
    D.splitProj j x = D.t j ↔ x = none ∨ x = some (D.t j) := by
  cases x with
  | none => simp
  | some v => simp
lemma splitProj_eq_some {x : Option V} {v : V} (h : D.splitProj j x = v) (hv : v ≠ D.t j) :
    x = some v := by
  cases x with
  | none => exact absurd h.symm hv
  | some w => exact congrArg some h
lemma splitProj_eq_ω {x : Option V} (h : D.splitProj j x = D.ω) : x = some D.ω :=
  splitProj_eq_some h sp_t_ne_ω.symm
lemma splitProj_side (z : V) : D.splitProj j (D.splitSide j p z) = D.t j := by
  unfold splitSide; split_ifs <;> rfl
lemma splitSide_of_inB {z : V} (h : D.InB j p z) : D.splitSide j p z = none := if_pos h
lemma splitSide_of_not_inB {z : V} (h : ¬ D.InB j p z) : D.splitSide j p z = some (D.t j) :=
  if_neg h
lemma splitProj_lift (w z : V) : D.splitProj j (D.splitLift j p w z) = z := by
  unfold splitLift; split_ifs with h
  · rw [splitProj_side, h]
  · rfl
lemma splitLift_of_ne {w z : V} (h : z ≠ D.t j) : D.splitLift j p w z = some z := if_neg h
lemma splitLift_t (w : V) : D.splitLift j p w (D.t j) = D.splitSide j p w := if_pos rfl
lemma splitAdj_symm {x y : Option V} (h : D.splitAdj j p x y) : D.splitAdj j p y x :=
  ⟨D.Γ.adj_symm h.1, h.2.2, h.2.1⟩
lemma splitAdj_proj {x y : Option V} (h : D.splitAdj j p x y) :
    D.Γ.adj (D.splitProj j x) (D.splitProj j y) := h.1
lemma splitAdj_irrefl (x : Option V) : ¬ D.splitAdj j p x x := fun h => D.Γ.adj_irrefl _ h.1
lemma splitAdj_some_some {u v : V} (hu : u ≠ D.t j) (hv : v ≠ D.t j) :
    D.splitAdj j p (some u) (some v) ↔ D.Γ.adj u v :=
  ⟨fun h => h.1, fun h => ⟨h, fun e => absurd e hu, fun e => absurd e hv⟩⟩
lemma splitAdj_A_iff (hp : D.SplitOK j p) (v : V) :
    D.splitAdj j p (some (D.t j)) (some v) ↔ v = D.ω ∨ D.InA j p v := by
  constructor
  · rintro ⟨h1, h2, -⟩
    by_cases hv : v = D.ω
    · exact Or.inl hv
    · right
      have h2' : some (D.t j) = D.splitSide j p v := h2 rfl hv
      by_contra hA
      have hB : D.InB j p v := ⟨h1, hv, hA⟩
      rw [splitSide_of_inB hB] at h2'
      cases h2'
  · rintro (rfl | hA)
    · exact ⟨sp_adj_tω, fun _ h => absurd rfl h, fun e => absurd e.symm sp_t_ne_ω⟩
    · exact ⟨inA_adj hA, fun _ _ => (splitSide_of_not_inB (not_inB_of_inA hA)).symm,
        fun e => absurd e (sp_ne_t_of_adj (inA_adj hA))⟩
lemma splitAdj_B_iff (v : V) :
    D.splitAdj j p none (some v) ↔ v = D.ω ∨ D.InB j p v := by
  constructor
  · rintro ⟨h1, h2, -⟩
    by_cases hv : v = D.ω
    · exact Or.inl hv
    · right
      have h2' : none = D.splitSide j p v := h2 rfl hv
      by_contra hB
      rw [splitSide_of_not_inB hB] at h2'
      cases h2'
  · rintro (rfl | hB)
    · exact ⟨sp_adj_tω, fun _ h => absurd rfl h, fun e => absurd e.symm sp_t_ne_ω⟩
    · exact ⟨hB.1, fun _ _ => (splitSide_of_inB hB).symm,
        fun e => absurd e (sp_ne_t_of_adj hB.1)⟩
lemma splitAdj_A_none : ¬ D.splitAdj j p (some (D.t j)) none := fun h => D.Γ.adj_irrefl _ h.1
lemma splitAdj_none_A : ¬ D.splitAdj j p none (some (D.t j)) := fun h => D.Γ.adj_irrefl _ h.1
lemma splitAdj_none_none : ¬ D.splitAdj j p none none := fun h => D.Γ.adj_irrefl _ h.1
lemma splitAdj_ω_iff (y : Option V) :
    D.splitAdj j p (some D.ω) y ↔ D.Γ.adj D.ω (D.splitProj j y) :=
  ⟨fun h => h.1, fun h => ⟨h, fun e => absurd e.symm sp_t_ne_ω, fun _ h' => absurd rfl h'⟩⟩
lemma splitAdj_gen_iff {w : V} (hw : w ≠ D.ω) (hwt : w ≠ D.t j) (y : Option V) :
    D.splitAdj j p (some w) y ↔
      D.Γ.adj w (D.splitProj j y) ∧ y = D.splitLift j p w (D.splitProj j y) := by
  constructor
  · rintro ⟨h1, -, h3⟩
    refine ⟨h1, ?_⟩
    unfold splitLift
    split_ifs with hy
    · exact h3 hy hw
    · exact splitProj_eq_some rfl hy
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun e => absurd e hwt, fun e _ => h2.trans ?_⟩
    unfold splitLift
    rw [if_pos e]
    rfl
lemma splitLift_proj {x y : Option V} (h : D.splitAdj j p x y)
    (hω : D.splitProj j x = D.t j → D.splitProj j y ≠ D.ω) :
    D.splitLift j p (D.splitProj j y) (D.splitProj j x) = x := by
  unfold splitLift
  split_ifs with hx
  · exact (h.2.1 hx (hω hx)).symm
  · exact (splitProj_eq_some rfl hx).symm
end adj
section rot
variable {D j} {p : ℕ}
lemma splitRot_none (y : Option V) : D.splitRot j p none y =
    if D.splitProj j y = D.ω then some (D.spoke j (p + 1))
    else some (D.Γ.rot (D.t j) (D.splitProj j y)) := rfl
lemma splitRot_ω (y : Option V) : D.splitRot j p (some D.ω) y =
    if y = some (D.t j) then none else some (D.Γ.rot D.ω (D.splitProj j y)) := by
  show (if D.ω = D.ω then _ else _) = _
  rw [if_pos rfl]
lemma splitRot_A (y : Option V) : D.splitRot j p (some (D.t j)) y =
    if D.splitProj j y = D.spoke j p then some D.ω
    else some (D.Γ.rot (D.t j) (D.splitProj j y)) := by
  show (if D.t j = D.ω then _ else if D.t j = D.t j then _ else _) = _
  rw [if_neg sp_t_ne_ω, if_pos rfl]
lemma splitRot_gen {w : V} (hw : w ≠ D.ω) (hwt : w ≠ D.t j) (y : Option V) :
    D.splitRot j p (some w) y = D.splitLift j p w (D.Γ.rot w (D.splitProj j y)) := by
  show (if w = D.ω then _ else if w = D.t j then _ else _) = _
  rw [if_neg hw, if_neg hwt]
  rfl
lemma splitRot_gen_iter {w : V} (hw : w ≠ D.ω) (hwt : w ≠ D.t j) (z : V) (k : ℕ) :
    (D.splitRot j p (some w))^[k] (D.splitLift j p w z) =
      D.splitLift j p w ((D.Γ.rot w)^[k] z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, splitRot_gen hw hwt, splitProj_lift,
      Function.iterate_succ_apply']
lemma splitRot_A_eq_ω (hp : D.SplitOK j p) {x : Option V}
    (h : D.splitAdj j p (some (D.t j)) x)
    (e : D.splitRot j p (some (D.t j)) x = some D.ω) : D.splitProj j x = D.spoke j p := by
  rw [splitRot_A] at e
  split_ifs at e with hx
  · exact hx
  · exfalso
    rcases x with _ | v
    · exact splitAdj_A_none h
    · exact rot_t_ne_ω_of_A hp ((splitAdj_A_iff hp v).1 h) hx (Option.some_injective _ e)
lemma splitRot_ω_eq_none {x : Option V} (e : D.splitRot j p (some D.ω) x = none) :
    x = some (D.t j) := by
  rw [splitRot_ω] at e
  split_ifs at e with hx
  exact hx
lemma splitRot_adj (hp : D.SplitOK j p) {x y : Option V} (h : D.splitAdj j p x y) :
    D.splitAdj j p x (D.splitRot j p x y) := by
  rcases x with _ | w
  · rcases y with _ | v
    · exact absurd h splitAdj_none_none
    · rw [splitAdj_B_iff] at h
      rw [splitRot_none, splitProj_some]
      split_ifs with hv
      · exact (splitAdj_B_iff _).2 (Or.inr (spoke_succ_inB hp))
      · rcases h with h | hB
        · exact absurd h hv
        · obtain ⟨i, hpi, hiN, rfl⟩ := inB_spoke hp hB
          rw [← spoke_succ, splitAdj_B_iff]
          by_cases hN : i + 1 = D.spokeN j
          · left; rw [hN]; exact spoke_spokeN
          · right; exact spoke_inB hp (by omega) (by omega)
  · by_cases hw : w = D.ω
    · subst hw
      rw [splitAdj_ω_iff] at h ⊢
      rw [splitRot_ω]
      split_ifs with hy
      · exact D.t_adj j
      · exact D.Γ.rot_adj h
    · by_cases hwt : w = D.t j
      · subst hwt
        rcases y with _ | v
        · exact absurd h splitAdj_A_none
        · rw [splitAdj_A_iff hp] at h
          rw [splitRot_A, splitProj_some]
          split_ifs with hvp
          · exact (splitAdj_A_iff hp _).2 (Or.inl rfl)
          · rw [splitAdj_A_iff hp]
            right
            rcases h with rfl | ⟨i, hi1, hip, rfl⟩
            · exact ⟨1, le_rfl, hp.1, rfl⟩
            · have hip' : i < p := lt_of_le_of_ne hip (fun e => hvp (by rw [e]))
              exact ⟨i + 1, by omega, by omega, spoke_succ i⟩
      · rw [splitAdj_gen_iff hw hwt] at h ⊢
        rw [splitRot_gen hw hwt, splitProj_lift]
        exact ⟨D.Γ.rot_adj h.1, rfl⟩
lemma splitRot_inj (hp : D.SplitOK j p) {x y y' : Option V} (h : D.splitAdj j p x y)
    (h' : D.splitAdj j p x y') (e : D.splitRot j p x y = D.splitRot j p x y') : y = y' := by
  rcases x with _ | w
  · rcases y with _ | v
    · exact absurd h splitAdj_none_none
    rcases y' with _ | v'
    · exact absurd h' splitAdj_none_none
    rw [splitAdj_B_iff] at h h'
    rw [splitRot_none, splitRot_none, splitProj_some, splitProj_some] at e
    have key : ∀ {v' : V}, D.InB j p v' →
        some (D.spoke j (p + 1)) = some (D.Γ.rot (D.t j) v') → False := by
      intro v' hB' e
      have e' := Option.some_injective _ e
      rw [spoke_succ] at e'
      have := D.Γ.rot_inj (spoke_adj p) hB'.1 e'
      exact not_inB_of_inA (spoke_inA hp.1 le_rfl) (by rw [this]; exact hB')
    by_cases hv : v = D.ω <;> by_cases hv' : v' = D.ω
    · rw [hv, hv']
    · rw [if_pos hv, if_neg hv'] at e
      exact (key (h'.resolve_left hv') e).elim
    · rw [if_neg hv, if_pos hv'] at e
      exact (key (h.resolve_left hv) e.symm).elim
    · rw [if_neg hv, if_neg hv'] at e
      rw [D.Γ.rot_inj (h.resolve_left hv).1 (h'.resolve_left hv').1 (Option.some_injective _ e)]
  · by_cases hw : w = D.ω
    · subst hw
      rw [splitAdj_ω_iff] at h h'
      rw [splitRot_ω, splitRot_ω] at e
      by_cases hy : y = some (D.t j) <;> by_cases hy' : y' = some (D.t j)
      · rw [hy, hy']
      · rw [if_pos hy, if_neg hy'] at e; cases e
      · rw [if_neg hy, if_pos hy'] at e; cases e
      · rw [if_neg hy, if_neg hy'] at e
        have h2 := D.Γ.rot_inj h h' (Option.some_injective _ e)
        rcases y with _ | v <;> rcases y' with _ | v'
        · rfl
        · simp only [splitProj_none, splitProj_some] at h2
          subst h2
          exact absurd rfl hy'
        · simp only [splitProj_none, splitProj_some] at h2
          subst h2
          exact absurd rfl hy
        · simp only [splitProj_some] at h2
          rw [h2]
    · by_cases hwt : w = D.t j
      · subst hwt
        rcases y with _ | v
        · exact absurd h splitAdj_A_none
        rcases y' with _ | v'
        · exact absurd h' splitAdj_A_none
        have ha : D.Γ.adj (D.t j) v := h.1
        have ha' : D.Γ.adj (D.t j) v' := h'.1
        rw [splitAdj_A_iff hp] at h h'
        rw [splitRot_A, splitRot_A, splitProj_some, splitProj_some] at e
        by_cases hv : v = D.spoke j p <;> by_cases hv' : v' = D.spoke j p
        · rw [hv, hv']
        · rw [if_pos hv, if_neg hv'] at e
          exact (rot_t_ne_ω_of_A hp h' hv' (Option.some_injective _ e).symm).elim
        · rw [if_neg hv, if_pos hv'] at e
          exact (rot_t_ne_ω_of_A hp h hv (Option.some_injective _ e)).elim
        · rw [if_neg hv, if_neg hv'] at e
          rw [D.Γ.rot_inj ha ha' (Option.some_injective _ e)]
      · rw [splitAdj_gen_iff hw hwt] at h h'
        rw [splitRot_gen hw hwt, splitRot_gen hw hwt] at e
        have e2 := congrArg (D.splitProj j) e
        rw [splitProj_lift, splitProj_lift] at e2
        have e3 := D.Γ.rot_inj h.1 h'.1 e2
        rw [h.2, h'.2, e3]
lemma splitRot_proj {x y : Option V}
    (h1 : ¬ (y = some (D.t j) ∧ D.splitProj j x = D.spoke j p))
    (h2 : ¬ (y = some D.ω ∧ x = some (D.t j))) (h3 : ¬ (y = none ∧ x = some D.ω)) :
    D.splitProj j (D.splitRot j p y x) = D.Γ.rot (D.splitProj j y) (D.splitProj j x) := by
  rcases y with _ | w
  · rw [splitRot_none]
    split_ifs with hx
    · exact absurd ⟨rfl, splitProj_eq_ω hx⟩ h3
    · rfl
  · by_cases hw : w = D.ω
    · subst hw
      rw [splitRot_ω]
      split_ifs with hx
      · exact absurd ⟨rfl, hx⟩ h2
      · rfl
    · by_cases hwt : w = D.t j
      · subst hwt
        rw [splitRot_A]
        split_ifs with hx
        · exact absurd ⟨rfl, hx⟩ h1
        · rfl
      · rw [splitRot_gen hw hwt, splitProj_lift]
        rfl
end rot
section ends
variable {D j} {p : ℕ}
lemma sp_val_finRotate {m : ℕ} (x : Fin m) :
    (finRotate m x).val = if x.val + 1 = m then 0 else x.val + 1 := by
  rcases m with _ | m
  · exact x.elim0
  · rw [coe_finRotate]
    by_cases h : x = Fin.last m
    · subst h; simp
    · have h1 : x.val ≠ m := fun e => h (Fin.ext (by simpa using e))
      rw [if_neg h, if_neg (by omega)]
lemma splitIdx_val (i : Fin (n + 1)) :
    (splitIdx j i).val = if i.val ≤ j.val then i.val else i.val - 1 := rfl
lemma splitIdx_castSucc : splitIdx j (Fin.castSucc j) = j := Fin.ext (by simp [splitIdx_val])
lemma splitIdx_succ : splitIdx j j.succ = j := Fin.ext (by simp [splitIdx_val])
lemma castSucc_ne_succ_sp : Fin.castSucc j ≠ j.succ := fun e => by
  have := congrArg Fin.val e
  simp at this
lemma splitT_succ : D.splitT j j.succ = none := if_pos (Fin.val_succ j)
lemma splitT_of_ne {i : Fin (n + 1)} (h : i ≠ j.succ) :
    D.splitT j i = some (D.t (splitIdx j i)) :=
  if_neg (fun e => h (Fin.ext (by rw [Fin.val_succ]; exact e)))
lemma splitT_castSucc : D.splitT j (Fin.castSucc j) = some (D.t j) := by
  rw [splitT_of_ne castSucc_ne_succ_sp, splitIdx_castSucc]
lemma splitT_proj (i : Fin (n + 1)) : D.splitProj j (D.splitT j i) = D.t (splitIdx j i) := by
  by_cases h : i = j.succ
  · subst h; rw [splitT_succ, splitIdx_succ]; rfl
  · rw [splitT_of_ne h]; rfl
lemma splitT_ne_ω (i : Fin (n + 1)) : D.splitT j i ≠ some D.ω := fun e =>
  sp_tk_ne_ω (splitIdx j i) (by rw [← splitT_proj, e]; rfl)
lemma splitT_inj : Function.Injective (D.splitT j) := by
  intro i k h
  by_cases hi : i = j.succ <;> by_cases hk : k = j.succ
  · rw [hi, hk]
  · rw [hi, splitT_succ, splitT_of_ne hk] at h; cases h
  · rw [hk, splitT_succ, splitT_of_ne hi] at h; cases h
  · rw [splitT_of_ne hi, splitT_of_ne hk] at h
    have h2 := congrArg Fin.val (D.t_inj (Option.some_injective _ h))
    rw [splitIdx_val, splitIdx_val] at h2
    have hi' : i.val ≠ j.val + 1 := fun e => hi (Fin.ext (by rw [Fin.val_succ]; exact e))
    have hk' : k.val ≠ j.val + 1 := fun e => hk (Fin.ext (by rw [Fin.val_succ]; exact e))
    apply Fin.ext
    split_ifs at h2 <;> omega
lemma splitRot_ω_splitT (i : Fin (n + 1)) :
    D.splitRot j p (some D.ω) (D.splitT j i) = D.splitT j (finRotate (n + 1) i) := by
  rw [splitRot_ω]
  by_cases hi : i = Fin.castSucc j
  · subst hi
    rw [if_pos splitT_castSucc]
    have : finRotate (n + 1) (Fin.castSucc j) = j.succ := by
      apply Fin.ext
      rw [sp_val_finRotate, Fin.coe_castSucc, Fin.val_succ, if_neg (by have := j.isLt; omega)]
    rw [this, splitT_succ]
  · rw [if_neg (fun e => hi (splitT_inj (e.trans splitT_castSucc.symm)))]
    rw [splitT_proj, D.t_rot]
    have hi' : i.val ≠ j.val := fun e => hi (Fin.ext e)
    have := i.isLt
    have := j.isLt
    have hne : finRotate (n + 1) i ≠ j.succ := by
      intro e
      have := congrArg Fin.val e
      rw [sp_val_finRotate, Fin.val_succ] at this
      split_ifs at this <;> omega
    rw [splitT_of_ne hne]
    have hidx : splitIdx j (finRotate (n + 1) i) = finRotate n (splitIdx j i) := by
      apply Fin.ext
      have e1 := sp_val_finRotate i
      have e3 := sp_val_finRotate (splitIdx j i)
      have e2 := splitIdx_val (j := j) i
      have e4 := splitIdx_val (j := j) (finRotate (n + 1) i)
      rw [e4, e3]
      split_ifs at e1 e2 <;> split_ifs <;> omega
    rw [hidx]
lemma splitT_all {y : Option V} (h : D.Γ.adj D.ω (D.splitProj j y)) :
    ∃ i, D.splitT j i = y := by
  rcases y with _ | v
  · exact ⟨j.succ, splitT_succ⟩
  · obtain ⟨k, hk⟩ := D.t_all v h
    by_cases hkj : k = j
    · subst hkj; exact ⟨Fin.castSucc k, by rw [splitT_castSucc, hk]⟩
    · have hk' : k.val ≠ j.val := fun e => hkj (Fin.ext e)
      have := k.isLt
      by_cases hlt : k.val < j.val
      · have hne : (⟨k.val, by omega⟩ : Fin (n + 1)) ≠ j.succ := fun e => by
          have := congrArg Fin.val e; rw [Fin.val_succ] at this; simp at this; omega
        have hidx : splitIdx j ⟨k.val, by omega⟩ = k := by
          apply Fin.ext
          show (if k.val ≤ j.val then k.val else k.val - 1) = k.val
          rw [if_pos (by omega)]
        exact ⟨⟨k.val, by omega⟩, by rw [splitT_of_ne hne, hidx, hk]⟩
      · have hne : (⟨k.val + 1, by omega⟩ : Fin (n + 1)) ≠ j.succ := fun e => by
          have := congrArg Fin.val e; rw [Fin.val_succ] at this; simp at this; omega
        have hidx : splitIdx j ⟨k.val + 1, by omega⟩ = k := by
          apply Fin.ext
          show (if k.val + 1 ≤ j.val then k.val + 1 else k.val + 1 - 1) = k.val
          rw [if_neg (by omega)]
          omega
        exact ⟨⟨k.val + 1, by omega⟩, by rw [splitT_of_ne hne, hidx, hk]⟩
lemma splitT_adj (i : Fin (n + 1)) : D.splitAdj j p (some D.ω) (D.splitT j i) := by
  rw [splitAdj_ω_iff, splitT_proj]; exact D.t_adj _
end ends
section orbit
variable {D j} {p : ℕ}
lemma splitRot_ω_iter (k : ℕ) (hk : k < n + 1) :
    (D.splitRot j p (some D.ω))^[k] (D.splitT j ⟨0, by omega⟩) = D.splitT j ⟨k, hk⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega), splitRot_ω_splitT]
    congr 1
    apply Fin.ext
    rw [sp_val_finRotate, if_neg (by simp; omega)]
lemma splitRot_A_iter (hp : D.SplitOK j p) (i : ℕ) (hi : i ≤ p) :
    (D.splitRot j p (some (D.t j)))^[i] (some D.ω) = some (D.spoke j i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega), splitRot_A, splitProj_some,
      if_neg (fun e => by
        have := spoke_inj_lt (D := D) (j := j) (by have := hp.lt_N; omega)
          (by have := hp.lt_N; omega) e
        omega), spoke_succ]
lemma splitRot_B_iter (hp : D.SplitOK j p) (k : ℕ) (hk : p + k + 1 ≤ D.spokeN j) :
    (D.splitRot j p none)^[k + 1] (some D.ω) = some (D.spoke j (p + k + 1)) := by
  induction k with
  | zero =>
    simp only [Nat.add_zero]
    show D.splitRot j p none (some D.ω) = _
    rw [splitRot_none, splitProj_some, if_pos rfl]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega), splitRot_none, splitProj_some,
      if_neg (spoke_ne_ω (by omega) (by omega)), ← spoke_succ,
      show p + (k + 1) + 1 = p + k + 1 + 1 by omega]
lemma splitRot_orbit (hp : D.SplitOK j p) {x y y' : Option V} (h : D.splitAdj j p x y)
    (h' : D.splitAdj j p x y') : ∃ k, (D.splitRot j p x)^[k] y = y' := by
  have hN := hp.lt_N
  rcases x with _ | w
  ·
    have hper : (D.splitRot j p none)^[D.spokeN j - p] (some D.ω) = some D.ω := by
      have := splitRot_B_iter (D := D) (j := j) hp (D.spokeN j - p - 1) (by omega)
      rw [show D.spokeN j - p - 1 + 1 = D.spokeN j - p by omega,
        show p + (D.spokeN j - p - 1) + 1 = D.spokeN j by omega, spoke_spokeN] at this
      exact this
    have cover : ∀ {y}, D.splitAdj j p none y →
        ∃ i, (D.splitRot j p none)^[i] (some D.ω) = y := by
      intro y hy
      rcases y with _ | v
      · exact absurd hy splitAdj_none_none
      rcases (splitAdj_B_iff v).1 hy with rfl | hB
      · exact ⟨0, rfl⟩
      · obtain ⟨i, hpi, hiN, rfl⟩ := inB_spoke hp hB
        refine ⟨i - p - 1 + 1, ?_⟩
        rw [splitRot_B_iter hp _ (by omega), show p + (i - p - 1) + 1 = i by omega]
    exact sp_orbit_cover _ _ (by omega) hper (cover h) (cover h')
  · by_cases hw : w = D.ω
    · subst hw
      have hper : (D.splitRot j p (some D.ω))^[n + 1] (D.splitT j ⟨0, by omega⟩) =
          D.splitT j ⟨0, by omega⟩ := by
        rw [Function.iterate_succ_apply', splitRot_ω_iter n (by omega), splitRot_ω_splitT]
        congr 1
        apply Fin.ext
        rw [sp_val_finRotate, if_pos rfl]
      have cover : ∀ {y}, D.splitAdj j p (some D.ω) y →
          ∃ i, (D.splitRot j p (some D.ω))^[i] (D.splitT j ⟨0, by omega⟩) = y := by
        intro y hy
        obtain ⟨i, rfl⟩ := splitT_all ((splitAdj_ω_iff y).1 hy)
        exact ⟨i.val, by rw [splitRot_ω_iter i.val i.isLt]⟩
      exact sp_orbit_cover _ _ (by omega) hper (cover h) (cover h')
    · by_cases hwt : w = D.t j
      · subst hwt
        have hper : (D.splitRot j p (some (D.t j)))^[p + 1] (some D.ω) = some D.ω := by
          rw [Function.iterate_succ_apply', splitRot_A_iter hp p le_rfl, splitRot_A,
            splitProj_some, if_pos rfl]
        have cover : ∀ {y}, D.splitAdj j p (some (D.t j)) y →
            ∃ i, (D.splitRot j p (some (D.t j)))^[i] (some D.ω) = y := by
          intro y hy
          rcases y with _ | v
          · exact absurd hy splitAdj_A_none
          rcases (splitAdj_A_iff hp v).1 hy with rfl | ⟨i, hi1, hip, rfl⟩
          · exact ⟨0, rfl⟩
          · exact ⟨i, splitRot_A_iter hp i hip⟩
        exact sp_orbit_cover _ _ (by omega) hper (cover h) (cover h')
      · rw [splitAdj_gen_iff hw hwt] at h h'
        obtain ⟨k, hk⟩ := D.Γ.rot_orbit h.1 h'.1
        refine ⟨k, ?_⟩
        rw [h.2, splitRot_gen_iter hw hwt, hk, ← h'.2]
end orbit
lemma sp_sum_corr {α : Type*} (s : Finset α) (c : α) (hc : c ∈ s) (f g : α → ℕ) (k l : ℕ)
    (hcfg : f c + k = g c + l) (h : ∀ x ∈ s, x ≠ c → f x = g x) :
    (∑ x ∈ s, f x) + k = (∑ x ∈ s, g x) + l := by
  have hs : ∑ x ∈ s.erase c, f x = ∑ x ∈ s.erase c, g x :=
    Finset.sum_congr rfl
      (fun x hx => h x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx))
  rw [← Finset.add_sum_erase s f hc, ← Finset.add_sum_erase s g hc, hs]
  omega
lemma sp_card_insertNone {W : Type*} (s : Finset W) (F : Option W → Prop) :
    ((Finset.insertNone s).filter F).card =
      (if F none then 1 else 0) + ∑ v ∈ s, (if F (some v) then 1 else 0) := by
  rw [Finset.card_filter, Finset.sum_insertNone]
lemma sp_ite_iff {P Q : Prop} {iP : Decidable P} [iQ : Decidable Q] (h : P ↔ Q) :
    (@ite ℕ P iP 1 0) = (@ite ℕ Q iQ 1 0) := by
  by_cases hQ : Q
  · rw [if_pos (h.2 hQ), if_pos hQ]
  · rw [if_neg (fun hP => hQ (h.1 hP)), if_neg hQ]
lemma sp_bool_aux {x y z : Bool} {a b : Prop} (h1 : x ≠ y ↔ ¬ (a ↔ b)) (h2 : z ≠ y ↔ a) :
    x ≠ z ↔ b := by
  revert h1 h2
  cases x <;> cases y <;> cases z <;> simp <;> tauto
lemma sp_bool_flip {x y z : Bool} (h : x ≠ y) : (x = z ↔ ¬ (y = z)) := by
  revert h
  cases x <;> cases y <;> cases z <;> simp
section jordan
variable {D j} {p : ℕ}
lemma splitE_tω (E' : Option V → Option V → Prop) :
    D.splitE j p E' (D.t j) D.ω ↔ ¬ (E' (some (D.t j)) (some D.ω) ↔ E' none (some D.ω)) := by
  unfold splitE; rw [if_pos (Or.inl ⟨rfl, rfl⟩)]
lemma splitE_ωt (E' : Option V → Option V → Prop) :
    D.splitE j p E' D.ω (D.t j) ↔ ¬ (E' (some (D.t j)) (some D.ω) ↔ E' none (some D.ω)) := by
  unfold splitE; rw [if_pos (Or.inr ⟨rfl, rfl⟩)]
lemma splitE_of (E' : Option V → Option V → Prop) {u v : V}
    (h : ¬ ((u = D.t j ∧ v = D.ω) ∨ (u = D.ω ∧ v = D.t j))) :
    D.splitE j p E' u v ↔ E' (D.splitLift j p v u) (D.splitLift j p u v) := by
  unfold splitE; rw [if_neg h]
lemma splitE_symm (E' : Option V → Option V → Prop) (hEs : ∀ {u v}, E' u v → E' v u) {u v : V}
    (h : D.splitE j p E' u v) : D.splitE j p E' v u := by
  by_cases hc : (u = D.t j ∧ v = D.ω) ∨ (u = D.ω ∧ v = D.t j)
  · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (splitE_ωt E').2 ((splitE_tω E').1 h)
    · exact (splitE_tω E').2 ((splitE_ωt E').1 h)
  · have hc' : ¬ ((v = D.t j ∧ u = D.ω) ∨ (v = D.ω ∧ u = D.t j)) := by tauto
    exact (splitE_of E' hc').2 (hEs ((splitE_of E' hc).1 h))
lemma splitE_adj (E' : Option V → Option V → Prop)
    (hEa : ∀ {u v}, E' u v → D.splitAdj j p u v) {u v : V} (h : D.splitE j p E' u v) :
    D.Γ.adj u v := by
  by_cases hc : (u = D.t j ∧ v = D.ω) ∨ (u = D.ω ∧ v = D.t j)
  · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact sp_adj_tω
    · exact D.t_adj j
  · have := (hEa ((splitE_of E' hc).1 h)).1
    rwa [splitProj_lift, splitProj_lift] at this
lemma splitE_proj (E' : Option V → Option V → Prop) {x y : Option V} (hxy : D.splitAdj j p x y)
    (hn : ¬ ((D.splitProj j x = D.t j ∧ D.splitProj j y = D.ω) ∨
      (D.splitProj j x = D.ω ∧ D.splitProj j y = D.t j))) :
    D.splitE j p E' (D.splitProj j x) (D.splitProj j y) ↔ E' x y := by
  rw [splitE_of E' hn, splitLift_proj hxy (fun hx hy => hn (Or.inl ⟨hx, hy⟩)),
    splitLift_proj (splitAdj_symm hxy) (fun hy hx => hn (Or.inr ⟨hx, hy⟩))]
lemma splitE_even (hp : D.SplitOK j p) (E' : Option V → Option V → Prop)
    (hEs : ∀ {u v}, E' u v → E' v u) (hEa : ∀ {u v}, E' u v → D.splitAdj j p u v)
    (hEv : ∀ v, Even ((Finset.insertNone D.Γ.verts).filter (fun u => E' v u)).card) (u : V) :
    Even (D.Γ.verts.filter (fun v => D.splitE j p E' u v)).card := by
  have htmem : D.t j ∈ D.Γ.verts := D.Γ.adj_mem sp_adj_tω
  rw [Finset.card_filter]
  by_cases hut : u = D.t j
  · subst hut
    have hA := hEv (some (D.t j))
    have hB := hEv none
    rw [sp_card_insertNone] at hA hB
    beta_reduce at hA hB
    rw [if_neg (fun h => splitAdj_A_none (hEa h)), zero_add] at hA
    rw [if_neg (fun h => splitAdj_none_none (hEa h)), zero_add] at hB
    have key := sp_sum_corr D.Γ.verts D.ω D.ω_mem
      (fun v => if D.splitE j p E' (D.t j) v then 1 else 0)
      (fun v => (if E' (some (D.t j)) (some v) then 1 else 0) + (if E' none (some v) then 1 else 0))
      (2 * (if E' (some (D.t j)) (some D.ω) ∧ E' none (some D.ω) then 1 else 0)) 0 ?_ ?_
    · beta_reduce at key
      rw [Finset.sum_add_distrib] at key
      rw [Nat.even_iff] at hA hB ⊢
      omega
    · beta_reduce
      rw [sp_ite_iff (splitE_tω E')]
      by_cases ha : E' (some (D.t j)) (some D.ω) <;> by_cases hb : E' none (some D.ω) <;>
        simp [ha, hb]
    · intro v _ hvω
      beta_reduce
      by_cases hvt : v = D.t j
      · subst hvt
        rw [sp_ite_iff (splitE_of E' (by
            rintro (⟨-, h⟩ | ⟨h, -⟩)
            · exact sp_t_ne_ω h
            · exact sp_t_ne_ω h))]
        rw [if_neg (fun h => splitAdj_irrefl _ (hEa h)), if_neg (fun h => splitAdj_irrefl _ (hEa h)),
          if_neg (fun h => splitAdj_none_A (hEa h))]
      · have hc : ¬ ((D.t j = D.t j ∧ v = D.ω) ∨ (D.t j = D.ω ∧ v = D.t j)) := by
          rintro (⟨-, h⟩ | ⟨h, -⟩)
          · exact hvω h
          · exact sp_t_ne_ω h
        by_cases hB : D.InB j p v
        · have hnA : ¬ E' (some (D.t j)) (some v) := fun h => by
            rcases (splitAdj_A_iff hp v).1 (hEa h) with h' | h'
            · exact hvω h'
            · exact not_inB_of_inA h' hB
          rw [sp_ite_iff (Q := E' none (some v)) (by
            rw [splitE_of E' hc, splitLift_t, splitLift_of_ne hvt, splitSide_of_inB hB]),
            if_neg hnA, zero_add]
        · have hnB : ¬ E' none (some v) := fun h => by
            rcases (splitAdj_B_iff v).1 (hEa h) with h' | h'
            · exact hvω h'
            · exact hB h'
          rw [sp_ite_iff (Q := E' (some (D.t j)) (some v)) (by
            rw [splitE_of E' hc, splitLift_t, splitLift_of_ne hvt, splitSide_of_not_inB hB]),
            if_neg hnB, add_zero]
  · by_cases huω : u = D.ω
    · subst huω
      have hΩ := hEv (some D.ω)
      rw [sp_card_insertNone] at hΩ
      beta_reduce at hΩ
      have key := sp_sum_corr D.Γ.verts (D.t j) htmem
        (fun v => if D.splitE j p E' D.ω v then 1 else 0)
        (fun v => if E' (some D.ω) (some v) then 1 else 0)
        (2 * (if E' (some (D.t j)) (some D.ω) ∧ E' none (some D.ω) then 1 else 0))
        (if E' (some D.ω) none then 1 else 0) ?_ ?_
      · beta_reduce at key
        rw [Nat.even_iff] at hΩ ⊢
        omega
      · beta_reduce
        rw [sp_ite_iff (splitE_ωt E'),
          sp_ite_iff (P := E' (some D.ω) (some (D.t j))) (Q := E' (some (D.t j)) (some D.ω))
            ⟨hEs, hEs⟩,
          sp_ite_iff (P := E' (some D.ω) none) (Q := E' none (some D.ω)) ⟨hEs, hEs⟩]
        by_cases ha : E' (some (D.t j)) (some D.ω) <;> by_cases hb : E' none (some D.ω) <;>
          simp [ha, hb]
      · intro v _ hvt
        beta_reduce
        have hc : ¬ ((D.ω = D.t j ∧ v = D.ω) ∨ (D.ω = D.ω ∧ v = D.t j)) := by
          rintro (⟨h, -⟩ | ⟨-, h⟩)
          · exact sp_t_ne_ω h.symm
          · exact hvt h
        rw [sp_ite_iff (Q := E' (some D.ω) (some v)) (by
          rw [splitE_of E' hc, splitLift_of_ne (sp_t_ne_ω (D := D) (j := j)).symm,
            splitLift_of_ne hvt])]
    · have hU := hEv (some u)
      rw [sp_card_insertNone] at hU
      beta_reduce at hU
      have key := sp_sum_corr D.Γ.verts (D.t j) htmem
        (fun v => if D.splitE j p E' u v then 1 else 0)
        (fun v => if E' (some u) (some v) then 1 else 0) 0
        (if E' (some u) none then 1 else 0) ?_ ?_
      · beta_reduce at key
        rw [Nat.even_iff] at hU ⊢
        omega
      · beta_reduce
        have hc : ¬ ((u = D.t j ∧ D.t j = D.ω) ∨ (u = D.ω ∧ D.t j = D.t j)) := by
          rintro (⟨h, -⟩ | ⟨h, -⟩)
          · exact hut h
          · exact huω h
        by_cases hB : D.InB j p u
        · have hnA : ¬ E' (some u) (some (D.t j)) := fun h => by
            rcases (splitAdj_A_iff hp u).1 (hEa (hEs h)) with h' | h'
            · exact huω h'
            · exact not_inB_of_inA h' hB
          rw [sp_ite_iff (Q := E' (some u) none) (by
            rw [splitE_of E' hc, splitLift_of_ne hut, splitLift_t, splitSide_of_inB hB]),
            add_zero, if_neg hnA, zero_add]
        · have hnB : ¬ E' (some u) none := fun h => by
            rcases (splitAdj_B_iff u).1 (hEa (hEs h)) with h' | h'
            · exact huω h'
            · exact hB h'
          rw [sp_ite_iff (Q := E' (some u) (some (D.t j))) (by
            rw [splitE_of E' hc, splitLift_of_ne hut, splitLift_t, splitSide_of_not_inB hB]),
            add_zero, if_neg hnB, add_zero]
      · intro v _ hvt
        beta_reduce
        have hc : ¬ ((u = D.t j ∧ v = D.ω) ∨ (u = D.ω ∧ v = D.t j)) := by
          rintro (⟨h, -⟩ | ⟨h, -⟩)
          · exact hut h
          · exact huω h
        rw [sp_ite_iff (Q := E' (some u) (some v)) (by
          rw [splitE_of E' hc, splitLift_of_ne hut, splitLift_of_ne hvt])]
lemma splitS_A (s : V → V → Bool) :
    D.splitS j p s (some (D.t j)) (some D.ω) = s (D.spoke j p) (D.t j) :=
  if_pos (Or.inl ⟨rfl, rfl⟩)
lemma splitS_ωB (s : V → V → Bool) :
    D.splitS j p s (some D.ω) none = s (D.spoke j p) (D.t j) :=
  if_pos (Or.inr ⟨rfl, rfl⟩)
lemma splitS_of (s : V → V → Bool) {x y : Option V}
    (h : ¬ ((x = some (D.t j) ∧ y = some D.ω) ∨ (x = some D.ω ∧ y = none))) :
    D.splitS j p s x y = s (D.splitProj j x) (D.splitProj j y) := if_neg h
theorem split_jordan (hp : D.SplitOK j p) (E' : Option V → Option V → Prop)
    (hEs : ∀ {u v}, E' u v → E' v u) (hEa : ∀ {u v}, E' u v → D.splitAdj j p u v)
    (hEv : ∀ v, Even ((Finset.insertNone D.Γ.verts).filter (fun u => E' v u)).card) :
    ∃ s : Option V → Option V → Bool,
      (∀ {u v}, D.splitAdj j p u v → s v (D.splitRot j p v u) = s u v) ∧
      (∀ {u v}, D.splitAdj j p u v → (s u v ≠ s v u ↔ E' u v)) := by
  obtain ⟨s, hface, hflip⟩ := D.Γ.jordan (D.splitE j p E') (fun h => splitE_symm E' hEs h)
    (fun h => splitE_adj E' hEa h) (splitE_even hp E' hEs hEa hEv)
  have hstep : ∀ m, m ≤ p → ((s (D.spoke j m) (D.t j) = s D.ω (D.t j)) ↔
      Even ((Finset.range (m + 1)).filter
        (fun k => 1 ≤ k ∧ E' (some (D.t j)) (some (D.spoke j k)))).card) := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 : (Finset.range (0 + 1)).filter
          (fun k => 1 ≤ k ∧ E' (some (D.t j)) (some (D.spoke j k))) = ∅ :=
        Finset.filter_eq_empty_iff.2 (fun k hk h => by
          rw [Finset.mem_range] at hk
          have := h.1
          omega)
      rw [h0, Finset.card_empty]
      exact iff_of_true rfl ⟨0, rfl⟩
    | succ m ih =>
      intro hm
      have ih' := ih (by omega)
      have hsub : m + 1 ∉ (Finset.range (m + 1)).filter
          (fun k => 1 ≤ k ∧ E' (some (D.t j)) (some (D.spoke j k))) := by
        rw [Finset.mem_filter, Finset.mem_range]
        intro h
        exact absurd h.1 (by omega)
      rw [Finset.range_add_one, Finset.filter_insert]
      beta_reduce
      have hA : D.InA j p (D.spoke j (m + 1)) := spoke_inA (by omega) hm
      have hflipm : s (D.spoke j (m + 1)) (D.t j) ≠ s (D.t j) (D.spoke j (m + 1)) ↔
          E' (some (D.t j)) (some (D.spoke j (m + 1))) := by
        rw [hflip (D.Γ.adj_symm (spoke_adj (m + 1))), splitE_of E' (by
            rintro (⟨h, -⟩ | ⟨h, -⟩)
            · exact spoke_ne_t _ h
            · exact hp.2 (m + 1) (by omega) (by omega) h), splitLift_t,
          splitSide_of_not_inB (not_inB_of_inA hA), splitLift_of_ne (spoke_ne_t _)]
        exact ⟨hEs, hEs⟩
      have hface' : s (D.t j) (D.spoke j (m + 1)) = s (D.spoke j m) (D.t j) := by
        rw [spoke_succ]; exact hface (D.Γ.adj_symm (spoke_adj m))
      by_cases he : E' (some (D.t j)) (some (D.spoke j (m + 1)))
      · rw [if_pos (show 1 ≤ m + 1 ∧ E' (some (D.t j)) (some (D.spoke j (m + 1))) from
            ⟨by omega, he⟩), Finset.card_insert_of_notMem hsub, Nat.even_add_one, ← ih']
        have hne := hflipm.2 he
        rw [hface'] at hne
        exact sp_bool_flip hne
      · rw [if_neg (fun h => he h.2), ← ih']
        have heq : s (D.spoke j (m + 1)) (D.t j) = s (D.t j) (D.spoke j (m + 1)) := by
          by_contra hne; exact he (hflipm.1 hne)
        rw [heq, hface']
  have hcnt : ((Finset.range (p + 1)).filter
        (fun k => 1 ≤ k ∧ E' (some (D.t j)) (some (D.spoke j k)))).card +
        (if E' (some (D.t j)) (some D.ω) then 1 else 0) =
      ((Finset.insertNone D.Γ.verts).filter (fun u => E' (some (D.t j)) u)).card := by
    rw [sp_card_insertNone]
    beta_reduce
    rw [if_neg (fun h => splitAdj_A_none (hEa h)), zero_add]
    have himg : D.Γ.verts.filter (fun v => v ≠ D.ω ∧ E' (some (D.t j)) (some v)) =
        ((Finset.range (p + 1)).filter
          (fun k => 1 ≤ k ∧ E' (some (D.t j)) (some (D.spoke j k)))).image (D.spoke j) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨-, hvω, he⟩
        rcases (splitAdj_A_iff hp v).1 (hEa he) with h | ⟨i, hi1, hip, rfl⟩
        · exact absurd h hvω
        · exact ⟨i, ⟨by omega, hi1, he⟩, rfl⟩
      · rintro ⟨i, ⟨hi, hi1, he⟩, rfl⟩
        exact ⟨D.Γ.adj_mem' (spoke_adj i), hp.2 i hi1 (by omega), he⟩
    have hinj : Set.InjOn (D.spoke j) ↑((Finset.range (p + 1)).filter
        (fun k => 1 ≤ k ∧ E' (some (D.t j)) (some (D.spoke j k)))) := by
      intro i hi k hk e
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hk
      have := hp.lt_N
      exact spoke_inj_lt (by omega) (by omega) e
    have hT := Finset.card_filter (fun v => v ≠ D.ω ∧ E' (some (D.t j)) (some v)) D.Γ.verts
    rw [himg, Finset.card_image_of_injOn hinj] at hT
    have key := sp_sum_corr D.Γ.verts D.ω D.ω_mem
      (fun v => if v ≠ D.ω ∧ E' (some (D.t j)) (some v) then 1 else 0)
      (fun v => if E' (some (D.t j)) (some v) then 1 else 0)
      (if E' (some (D.t j)) (some D.ω) then 1 else 0) 0 ?_ ?_
    · beta_reduce at key
      omega
    · beta_reduce
      rw [if_neg (fun h => h.1 rfl)]
      simp
    · intro v _ hvω
      beta_reduce
      exact sp_ite_iff (P := v ≠ D.ω ∧ E' (some (D.t j)) (some v))
        (Q := E' (some (D.t j)) (some v)) ⟨fun h => h.2, fun h => ⟨hvω, h⟩⟩
  have hpar : s (D.spoke j p) (D.t j) ≠ s D.ω (D.t j) ↔ E' (some (D.t j)) (some D.ω) := by
    have hEA := hEv (some (D.t j))
    rw [← hcnt, Nat.even_iff] at hEA
    have hs := hstep p le_rfl
    rw [Nat.even_iff] at hs
    by_cases ha : E' (some (D.t j)) (some D.ω)
    · rw [if_pos ha] at hEA
      exact ⟨fun _ => ha, fun _ heq => by have := hs.1 heq; omega⟩
    · rw [if_neg ha] at hEA
      exact ⟨fun hne => absurd (hs.2 (by omega)) hne, fun h => absurd h ha⟩
  have hparB : s (D.t j) D.ω ≠ s (D.spoke j p) (D.t j) ↔ E' none (some D.ω) := by
    have h1 := hflip (sp_adj_tω (D := D) (j := j))
    rw [splitE_tω] at h1
    exact sp_bool_aux h1 hpar
  refine ⟨D.splitS j p s, ?_, ?_⟩
  · intro x y hxy
    by_cases e1 : y = some (D.t j) ∧ D.splitProj j x = D.spoke j p
    · obtain ⟨rfl, hx⟩ := e1
      have hx' : x = some (D.spoke j p) := splitProj_eq_some hx (spoke_ne_t p)
      subst hx'
      rw [splitRot_A, splitProj_some, if_pos rfl, splitS_A,
        splitS_of s (by simp [spoke_ne_t, sp_t_ne_ω]), splitProj_some, splitProj_some]
    by_cases e2 : y = some D.ω ∧ x = some (D.t j)
    · obtain ⟨rfl, rfl⟩ := e2
      rw [splitRot_ω, if_pos rfl, splitS_ωB, splitS_A]
    by_cases e3 : y = none ∧ x = some D.ω
    · obtain ⟨rfl, rfl⟩ := e3
      rw [splitRot_none, splitProj_some, if_pos rfl, splitS_ωB, splitS_of s (by simp),
        splitProj_none, splitProj_some, spoke_succ]
      exact hface (D.Γ.adj_symm (spoke_adj p))
    have hrot := splitRot_proj (p := p) e1 e2 e3
    have hn1 : ¬ ((y = some (D.t j) ∧ D.splitRot j p y x = some D.ω) ∨
        (y = some D.ω ∧ D.splitRot j p y x = none)) := by
      rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact e1 ⟨rfl, splitRot_A_eq_ω hp (splitAdj_symm hxy) h⟩
      · exact e2 ⟨rfl, splitRot_ω_eq_none h⟩
    have hn2 : ¬ ((x = some (D.t j) ∧ y = some D.ω) ∨ (x = some D.ω ∧ y = none)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact e2 ⟨h2, h1⟩
      · exact e3 ⟨h2, h1⟩
    rw [splitS_of s hn1, splitS_of s hn2, hrot]
    exact hface hxy.1
  · have gen : ∀ {x y : Option V}, D.splitAdj j p x y →
        ¬ ((D.splitProj j x = D.t j ∧ D.splitProj j y = D.ω) ∨
          (D.splitProj j x = D.ω ∧ D.splitProj j y = D.t j)) →
        (D.splitS j p s x y ≠ D.splitS j p s y x ↔ E' x y) := by
      intro x y hxy hn
      have c1 : ¬ ((x = some (D.t j) ∧ y = some D.ω) ∨ (x = some D.ω ∧ y = none)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hn (Or.inl ⟨rfl, rfl⟩)
        · exact hn (Or.inr ⟨rfl, rfl⟩)
      have c2 : ¬ ((y = some (D.t j) ∧ x = some D.ω) ∨ (y = some D.ω ∧ x = none)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hn (Or.inr ⟨rfl, rfl⟩)
        · exact hn (Or.inl ⟨rfl, rfl⟩)
      rw [splitS_of s c1, splitS_of s c2, ← splitE_proj E' hxy hn]
      exact hflip hxy.1
    intro x y hxy
    by_cases hn : (D.splitProj j x = D.t j ∧ D.splitProj j y = D.ω) ∨
        (D.splitProj j x = D.ω ∧ D.splitProj j y = D.t j)
    · rcases hn with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · have hy' := splitProj_eq_ω hy
        subst hy'
        rcases splitProj_eq_t_iff.1 hx with rfl | rfl
        · rw [splitS_of s (by simp), splitS_ωB]; exact hparB
        · rw [splitS_A, splitS_of s (by simp [sp_t_ne_ω, sp_t_ne_ω.symm])]; exact hpar
      · have hx' := splitProj_eq_ω hx
        subst hx'
        rcases splitProj_eq_t_iff.1 hy with rfl | rfl
        · rw [splitS_ωB, splitS_of s (by simp)]
          exact ne_comm.trans (hparB.trans ⟨hEs, hEs⟩)
        · rw [splitS_of s (by simp [sp_t_ne_ω, sp_t_ne_ω.symm]), splitS_A]
          exact ne_comm.trans (hpar.trans ⟨hEs, hEs⟩)
    · exact gen hxy hn
end jordan
public noncomputable def splitΓ (p : ℕ) (hp : D.SplitOK j p) : PGraph (Option V) where
  verts := Finset.insertNone D.Γ.verts
  adj := D.splitAdj j p
  adj_symm := fun h => splitAdj_symm h
  adj_irrefl := splitAdj_irrefl
  adj_mem := fun {x y} h => by
    rcases x with _ | v
    · exact Finset.none_mem_insertNone
    · exact Finset.some_mem_insertNone.2 (D.Γ.adj_mem h.1)
  rot := D.splitRot j p
  rot_adj := fun h => splitRot_adj hp h
  rot_inj := fun hu hw h => splitRot_inj hp hu hw h
  rot_orbit := fun hu hw => splitRot_orbit hp hu hw
  jordan := fun E hEs hEa hEv => split_jordan hp E hEs hEa hEv
public noncomputable def splitEnd (p : ℕ) (hp : D.SplitOK j p) : PDisc (Option V) (n + 1) where
  Γ := D.splitΓ j p hp
  ω := some D.ω
  t := D.splitT j
  ω_mem := Finset.some_mem_insertNone.2 D.ω_mem
  t_adj i := splitT_adj i
  t_all v h := splitT_all ((splitAdj_ω_iff v).1 h)
  t_inj := splitT_inj
  t_rot i := splitRot_ω_splitT i
section splitEnd
variable {D j} {p : ℕ} (hp : D.SplitOK j p)
@[simp] lemma splitEnd_verts : (D.splitEnd j p hp).Γ.verts = Finset.insertNone D.Γ.verts := rfl
@[simp] lemma splitEnd_adj : (D.splitEnd j p hp).Γ.adj = D.splitAdj j p := rfl
@[simp] lemma splitEnd_rot : (D.splitEnd j p hp).Γ.rot = D.splitRot j p := rfl
@[simp] lemma splitEnd_ω : (D.splitEnd j p hp).ω = some D.ω := rfl
@[simp] lemma splitEnd_t : (D.splitEnd j p hp).t = D.splitT j := rfl
end splitEnd
public def splitP2 (d : Option V × Option V) : V × V := (D.splitProj j d.1, D.splitProj j d.2)
public def SplitReg (p : ℕ) (d : Option V × Option V) : Prop :=
  D.splitAdj j p d.1 d.2 ∧ d ≠ (some (D.t j), some D.ω) ∧ d ≠ (some D.ω, none)
section faces
variable {D j} {p : ℕ} (hp : D.SplitOK j p)
lemma splitFace_exc1 : (D.splitΓ j p hp).faceStep (some (D.spoke j p), some (D.t j)) =
    (some (D.t j), some D.ω) := by
  change (some (D.t j), D.splitRot j p (some (D.t j)) (some (D.spoke j p))) = _
  rw [splitRot_A, splitProj_some, if_pos rfl]
lemma splitFace_exc2 : (D.splitΓ j p hp).faceStep (some (D.t j), some D.ω) =
    (some D.ω, none) := by
  change (some D.ω, D.splitRot j p (some D.ω) (some (D.t j))) = _
  rw [splitRot_ω, if_pos rfl]
lemma splitFace_exc3 : (D.splitΓ j p hp).faceStep (some D.ω, none) =
    (none, some (D.spoke j (p + 1))) := by
  change (none, D.splitRot j p none (some D.ω)) = _
  rw [splitRot_none, splitProj_some, if_pos rfl]
include hp in
lemma splitReg_exc3 : D.SplitReg j p (none, some (D.spoke j (p + 1))) :=
  ⟨(splitAdj_B_iff _).2 (Or.inr (spoke_succ_inB hp)), by simp, by simp⟩
lemma sp_faceStep_spoke : D.Γ.faceStep (D.spoke j p, D.t j) = (D.t j, D.spoke j (p + 1)) := by
  change (D.t j, D.Γ.rot (D.t j) (D.spoke j p)) = _
  rw [spoke_succ]
lemma splitFace_step {d : Option V × Option V} (hd : D.SplitReg j p d)
    (hne : d ≠ (some (D.spoke j p), some (D.t j))) :
    D.SplitReg j p ((D.splitΓ j p hp).faceStep d) ∧
      D.splitP2 j ((D.splitΓ j p hp).faceStep d) = D.Γ.faceStep (D.splitP2 j d) := by
  obtain ⟨x, y⟩ := d
  obtain ⟨hxy, h1, h2⟩ := hd
  have e1 : ¬ (y = some (D.t j) ∧ D.splitProj j x = D.spoke j p) := by
    rintro ⟨rfl, hx⟩
    exact hne (by rw [splitProj_eq_some hx (spoke_ne_t p)])
  have e2 : ¬ (y = some D.ω ∧ x = some (D.t j)) := by
    rintro ⟨rfl, rfl⟩; exact h1 rfl
  have e3 : ¬ (y = none ∧ x = some D.ω) := by
    rintro ⟨rfl, rfl⟩; exact h2 rfl
  refine ⟨⟨splitRot_adj hp (splitAdj_symm hxy), ?_, ?_⟩, ?_⟩
  · intro e
    change (y, D.splitRot j p y x) = (some (D.t j), some D.ω) at e
    obtain ⟨rfl, e'⟩ := Prod.mk.inj e
    exact e1 ⟨rfl, splitRot_A_eq_ω hp (splitAdj_symm hxy) e'⟩
  · intro e
    change (y, D.splitRot j p y x) = (some D.ω, none) at e
    obtain ⟨rfl, e'⟩ := Prod.mk.inj e
    exact e2 ⟨rfl, splitRot_ω_eq_none e'⟩
  · change (D.splitProj j y, D.splitProj j (D.splitRot j p y x)) =
      (D.splitProj j y, D.Γ.rot (D.splitProj j y) (D.splitProj j x))
    rw [splitRot_proj e1 e2 e3]
lemma splitFace_three : (D.splitΓ j p hp).faceStep^[3] (some (D.spoke j p), some (D.t j)) =
    (none, some (D.spoke j (p + 1))) := by
  change (D.splitΓ j p hp).faceStep ((D.splitΓ j p hp).faceStep
    ((D.splitΓ j p hp).faceStep (some (D.spoke j p), some (D.t j)))) = _
  rw [splitFace_exc1, splitFace_exc2, splitFace_exc3]
lemma splitFace_bwd {d : Option V × Option V} (hd : D.SplitReg j p d) (m : ℕ) :
    ∃ m', D.SplitReg j p ((D.splitΓ j p hp).faceStep^[m'] d) ∧
      D.splitP2 j ((D.splitΓ j p hp).faceStep^[m'] d) = D.Γ.faceStep^[m] (D.splitP2 j d) := by
  induction m with
  | zero => exact ⟨0, hd, rfl⟩
  | succ m ih =>
    obtain ⟨m', hr, he⟩ := ih
    by_cases hx : (D.splitΓ j p hp).faceStep^[m'] d = (some (D.spoke j p), some (D.t j))
    · refine ⟨3 + m', ?_, ?_⟩
      · rw [Function.iterate_add_apply, hx, splitFace_three]; exact splitReg_exc3 hp
      · rw [Function.iterate_add_apply, hx, splitFace_three, Function.iterate_succ_apply', ← he, hx]
        exact sp_faceStep_spoke.symm
    · obtain ⟨hr', he'⟩ := splitFace_step hp hr hx
      refine ⟨m' + 1, ?_, ?_⟩
      · rw [Function.iterate_succ_apply']; exact hr'
      · rw [Function.iterate_succ_apply', he', he, Function.iterate_succ_apply']
lemma splitFace_fwd {d : Option V × Option V} (hd : D.SplitReg j p d) (m : ℕ) :
    (D.SplitReg j p ((D.splitΓ j p hp).faceStep^[m] d) ∧
        ∃ m'', D.splitP2 j ((D.splitΓ j p hp).faceStep^[m] d) = D.Γ.faceStep^[m''] (D.splitP2 j d)) ∨
      (((D.splitΓ j p hp).faceStep^[m] d = (some (D.t j), some D.ω) ∨
          (D.splitΓ j p hp).faceStep^[m] d = (some D.ω, none)) ∧
        ∃ m'', D.Γ.faceStep^[m''] (D.splitP2 j d) = (D.spoke j p, D.t j)) := by
  induction m with
  | zero => exact Or.inl ⟨hd, 0, rfl⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with ⟨hr, m'', he⟩ | ⟨hx | hx, m'', he⟩
    · by_cases hx : (D.splitΓ j p hp).faceStep^[m] d = (some (D.spoke j p), some (D.t j))
      · right
        rw [hx, splitFace_exc1]
        exact ⟨Or.inl rfl, m'', by rw [← he, hx]; rfl⟩
      · left
        obtain ⟨hr', he'⟩ := splitFace_step hp hr hx
        exact ⟨hr', m'' + 1, by rw [he', he, Function.iterate_succ_apply']⟩
    · right
      rw [hx, splitFace_exc2]
      exact ⟨Or.inr rfl, m'', he⟩
    · left
      rw [hx, splitFace_exc3]
      exact ⟨splitReg_exc3 hp, m'' + 1, by
        rw [Function.iterate_succ_apply', he, sp_faceStep_spoke]; rfl⟩
lemma splitOnFace_fwd {u v : Option V} (hd : D.SplitReg j p (u, v)) {x : Option V}
    (hx : (D.splitΓ j p hp).OnFace u v x) (hxω : x ≠ some D.ω) :
    D.Γ.OnFace (D.splitProj j u) (D.splitProj j v) (D.splitProj j x) := by
  obtain ⟨m, rfl⟩ := hx
  have hP : (D.splitProj j u, D.splitProj j v) = D.splitP2 j (u, v) := rfl
  rcases splitFace_fwd hp hd m with ⟨-, m'', he⟩ | ⟨hx | hx, m'', he⟩
  · refine ⟨m'', ?_⟩
    show (D.Γ.dartSeq (D.splitProj j u) (D.splitProj j v) m'').1 =
      D.splitProj j ((D.splitΓ j p hp).dartSeq u v m).1
    rw [PGraph.dartSeq_eq_iterate, PGraph.dartSeq_eq_iterate, hP, ← he]
    rfl
  · refine ⟨m'' + 1, ?_⟩
    show (D.Γ.dartSeq (D.splitProj j u) (D.splitProj j v) (m'' + 1)).1 =
      D.splitProj j ((D.splitΓ j p hp).dartSeq u v m).1
    rw [PGraph.dartSeq_eq_iterate, PGraph.dartSeq_eq_iterate, hP, hx,
      Function.iterate_succ_apply', he, sp_faceStep_spoke]
    rfl
  · exfalso
    apply hxω
    show ((D.splitΓ j p hp).dartSeq u v m).1 = some D.ω
    rw [PGraph.dartSeq_eq_iterate, hx]
lemma splitOnFace_bwd {u v : Option V} (hd : D.SplitReg j p (u, v)) {x : V}
    (hx : D.Γ.OnFace (D.splitProj j u) (D.splitProj j v) x) (hxt : x ≠ D.t j) :
    (D.splitΓ j p hp).OnFace u v (some x) := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨m', -, he⟩ := splitFace_bwd hp hd m
  refine ⟨m', ?_⟩
  show ((D.splitΓ j p hp).dartSeq u v m').1 = some x
  rw [PGraph.dartSeq_eq_iterate]
  refine splitProj_eq_some ?_ hxt
  have h1 := congrArg Prod.fst he
  rw [← hm]
  show _ = (D.Γ.dartSeq (D.splitProj j u) (D.splitProj j v) m).1
  rw [PGraph.dartSeq_eq_iterate]
  exact h1
lemma splitReg_t {i : Fin (n + 1)} (hi : i ≠ Fin.castSucc j) :
    D.SplitReg j p (D.splitT j i, some D.ω) :=
  ⟨splitAdj_symm (splitT_adj i),
    fun e => hi (splitT_inj ((Prod.mk.inj e).1.trans splitT_castSucc.symm)),
    fun e => splitT_ne_ω i (Prod.mk.inj e).1⟩
theorem splitEnd_seg_proj {i : Fin (n + 1)} (hi : i ≠ Fin.castSucc j) {x : Option V}
    (hx : x ∈ (D.splitEnd j p hp).seg i) : D.splitProj j x ∈ D.seg (splitIdx j i) := by
  obtain ⟨hxω, hxf⟩ := hx
  refine ⟨fun e => hxω (splitProj_eq_ω e), ?_⟩
  have := splitOnFace_fwd hp (splitReg_t (p := p) hi) hxf hxω
  rw [splitT_proj] at this
  exact this
theorem splitEnd_seg_lift {i : Fin (n + 1)} (hi : i ≠ Fin.castSucc j) {x : V}
    (hx : x ∈ D.seg (splitIdx j i)) (hxt : x ≠ D.t j) : some x ∈ (D.splitEnd j p hp).seg i := by
  obtain ⟨hxω, hxf⟩ := hx
  refine ⟨fun e => hxω (Option.some_injective _ e), ?_⟩
  have hf : D.Γ.OnFace (D.splitProj j (D.splitT j i)) (D.splitProj j (some D.ω)) x := by
    rw [splitT_proj]; exact hxf
  exact splitOnFace_bwd hp (splitReg_t hi) hf hxt
lemma splitDart_two : (D.splitΓ j p hp).dartSeq (some (D.t j)) (some D.ω) 2 =
    (none, some (D.spoke j (p + 1))) := by
  rw [PGraph.dartSeq_eq_iterate]
  change (D.splitΓ j p hp).faceStep ((D.splitΓ j p hp).faceStep (some (D.t j), some D.ω)) = _
  rw [splitFace_exc2, splitFace_exc3]
theorem splitEnd_segMid_proj {x : Option V} (hx : x ∈ (D.splitEnd j p hp).seg (Fin.castSucc j)) :
    D.splitProj j x ≠ D.ω ∧ D.Γ.OnFace (D.t j) (D.spoke j (p + 1)) (D.splitProj j x) := by
  obtain ⟨hxω, hxf⟩ := hx
  have hxω' : x ≠ some D.ω := hxω
  have hxf' : (D.splitΓ j p hp).OnFace (some (D.t j)) (some D.ω) x := by
    have := hxf
    rw [splitEnd_t, splitT_castSucc] at this
    exact this
  refine ⟨fun e => hxω' (splitProj_eq_ω e), ?_⟩
  obtain ⟨m, rfl⟩ := hxf'
  rcases m with _ | _ | k
  · exact ⟨0, rfl⟩
  · exact (hxω' rfl).elim
  · have hk : (D.splitΓ j p hp).faceSeq (some (D.t j)) (some D.ω) (k + 2) =
        (D.splitΓ j p hp).faceSeq none (some (D.spoke j (p + 1))) k := by
      show ((D.splitΓ j p hp).dartSeq (some (D.t j)) (some D.ω) (k + 2)).1 =
        ((D.splitΓ j p hp).dartSeq none (some (D.spoke j (p + 1))) k).1
      rw [show k + 2 = 2 + k by omega, PGraph.dartSeq_shift, splitDart_two hp]
    rw [hk] at hxω' ⊢
    exact splitOnFace_fwd hp (splitReg_exc3 hp) ⟨k, rfl⟩ hxω'
theorem splitEnd_segMid_lift {x : V} (hxω : x ≠ D.ω) (hxt : x ≠ D.t j)
    (hx : D.Γ.OnFace (D.t j) (D.spoke j (p + 1)) x) :
    some x ∈ (D.splitEnd j p hp).seg (Fin.castSucc j) := by
  refine ⟨fun e => hxω (Option.some_injective _ e), ?_⟩
  obtain ⟨k, hk⟩ := splitOnFace_bwd hp (splitReg_exc3 hp) hx hxt
  refine ⟨2 + k, ?_⟩
  show ((D.splitΓ j p hp).dartSeq (D.splitT j (Fin.castSucc j)) (some D.ω) (2 + k)).1 = some x
  rw [splitT_castSucc, PGraph.dartSeq_shift, splitDart_two hp]
  exact hk
end faces
section tutte
noncomputable local instance (priority := 2000) : ∀ p, Decidable p := Classical.propDecidable
variable {D j} {p : ℕ} (hp : D.SplitOK j p) {S' : Finset (Option V)}
lemma splitS_mem_image {v : V} (hv : v ≠ D.t j) :
    v ∈ S'.image (D.splitProj j) ↔ some v ∈ S' := by
  constructor
  · intro h
    obtain ⟨x, hx, hxv⟩ := Finset.mem_image.1 h
    rw [← splitProj_eq_some hxv hv]; exact hx
  · intro h; exact Finset.mem_image.2 ⟨some v, h, rfl⟩
lemma splitT_mem_image (hA : some (D.t j) ∈ S') : D.t j ∈ S'.image (D.splitProj j) :=
  Finset.mem_image.2 ⟨_, hA, rfl⟩
lemma split_reach_fwd (hA : some (D.t j) ∈ S') {u w : V}
    (h : D.Γ.ReachIn ↑(D.Γ.verts \ S'.image (D.splitProj j)) u w) :
    (D.splitΓ j p hp).ReachIn ↑((D.splitΓ j p hp).verts \ S') (some u) (some w) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    obtain ⟨hab, hb, hc⟩ := hbc
    rw [Finset.mem_coe, Finset.mem_sdiff] at hb hc
    have hbt : b ≠ D.t j := fun e => hb.2 (by rw [e]; exact splitT_mem_image hA)
    have hct : c ≠ D.t j := fun e => hc.2 (by rw [e]; exact splitT_mem_image hA)
    refine Relation.ReflTransGen.tail ih ⟨(splitAdj_some_some hbt hct).2 hab, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_sdiff]
      exact ⟨Finset.some_mem_insertNone.2 hb.1, fun h => hb.2 ((splitS_mem_image hbt).2 h)⟩
    · rw [Finset.mem_coe, Finset.mem_sdiff]
      exact ⟨Finset.some_mem_insertNone.2 hc.1, fun h => hc.2 ((splitS_mem_image hct).2 h)⟩
lemma split_reach_bwd (hA : some (D.t j) ∈ S') (hB : none ∈ S') {u : V} {y : Option V}
    (h : (D.splitΓ j p hp).ReachIn ↑((D.splitΓ j p hp).verts \ S') (some u) y) :
    ∃ w, y = some w ∧ D.Γ.ReachIn ↑(D.Γ.verts \ S'.image (D.splitProj j)) u w := by
  induction h with
  | refl => exact ⟨u, rfl, Relation.ReflTransGen.refl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨w, rfl, hw⟩ := ih
    obtain ⟨hbc', hb, hc⟩ := hbc
    rw [Finset.mem_coe, Finset.mem_sdiff] at hb hc
    have hwt : w ≠ D.t j := fun e => hb.2 (by rw [e]; exact hA)
    rcases c with _ | c
    · exact absurd hB hc.2
    have hct : c ≠ D.t j := fun e => hc.2 (by rw [e]; exact hA)
    refine ⟨c, rfl, Relation.ReflTransGen.tail hw ⟨(splitAdj_some_some hwt hct).1 hbc', ?_, ?_⟩⟩
    · rw [Finset.mem_coe, Finset.mem_sdiff]
      exact ⟨Finset.some_mem_insertNone.1 hb.1, fun h => hb.2 ((splitS_mem_image hwt).1 h)⟩
    · rw [Finset.mem_coe, Finset.mem_sdiff]
      exact ⟨Finset.some_mem_insertNone.1 hc.1, fun h => hc.2 ((splitS_mem_image hct).1 h)⟩
theorem splitEnd_mem_comp (hA : some (D.t j) ∈ S') (hB : none ∈ S') {u w : V} :
    w ∈ D.Γ.comp (S'.image (D.splitProj j)) u ↔
      some w ∈ (D.splitEnd j p hp).Γ.comp S' (some u) := by
  rw [PGraph.mem_comp, PGraph.mem_comp]
  constructor
  · rintro ⟨hw, hr⟩
    rw [Finset.mem_sdiff] at hw
    have hwt : w ≠ D.t j := fun e => hw.2 (by rw [e]; exact splitT_mem_image hA)
    exact ⟨Finset.mem_sdiff.2 ⟨Finset.some_mem_insertNone.2 hw.1,
      fun h => hw.2 ((splitS_mem_image hwt).2 h)⟩, split_reach_fwd hp hA hr⟩
  · rintro ⟨hw, hr⟩
    obtain ⟨w', e, hr'⟩ := split_reach_bwd hp hA hB hr
    obtain rfl := Option.some_injective _ e
    rw [Finset.mem_sdiff] at hw
    have hwt : w ≠ D.t j := fun e => hw.2 (by rw [e]; exact hA)
    exact ⟨Finset.mem_sdiff.2 ⟨Finset.some_mem_insertNone.1 hw.1,
      fun h => hw.2 ((splitS_mem_image hwt).1 h)⟩, hr'⟩
lemma splitEnd_comp_some (hB : none ∈ S') {u : V} {y : Option V}
    (hy : y ∈ (D.splitEnd j p hp).Γ.comp S' (some u)) : ∃ w, y = some w := by
  rcases y with _ | w
  · exact absurd hB (Finset.mem_sdiff.1 (((D.splitEnd j p hp).Γ.mem_comp).1 hy).1).2
  · exact ⟨w, rfl⟩
theorem splitEnd_att (hA : some (D.t j) ∈ S') (hB : none ∈ S') (u : V) :
    D.Γ.att (S'.image (D.splitProj j)) u =
      ((D.splitEnd j p hp).Γ.att S' (some u)).image (D.splitProj j) := by
  ext q
  constructor
  · intro hq'
    obtain ⟨hq, w, hw, hwq⟩ := (D.Γ.mem_att).1 hq'
    rw [Finset.mem_image]
    have hwc := (splitEnd_mem_comp hp hA hB).1 hw
    have hwS : w ∉ S'.image (D.splitProj j) := (Finset.mem_sdiff.1 ((D.Γ.mem_comp).1 hw).1).2
    have hwt : w ≠ D.t j := fun e => hwS (by rw [e]; exact splitT_mem_image hA)
    by_cases hqt : q = D.t j
    · subst hqt
      by_cases hwω : w = D.ω
      · subst hwω
        exact ⟨some (D.t j), ((D.splitEnd j p hp).Γ.mem_att).2 ⟨hA, some D.ω, hwc,
          (splitAdj_ω_iff (p := p) _).2 (D.t_adj j)⟩, rfl⟩
      · refine ⟨D.splitSide j p w, ((D.splitEnd j p hp).Γ.mem_att).2 ⟨?_, some w, hwc, ?_⟩,
          splitProj_side w⟩
        · unfold splitSide
          split_ifs
          · exact hB
          · exact hA
        · rw [← splitLift_t]
          exact (splitAdj_gen_iff hwω hwt _).2
            ⟨by rw [splitProj_lift]; exact hwq, by rw [splitProj_lift]⟩
    · exact ⟨some q, ((D.splitEnd j p hp).Γ.mem_att).2 ⟨(splitS_mem_image hqt).1 hq, some w, hwc,
        (splitAdj_some_some hwt hqt).2 hwq⟩, rfl⟩
  · intro hq'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq'
    obtain ⟨hxS, y, hy, hyx⟩ := ((D.splitEnd j p hp).Γ.mem_att).1 hx
    obtain ⟨w, rfl⟩ := splitEnd_comp_some hp hB hy
    exact (D.Γ.mem_att).2 ⟨Finset.mem_image.2 ⟨x, hxS, rfl⟩, w, (splitEnd_mem_comp hp hA hB).2 hy,
      splitAdj_proj hyx⟩
lemma split_mem_verts_sdiff (hA : some (D.t j) ∈ S') {u : V}
    (hu : u ∈ D.Γ.verts \ S'.image (D.splitProj j)) :
    some u ∈ (D.splitEnd j p hp).Γ.verts \ S' := by
  rw [Finset.mem_sdiff] at hu ⊢
  have hut : u ≠ D.t j := fun e => hu.2 (by rw [e]; exact splitT_mem_image hA)
  exact ⟨Finset.some_mem_insertNone.2 hu.1, fun h => hu.2 ((splitS_mem_image hut).2 h)⟩
theorem splitEnd_isTutte (hA : some (D.t j) ∈ S') (hB : none ∈ S')
    (h : (D.splitEnd j p hp).Γ.IsTutte S') : D.Γ.IsTutte (S'.image (D.splitProj j)) := by
  intro u hu
  rw [splitEnd_att hp hA hB]
  exact Finset.card_image_le.trans (h _ (split_mem_verts_sdiff hp hA hu))
theorem splitEnd_controls (hA : some (D.t j) ∈ S') (hB : none ∈ S') {X' : Set (Option V)}
    {X : Set V} (hX : ∀ x ∈ X, x ≠ D.t j → some x ∈ X')
    (h : (D.splitEnd j p hp).Γ.Controls S' X') : D.Γ.Controls (S'.image (D.splitProj j)) X := by
  rintro u hu ⟨w, hw, hwX⟩
  rw [splitEnd_att hp hA hB]
  have hwS : w ∉ S'.image (D.splitProj j) := (Finset.mem_sdiff.1 ((D.Γ.mem_comp).1 hw).1).2
  have hwt : w ≠ D.t j := fun e => hwS (by rw [e]; exact splitT_mem_image hA)
  exact Finset.card_image_le.trans (h _ (split_mem_verts_sdiff hp hA hu)
    ⟨some w, (splitEnd_mem_comp hp hA hB).1 hw, hX w hwX hwt⟩)
lemma sp_t_mem_S {W : Type*} {m : ℕ} {E : PDisc W m} {P : Pairing m} (L : E.Linkage P)
    (i : Fin m) : E.t i ∈ L.S :=
  Finset.mem_insert_of_mem (Finset.mem_biUnion.2
    ⟨i, Finset.mem_univ _, List.mem_toFinset.2 (List.mem_of_mem_head? (L.isPath i).2.1)⟩)
lemma splitEnd_A_mem_S {P' : Pairing (n + 1)} (L : (D.splitEnd j p hp).Linkage P') :
    some (D.t j) ∈ L.S := by
  have := sp_t_mem_S L (Fin.castSucc j)
  rwa [splitEnd_t, splitT_castSucc] at this
lemma splitEnd_B_mem_S {P' : Pairing (n + 1)} (L : (D.splitEnd j p hp).Linkage P') :
    none ∈ L.S := by
  have := sp_t_mem_S L j.succ
  rwa [splitEnd_t, splitT_succ] at this
end tutte
section paths
variable {D j} {p : ℕ} (hp : D.SplitOK j p)
theorem splitEnd_isPath_proj {l : List (Option V)} (hl : (D.splitEnd j p hp).Γ.IsPath l)
    (hAB : ¬ (some (D.t j) ∈ l ∧ none ∈ l)) : D.Γ.IsPath (l.map (D.splitProj j)) := by
  obtain ⟨hne, hch, hnd, hv⟩ := hl
  refine ⟨fun h => hne (List.map_eq_nil_iff.1 h), ?_, ?_, ?_⟩
  · exact List.isChain_map_of_isChain _ (fun a b h => splitAdj_proj h) hch
  · refine hnd.map_on (fun x hx y hy e => ?_)
    by_cases hxt : D.splitProj j x = D.t j
    · have hyt : D.splitProj j y = D.t j := e.symm.trans hxt
      rcases splitProj_eq_t_iff.1 hxt with rfl | rfl <;>
        rcases splitProj_eq_t_iff.1 hyt with rfl | rfl
      · rfl
      · exact absurd ⟨hy, hx⟩ hAB
      · exact absurd ⟨hx, hy⟩ hAB
      · rfl
    · rw [splitProj_eq_some rfl hxt, splitProj_eq_some e.symm hxt]
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    have := hv x hx
    rcases x with _ | v
    · exact D.Γ.adj_mem sp_adj_tω
    · exact Finset.some_mem_insertNone.1 this
theorem splitEnd_isPathFT_proj {l : List (Option V)} {x y : Option V}
    (hl : (D.splitEnd j p hp).Γ.IsPathFT l x y) (hAB : ¬ (some (D.t j) ∈ l ∧ none ∈ l)) :
    D.Γ.IsPathFT (l.map (D.splitProj j)) (D.splitProj j x) (D.splitProj j y) :=
  ⟨splitEnd_isPath_proj hp hl.1 hAB, by rw [List.head?_map, hl.2.1]; rfl,
    by rw [List.getLast?_map, hl.2.2]; rfl⟩
theorem splitEnd_isPath_some {l : List V} (hl : D.Γ.IsPath l) (ht : D.t j ∉ l) :
    (D.splitEnd j p hp).Γ.IsPath (l.map some) := by
  obtain ⟨hne, hch, hnd, hv⟩ := hl
  refine ⟨fun h => hne (List.map_eq_nil_iff.1 h), ?_, hnd.map (Option.some_injective _), ?_⟩
  · rw [List.isChain_map]
    refine (List.isChain_isInfix l).imp fun a b h => ?_
    have ha : a ∈ l := h.subset (by simp)
    have hb : b ∈ l := h.subset (by simp)
    exact (splitAdj_some_some (fun e => ht (e ▸ ha)) (fun e => ht (e ▸ hb))).2
      (List.isChain_pair.1 (hch.subseg h))
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    exact Finset.some_mem_insertNone.2 (hv x hx)
theorem splitEnd_isPathFT_some {l : List V} {x y : V} (hl : D.Γ.IsPathFT l x y)
    (ht : D.t j ∉ l) : (D.splitEnd j p hp).Γ.IsPathFT (l.map some) (some x) (some y) :=
  ⟨splitEnd_isPath_some hp hl.1 ht, by rw [List.head?_map, hl.2.1]; rfl,
    by rw [List.getLast?_map, hl.2.2]; rfl⟩
theorem splitEnd_isPathFT_cons {l : List V} {a y : V} {c : Option V}
    (hl : D.Γ.IsPathFT (D.t j :: l) (D.t j) y) (ha : l.head? = some a)
    (hc : (D.splitEnd j p hp).Γ.adj c (some a)) (hct : D.splitProj j c = D.t j) :
    (D.splitEnd j p hp).Γ.IsPathFT (c :: l.map some) c (some y) := by
  obtain ⟨⟨-, hch, hnd, hv⟩, -, hlast⟩ := hl
  have hlne : l ≠ [] := fun h => by rw [h] at ha; cases ha
  have ht : D.t j ∉ l := (List.nodup_cons.1 hnd).1
  have hl' : D.Γ.IsPath l :=
    ⟨hlne, (List.isChain_cons.1 hch).2, (List.nodup_cons.1 hnd).2,
      fun z hz => hv z (List.mem_cons_of_mem _ hz)⟩
  obtain ⟨hne', hch', hnd', hv'⟩ := splitEnd_isPath_some hp hl' ht
  obtain ⟨b, l', rfl⟩ := List.exists_cons_of_ne_nil hlne
  simp only [List.head?_cons, Option.some.injEq] at ha
  subst ha
  refine ⟨⟨List.cons_ne_nil _ _, ?_, ?_, ?_⟩, rfl, ?_⟩
  · rw [List.map_cons, List.isChain_cons_cons]
    rw [List.map_cons] at hch'
    exact ⟨hc, hch'⟩
  · refine List.nodup_cons.2 ⟨fun hcm => ?_, hnd'⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hcm
    exact ht (by rw [← hct]; exact hz)
  · intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact (D.splitEnd j p hp).Γ.adj_mem hc
    · exact hv' z hz
  · rw [List.getLast?_cons_cons] at hlast
    rw [List.map_cons, List.getLast?_cons_cons, ← List.map_cons, List.getLast?_map, hlast]
    rfl
end paths
end PDisc
end GNW
end

-- === MOD 232: GNW.TorusFiveDiscWSplit ===
section
open Classical
namespace GNW
namespace PDisc
variable {V : Type*} {n : ℕ} (D : PDisc V n) (j : Fin n)
public def splitR (p : ℕ) (R : V → V → Prop) (x y : Option V) : Prop :=
  D.splitAdj j p x y ∧ R (D.splitProj j x) (D.splitProj j y)
variable {D j}
lemma ws_t_of_old (i : Fin n) : ∃ i' : Fin (n + 1), D.splitT j i' = some (D.t i) := by
  by_cases hi : i.val ≤ j.val
  · refine ⟨Fin.castSucc i, ?_⟩
    have hne : Fin.castSucc i ≠ j.succ := fun e => by
      have := congrArg Fin.val e; simp at this; omega
    rw [splitT_of_ne hne]
    congr 2
    apply Fin.ext
    rw [splitIdx_val, if_pos (by simpa using hi)]
    simp
  · refine ⟨i.succ, ?_⟩
    have hne : i.succ ≠ j.succ := fun e => hi (by rw [Fin.succ_inj] at e; rw [e])
    rw [splitT_of_ne hne]
    congr 2
    apply Fin.ext
    rw [splitIdx_val, if_neg (by simp; omega)]
    simp
theorem exists_linkage_split (R : V → V → Prop)
    (hadj : ∀ u v, R u v → D.Γ.adj u v)
    (hω : ∀ u, ¬ R u D.ω)
    (hout : ∀ u v w, u ≠ D.t j → R u v → R u w → v = w)
    (hin : ∀ u v w, R u w → R v w → u = v)
    (hbal : ∀ v, (∀ i, D.t i ≠ v) → ((∃ u, R u v) ↔ ∃ w, R v w))
    (hend : ∀ i, (∃ u, R u (D.t i)) → ∀ w, ¬ R (D.t i) w)
    {a b : V} (ha : R (D.t j) a) (hb : R (D.t j) b) (hab : a ≠ b)
    (hj : ∀ w, R (D.t j) w → w = a ∨ w = b) :
    ∃ p, ∃ hp : D.SplitOK j p, ∃ (Q : Pairing (n + 1)) (L : (D.splitEnd j p hp).Linkage Q),
      (∀ i, (∃ w, R (D.t (splitIdx j i)) w) →
        ((L.path i).map (D.splitProj j)).IsChain R ∧ ∃ u, R u (D.t (splitIdx j (Q.π i)))) ∧
      (∀ i, (∃ u, R u (D.t (splitIdx j i))) →
        ((L.path i).map (D.splitProj j)).reverse.IsChain R ∧
          ∃ w, R (D.t (splitIdx j (Q.π i))) w) ∧
      (∀ i, (∀ w, ¬ R (D.t (splitIdx j i)) w) → (∀ u, ¬ R u (D.t (splitIdx j i))) → Q.π i = i) := by
  have hjin : ∀ x, ¬ R x (D.t j) := fun x hx => hend j ⟨x, hx⟩ a ha
  have haω : a ≠ D.ω := fun e => hω _ (e ▸ ha)
  have hbω : b ≠ D.ω := fun e => hω _ (e ▸ hb)
  obtain ⟨p, hp, hAB⟩ := exists_splitOK (hadj _ _ ha) (hadj _ _ hb) haω hbω hab
  have hA1 : ∀ w, R (D.t j) w → D.InA j p w → ∀ w', R (D.t j) w' → D.InA j p w' → w = w' := by
    intro w hw hwA w' hw' hw'A
    rcases hAB with ⟨haA, hbB⟩ | ⟨hbA, haB⟩
    · rcases hj w hw with rfl | rfl <;> rcases hj w' hw' with rfl | rfl
      · rfl
      · exact absurd hw'A hbB.2.2
      · exact absurd hwA hbB.2.2
      · rfl
    · rcases hj w hw with rfl | rfl <;> rcases hj w' hw' with rfl | rfl
      · rfl
      · exact absurd hwA haB.2.2
      · exact absurd hw'A haB.2.2
      · rfl
  have hB1 : ∀ w, R (D.t j) w → D.InB j p w → ∀ w', R (D.t j) w' → D.InB j p w' → w = w' := by
    intro w hw hwB w' hw' hw'B
    rcases hAB with ⟨haA, hbB⟩ | ⟨hbA, haB⟩
    · rcases hj w hw with rfl | rfl <;> rcases hj w' hw' with rfl | rfl
      · rfl
      · exact absurd haA hwB.2.2
      · exact absurd haA hw'B.2.2
      · rfl
    · rcases hj w hw with rfl | rfl <;> rcases hj w' hw' with rfl | rfl
      · rfl
      · exact absurd hbA hw'B.2.2
      · exact absurd hbA hwB.2.2
      · rfl
  set R' := D.splitR j p R with hR'
  have hsome : ∀ {y : Option V}, D.splitProj j y ≠ D.t j → y = some (D.splitProj j y) :=
    fun h => splitProj_eq_some rfl h
  have hR'adj : ∀ {x y}, R' x y → (D.splitEnd j p hp).Γ.adj x y := fun h => h.1
  have hR'ω : ∀ x, ¬ R' x (D.splitEnd j p hp).ω := fun x h => hω _ h.2
  have hR'out : ∀ {x y z}, R' x y → R' x z → y = z := by
    intro x y z hy hz
    have hy' : D.splitProj j y ≠ D.t j := fun e => hjin _ (e ▸ hy.2)
    have hz' : D.splitProj j z ≠ D.t j := fun e => hjin _ (e ▸ hz.2)
    rw [hsome hy', hsome hz']
    by_cases hx : D.splitProj j x = D.t j
    · rcases splitProj_eq_t_iff.1 hx with rfl | rfl
      ·
        have h1 := (splitAdj_B_iff _).1 (show D.splitAdj j p none (some (D.splitProj j y)) from
          hsome hy' ▸ hy.1)
        have h2 := (splitAdj_B_iff _).1 (show D.splitAdj j p none (some (D.splitProj j z)) from
          hsome hz' ▸ hz.1)
        have hyω : D.splitProj j y ≠ D.ω := fun e => hω _ (e ▸ hy.2)
        have hzω : D.splitProj j z ≠ D.ω := fun e => hω _ (e ▸ hz.2)
        rw [hB1 _ hy.2 (h1.resolve_left hyω) _ hz.2 (h2.resolve_left hzω)]
      · have h1 := (splitAdj_A_iff hp _).1 (show D.splitAdj j p (some (D.t j))
          (some (D.splitProj j y)) from hsome hy' ▸ hy.1)
        have h2 := (splitAdj_A_iff hp _).1 (show D.splitAdj j p (some (D.t j))
          (some (D.splitProj j z)) from hsome hz' ▸ hz.1)
        have hyω : D.splitProj j y ≠ D.ω := fun e => hω _ (e ▸ hy.2)
        have hzω : D.splitProj j z ≠ D.ω := fun e => hω _ (e ▸ hz.2)
        rw [hA1 _ hy.2 (h1.resolve_left hyω) _ hz.2 (h2.resolve_left hzω)]
    · rw [hout _ _ _ hx hy.2 hz.2]
  have hR'in : ∀ {x y z}, R' x z → R' y z → x = y := by
    intro x y z hx hy
    have hz' : D.splitProj j z ≠ D.t j := fun e => hjin _ (e ▸ hx.2)
    have hzω : D.splitProj j z ≠ D.ω := fun e => hω _ (e ▸ hx.2)
    have hxy := hin _ _ _ hx.2 hy.2
    by_cases hxt : D.splitProj j x = D.t j
    · have hyt : D.splitProj j y = D.t j := hxy ▸ hxt
      have hzs := hsome hz'
      have cls : ∀ {w : Option V}, D.splitProj j w = D.t j → D.splitAdj j p w z →
          (w = none ∧ D.InB j p (D.splitProj j z)) ∨
            (w = some (D.t j) ∧ D.InA j p (D.splitProj j z)) := by
        intro w hw hwz
        rcases splitProj_eq_t_iff.1 hw with rfl | rfl
        · exact Or.inl ⟨rfl, ((splitAdj_B_iff _).1 (hzs ▸ hwz)).resolve_left hzω⟩
        · exact Or.inr ⟨rfl, ((splitAdj_A_iff hp _).1 (hzs ▸ hwz)).resolve_left hzω⟩
      rcases cls hxt hx.1 with ⟨rfl, hB⟩ | ⟨rfl, hA⟩ <;>
        rcases cls hyt hy.1 with ⟨rfl, hB'⟩ | ⟨rfl, hA'⟩
      · rfl
      · exact absurd hA' hB.2.2
      · exact absurd hA hB'.2.2
      · rfl
    · have hyt : D.splitProj j y ≠ D.t j := hxy ▸ hxt
      rw [hsome hxt, hsome hyt, hxy]
  have hR'bal : ∀ v', (∀ i, (D.splitEnd j p hp).t i ≠ v') →
      ((∃ u', R' u' v') ↔ ∃ w', R' v' w') := by
    intro v' hv'
    cases v' with
    | none => exact absurd splitT_succ (hv' j.succ)
    | some v =>
      have hvt : ∀ i, D.t i ≠ v := by
        intro i e
        obtain ⟨i', hi'⟩ := ws_t_of_old (D := D) (j := j) i
        exact hv' i' (by rw [splitEnd_t, hi', e])
      have hvj : v ≠ D.t j := fun e => hvt j e.symm
      by_cases hvω : v = D.ω
      · subst hvω
        constructor
        · rintro ⟨u', hu'⟩
          exact absurd hu'.2 (hω _)
        · rintro ⟨w', hw'⟩
          obtain ⟨u, hu⟩ := (hbal _ hvt).2 ⟨_, hw'.2⟩
          exact absurd hu (hω _)
      · have hlift : ∀ z, D.Γ.adj v z → D.splitAdj j p (some v) (D.splitLift j p v z) := by
          intro z hz
          refine (splitAdj_gen_iff hvω hvj _).2 ⟨by rw [splitProj_lift]; exact hz, ?_⟩
          rw [splitProj_lift]
        constructor
        · rintro ⟨u', hu'⟩
          obtain ⟨w, hw⟩ := (hbal _ hvt).1 ⟨_, hu'.2⟩
          exact ⟨D.splitLift j p v w, hlift w (hadj _ _ hw), by rw [splitProj_lift]; exact hw⟩
        · rintro ⟨w', hw'⟩
          obtain ⟨u, hu⟩ := (hbal _ hvt).2 ⟨_, hw'.2⟩
          exact ⟨D.splitLift j p v u, splitAdj_symm (hlift u (D.Γ.adj_symm (hadj _ _ hu))),
            by rw [splitProj_lift]; exact hu⟩
  have hR'end : ∀ i, (∃ u', R' u' ((D.splitEnd j p hp).t i)) →
      ∀ w', ¬ R' ((D.splitEnd j p hp).t i) w' := by
    intro i ⟨u', hu'⟩ w' hw'
    rw [splitEnd_t] at hu' hw'
    have h1 := hu'.2
    have h2 := hw'.2
    rw [splitT_proj] at h1 h2
    exact hend _ ⟨_, h1⟩ _ h2
  obtain ⟨Q, L, h1, h2, h3⟩ := exists_linkage_of_digraph (D.splitEnd j p hp) R' hR'adj hR'ω
    hR'out hR'in hR'bal hR'end
  have hto : ∀ i, (∃ w, R (D.t (splitIdx j i)) w) → ∃ w', R' (D.splitT j i) w' := by
    intro i ⟨w, hw⟩
    by_cases hij : splitIdx j i = j
    ·
      have hi : i = Fin.castSucc j ∨ i = j.succ := by
        have := congrArg Fin.val hij
        rw [splitIdx_val] at this
        split_ifs at this with hle
        · left; exact Fin.ext (by simpa using this)
        · right; exact Fin.ext (by simp; omega)
      rcases hi with rfl | rfl
      · rw [splitT_castSucc]
        rcases hAB with ⟨haA, -⟩ | ⟨hbA, -⟩
        · exact ⟨some a, (splitAdj_A_iff hp _).2 (Or.inr haA), ha⟩
        · exact ⟨some b, (splitAdj_A_iff hp _).2 (Or.inr hbA), hb⟩
      · rw [splitT_succ]
        rcases hAB with ⟨-, hbB⟩ | ⟨-, haB⟩
        · exact ⟨some b, (splitAdj_B_iff _).2 (Or.inr hbB), hb⟩
        · exact ⟨some a, (splitAdj_B_iff _).2 (Or.inr haB), ha⟩
    · have hne : i ≠ j.succ := fun e => hij (by rw [e, splitIdx_succ])
      rw [splitT_of_ne hne]
      have hwω : w ≠ D.ω := fun e => hω _ (e ▸ hw)
      have hti : D.t (splitIdx j i) ≠ D.t j := fun e => hij (D.t_inj e)
      have hti' : D.t (splitIdx j i) ≠ D.ω := sp_tk_ne_ω _
      exact ⟨D.splitLift j p (D.t (splitIdx j i)) w, (splitAdj_gen_iff hti' hti _).2
        ⟨by rw [splitProj_lift]; exact hadj _ _ hw, by rw [splitProj_lift]⟩,
        by rw [splitProj_lift]; exact hw⟩
  have hti_in : ∀ i, (∃ u, R u (D.t (splitIdx j i))) → ∃ u', R' u' (D.splitT j i) := by
    intro i ⟨u, hu⟩
    have hij : splitIdx j i ≠ j := fun e => hjin u (e ▸ hu)
    have hne : i ≠ j.succ := fun e => hij (by rw [e, splitIdx_succ])
    rw [splitT_of_ne hne]
    have hti : D.t (splitIdx j i) ≠ D.t j := fun e => hij (D.t_inj e)
    have hti' : D.t (splitIdx j i) ≠ D.ω := sp_tk_ne_ω _
    exact ⟨D.splitLift j p (D.t (splitIdx j i)) u, splitAdj_symm ((splitAdj_gen_iff hti' hti _).2
      ⟨by rw [splitProj_lift]; exact D.Γ.adj_symm (hadj _ _ hu), by rw [splitProj_lift]⟩),
      by rw [splitProj_lift]; exact hu⟩
  have hchain : ∀ l : List (Option V), l.IsChain R' → (l.map (D.splitProj j)).IsChain R := by
    intro l hl
    rw [List.isChain_map]
    exact hl.imp fun _ _ h => h.2
  refine ⟨p, hp, Q, L, fun i hi => ?_, fun i hi => ?_, fun i hno hni => ?_⟩
  · obtain ⟨hc, u', hu'⟩ := h1 i (hto i hi)
    refine ⟨hchain _ hc, D.splitProj j u', ?_⟩
    have := hu'.2
    rwa [splitEnd_t, splitT_proj] at this
  · obtain ⟨hc, w', hw'⟩ := h2 i (hti_in i hi)
    refine ⟨?_, D.splitProj j w', ?_⟩
    · rw [← List.map_reverse]; exact hchain _ hc
    · have := hw'.2
      rwa [splitEnd_t, splitT_proj] at this
  · refine h3 i (fun w' hw' => ?_) (fun u' hu' => ?_)
    · have := hw'.2
      rw [splitEnd_t, splitT_proj] at this
      exact hno _ this
    · have := hu'.2
      rw [splitEnd_t, splitT_proj] at this
      exact hni _ this
end PDisc
end GNW
end

-- === MOD 233: GNW.TorusFiveDiscWPair ===
section
namespace GNW.FiveW
lemma ws_rev {n : ℕ} (Q : Pairing n) (hnc : Q.NonCrossing) {i i' : Fin n} (hii : i < i')
    (h1 : i' < Q.π i) : Q.π i' < Q.π i := by
  rcases lt_trichotomy (Q.π i') (Q.π i) with h | h | h
  · exact h
  · exfalso
    have := congrArg Q.π h
    rw [Q.invol, Q.invol] at this
    exact absurd this (ne_of_gt hii)
  · exact absurd h (fun h' => hnc i i' hii h1 h')
lemma ws_dec_eq (f : ℕ → ℕ) (l w h : ℕ)
    (hdec : ∀ i i', l ≤ i → i < i' → i' < l + h → f i' < f i)
    (hrange : ∀ i, l ≤ i → i < l + h → w ≤ f i ∧ f i < w + h) :
    ∀ i, l ≤ i → i < l + h → f i = l + w + h - 1 - i := by
  have hup : ∀ d, d < h → f (l + d) + d ≤ w + h - 1 := by
    intro d hd
    induction d with
    | zero => have := (hrange l le_rfl (by omega)).2; simp only [Nat.add_zero]; omega
    | succ d ih =>
      have h1 := ih (by omega)
      have h2 := hdec (l + d) (l + (d + 1)) (by omega) (by omega) (by omega)
      omega
  have hlo : ∀ d, d < h → w + d ≤ f (l + h - 1 - d) := by
    intro d hd
    induction d with
    | zero => have := (hrange (l + h - 1 - 0) (by omega) (by omega)).1; omega
    | succ d ih =>
      have h1 := ih (by omega)
      have h2 := hdec (l + h - 1 - (d + 1)) (l + h - 1 - d) (by omega) (by omega) (by omega)
      omega
  intro i hi1 hi2
  have a := hup (i - l) (by omega)
  have b := hlo (l + h - 1 - i) (by omega)
  rw [show l + (i - l) = i by omega] at a
  rw [show l + h - 1 - (l + h - 1 - i) = i by omega] at b
  omega
theorem ws_pair_gen {N : ℕ} (Q : Pairing N) (hnc : Q.NonCrossing) (h : ℕ) (σ τ : ℕ → ℕ)
    (hσ : ∀ k k', k < k' → k' < h → σ k < σ k') (hτ : ∀ k k', k < k' → k' < h → τ k < τ k')
    (hστ : ∀ k k', k < h → k' < h → σ k < τ k') (hσN : ∀ k, k < h → σ k < N)
    (hmap : ∀ k (hk : k < h), ∃ k', k' < h ∧ (Q.π ⟨σ k, hσN k hk⟩).val = τ k') :
    ∀ k (hk : k < h), (Q.π ⟨σ k, hσN k hk⟩).val = τ (h - 1 - k) := by
  choose! g hg using hmap
  have hτr : ∀ k k', k < h → k' < h → τ k < τ k' → k < k' := by
    intro k k' hk hk' hlt
    by_contra hc
    rcases Nat.lt_or_ge k' k with h1 | h1
    · exact absurd (hτ k' k h1 hk) (by omega)
    · have : k = k' := by omega
      subst this; omega
  have hdec : ∀ i i', 0 ≤ i → i < i' → i' < 0 + h → g i' < g i := by
    intro i i' _ hii hi'
    have hi : i < h := by omega
    have h1 := (hg i hi).2
    have h2 := (hg i' (by omega)).2
    have hrev := ws_rev Q hnc (i := ⟨σ i, hσN i hi⟩) (i' := ⟨σ i', hσN i' (by omega)⟩)
      (by simp [Fin.lt_def]; exact hσ i i' hii (by omega))
      (by simp [Fin.lt_def]; rw [h1]; exact hστ i' (g i) (by omega) (hg i hi).1)
    simp only [Fin.lt_def] at hrev
    rw [h1, h2] at hrev
    exact hτr _ _ (hg i' (by omega)).1 (hg i hi).1 hrev
  have key := ws_dec_eq g 0 0 h hdec (fun i _ hi => ⟨Nat.zero_le _, by simpa using (hg i (by omega)).1⟩)
  intro k hk
  rw [(hg k hk).2, key k (Nat.zero_le _) (by omega)]
  congr 1
  omega
end GNW.FiveW
end

-- === MOD 234: GNW.DiscLinkNonCross ===
section
namespace GNW
namespace PDisc
variable {V : Type*} {n : ℕ} {D : PDisc V n}
theorem Linkage.nonCrossing {P : Pairing n} (L : D.Linkage P) : P.NonCrossing := by
  intro i j hij hjπ hπ
  exact D.crossing hij hjπ hπ (L.isPath i) (L.isPath j) (L.avoid i) (L.avoid j)
    (L.disj i j (ne_of_gt hij) (ne_of_lt hjπ))
end PDisc
end GNW
end

-- === MOD 235: GNW.TorusFiveDiscWMain ===
section
open Classical
namespace GNW.FiveW
open PDisc FiveFlip
variable {V : Type*}
theorem flip_core {n : ℕ} (D : PDisc V n) (E : V → V → Prop)
    (hadjE : ∀ a b, E a b → D.Γ.adj a b) (hωE : ∀ a, ¬ E a D.ω)
    (houtE : ∀ a b c, E a b → E a c → b = c) (hinE : ∀ a b c, E a c → E b c → a = b)
    (hbalE : ∀ a, (∀ i, D.t i ≠ a) → ((∃ x, E x a) ↔ ∃ w, E a w))
    (hendE : ∀ i, (∃ x, E x (D.t i)) → ∀ w, ¬ E (D.t i) w)
    {u v : ℕ → V} {t : ℕ} (ht : 1 ≤ t) (hE : ∀ j ≤ t, E (u j) (v j))
    (hu : ∀ i ≤ t, ∀ j ≤ t, u i = u j → i = j)
    (hins : ∀ j < t, u (j + 1) ≠ v j → D.Γ.adj (u (j + 1)) (v j))
    {i₀ j : Fin n} (hu0 : u 0 = D.t i₀) (hut : u t = D.t j)
    (hy : ∀ x, ¬ E x (u t)) :
    ∃ p, ∃ hp : D.SplitOK j p, ∃ (Q : Pairing (n + 1)) (L : (D.splitEnd j p hp).Linkage Q),
      (∀ i, (∃ w, flipR E u v t (D.t (splitIdx j i)) w) →
        ((L.path i).map (D.splitProj j)).IsChain (flipR E u v t) ∧
          ∃ a, flipR E u v t a (D.t (splitIdx j (Q.π i)))) ∧
      (∀ i, (∃ a, flipR E u v t a (D.t (splitIdx j i))) →
        ((L.path i).map (D.splitProj j)).reverse.IsChain (flipR E u v t) ∧
          ∃ w, flipR E u v t (D.t (splitIdx j (Q.π i))) w) ∧
      (∀ i, (∀ w, ¬ flipR E u v t (D.t (splitIdx j i)) w) →
        (∀ a, ¬ flipR E u v t a (D.t (splitIdx j i))) → Q.π i = i) := by
  obtain ⟨-, h1, h2, hne, hj⟩ := flip_ut houtE hinE hE hu ht hy
  rw [hut] at h1 h2 hj
  refine PDisc.exists_linkage_split (R := flipR E u v t) ?_ ?_ ?_ ?_ ?_ ?_ h1 h2 hne hj
  · rintro a b (⟨hab, -⟩ | ⟨k, hk, rfl, rfl, hne'⟩)
    · exact hadjE _ _ hab
    · exact hins k hk hne'
  · rintro a (⟨hab, -⟩ | ⟨k, hk, -, he, -⟩)
    · exact hωE _ hab
    · exact hωE _ (he ▸ hE k hk.le)
  · intro a b c ha hb hc
    rcases flip_out_unique houtE hE hu hb hc with h | ⟨h, -⟩
    · exact h
    · exact absurd (h.trans hut) ha
  · intro a b c ha hb
    exact flip_in_unique houtE hinE hE hu ha hb
  · intro a ha
    exact flip_bal houtE hinE hE hu ht (fun e => ha i₀ (by rw [← hu0, e]))
      (fun e => ha j (by rw [← hut, e])) (hbalE a ha)
  · intro i hi w
    exact flip_end houtE hinE hE hu ht (hendE i) hi w
lemma wm_idx {n : ℕ} (j : Fin n) (i : Fin (n + 1)) :
    (splitIdx j i).val = if i.val ≤ j.val then i.val else i.val - 1 := splitIdx_val (j := j) i
lemma wm_leaves {N : ℕ} (Q : Pairing N) (a b c : Fin N)
    (h : ∀ i, i ≠ a → i ≠ b → i ≠ c → Q.π i ≠ i ∧ (Q.π i).val ≠ (i.val + 1) % N) :
    Q.leaves.card ≤ 3 := by
  have hsub : Q.leaves ⊆ {a, b, c} := by
    intro i hi
    simp only [Pairing.leaves, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hc
    push_neg at hc
    obtain ⟨h1, h2⟩ := h i hc.1 hc.2.1 hc.2.2
    rcases hi with hi | hi
    · exact h1 hi
    · exact h2 hi
  exact (Finset.card_le_card hsub).trans Finset.card_le_three
theorem flip_witness_pos {n h e1 e2 a b : ℕ} (hab : a < b) (hbh : b < h) (he1 : e1 ≤ 1)
    (he2 : e2 ≤ 1) (hn : n = 2 * h + e1 + e2) (D : PDisc V n) (E : V → V → Prop)
    (hadjE : ∀ a b, E a b → D.Γ.adj a b) (hωE : ∀ a, ¬ E a D.ω)
    (houtE : ∀ a b c, E a b → E a c → b = c) (hinE : ∀ a b c, E a c → E b c → a = b)
    (hbalE : ∀ a, (∀ i, D.t i ≠ a) → ((∃ x, E x a) ↔ ∃ w, E a w))
    (hsrc : ∀ i : Fin n, e1 ≤ i.val → i.val < e1 + h →
      (∃ w, E (D.t i) w) ∧ ∀ x, ¬ E x (D.t i))
    (hsnk : ∀ i : Fin n, e1 + h + e2 ≤ i.val →
      (∃ x, E x (D.t i)) ∧ ∀ w, ¬ E (D.t i) w)
    (hskip : ∀ i : Fin n, (i.val < e1 ∨ (e1 + h ≤ i.val ∧ i.val < e1 + h + e2)) →
      (∀ w, ¬ E (D.t i) w) ∧ ∀ x, ¬ E x (D.t i))
    {u v : ℕ → V} {t : ℕ} (ht : 1 ≤ t) (hE : ∀ j ≤ t, E (u j) (v j))
    (hu : ∀ i ≤ t, ∀ j ≤ t, u i = u j → i = j)
    (hins : ∀ j < t, u (j + 1) ≠ v j → D.Γ.adj (u (j + 1)) (v j))
    (hu0 : u 0 = D.t ⟨e1 + a, by omega⟩) (hut : u t = D.t ⟨e1 + b, by omega⟩) :
    ∃ p, ∃ hp : D.SplitOK ⟨e1 + b, by omega⟩ p, ∃ (Q : Pairing (n + 1))
      (L : (D.splitEnd ⟨e1 + b, by omega⟩ p hp).Linkage Q),
      (∀ k (hk : k < h), (Q.π ⟨if k < a then e1 + k else e1 + k + 1,
          by split_ifs <;> omega⟩).val = e1 + h + e2 + 1 + (h - 1 - k)) ∧
      (∀ i : Fin (n + 1), (i.val < e1 ∨ i.val = e1 + a ∨
          (e1 + h + 1 ≤ i.val ∧ i.val < e1 + h + 1 + e2)) → Q.π i = i) ∧
      Q.NonCrossing ∧ Q.leaves.card ≤ 3 ∧
      (∀ k (hk : k < h), ((L.path ⟨if k < a then e1 + k else e1 + k + 1,
          by split_ifs <;> omega⟩).map (D.splitProj ⟨e1 + b, by omega⟩)).IsChain
          (flipR E u v t)) ∧
      (∀ k (hk : k < h), ((L.path ⟨e1 + h + e2 + 1 + k, by omega⟩).map
          (D.splitProj ⟨e1 + b, by omega⟩)).reverse.IsChain (flipR E u v t)) := by
  subst hn
  set j : Fin (2 * h + e1 + e2) := ⟨e1 + b, by omega⟩ with hjdef
  set R := flipR E u v t with hR
  have hendE : ∀ i, (∃ x, E x (D.t i)) → ∀ w, ¬ E (D.t i) w := by
    intro i ⟨x, hx⟩ w hw
    by_cases h1 : i.val < e1 ∨ (e1 + h ≤ i.val ∧ i.val < e1 + h + e2)
    · exact (hskip i h1).2 x hx
    by_cases h2 : e1 ≤ i.val ∧ i.val < e1 + h
    · exact (hsrc i h2.1 h2.2).2 x hx
    · exact (hsnk i (by omega)).2 w hw
  have hy : ∀ x, ¬ E x (u t) := fun x hx =>
    (hsrc j (by simp [hjdef]) (by simp [hjdef]; omega)).2 x (hut ▸ hx)
  obtain ⟨p, hp, Q, L, h1, h2, h3⟩ :=
    flip_core D E hadjE hωE houtE hinE hbalE hendE ht hE hu hins hu0 hut hy
  have hRout_E : ∀ a w, R a w → ∃ w', E a w' := fun a w h =>
    ((flip_out_iff hE hu ht a).1 ⟨w, h⟩).1
  have hRin_E : ∀ a c, R a c → ∃ x, E x c := fun a c h =>
    ((flip_in_iff houtE hinE hE hu c).1 ⟨a, h⟩).1
  have hnone : ∀ k : Fin (2 * h + e1 + e2),
      (k.val < e1 ∨ k.val = e1 + a ∨ (e1 + h ≤ k.val ∧ k.val < e1 + h + e2)) →
      (∀ w, ¬ R (D.t k) w) ∧ ∀ a, ¬ R a (D.t k) := by
    intro k hk
    by_cases hkx : k.val = e1 + a
    · have hk1 : k = ⟨e1 + a, by omega⟩ := Fin.ext hkx
      rw [hk1, ← hu0]
      exact flip_u0 houtE hinE hE hu ht (fun x hx =>
        (hsrc ⟨e1 + a, by omega⟩ (by simp) (by simp; omega)).2 x (hu0 ▸ hx))
    · have hsk : k.val < e1 ∨ (e1 + h ≤ k.val ∧ k.val < e1 + h + e2) := by omega
      exact ⟨fun w hw => by
        obtain ⟨w', hw'⟩ := hRout_E _ _ hw
        exact (hskip k hsk).1 w' hw', fun a ha => by
        obtain ⟨x, hx⟩ := hRin_E _ _ ha
        exact (hskip k hsk).2 x hx⟩
  have hsrcR : ∀ k : Fin (2 * h + e1 + e2), e1 ≤ k.val → k.val < e1 + h → k.val ≠ e1 + a →
      ∃ w, R (D.t k) w := by
    intro k hk1 hk2 hka
    by_cases hkh : k.val = e1 + b
    · have hkj : k = j := Fin.ext hkh
      rw [hkj, ← hut]
      exact ⟨_, (flip_ut houtE hinE hE hu ht hy).2.1⟩
    · refine (flip_out_iff hE hu ht _).2 ⟨(hsrc k hk1 hk2).1, fun e => ?_, ?_⟩
      · have := congrArg Fin.val (D.t_inj (e.trans hu0))
        simp at this; omega
      · rintro ⟨i, hi, he, hl⟩
        have hE' := hE i (by omega)
        rw [← hl, ← he] at hE'
        exact (hsrc k hk1 hk2).2 (u i) hE'
  have hsnkR : ∀ k : Fin (2 * h + e1 + e2), e1 + h + e2 ≤ k.val → ∃ a, R a (D.t k) := by
    intro k hk
    refine (flip_in_iff houtE hinE hE hu _).2 ⟨(hsnk k hk).1, ?_⟩
    rintro ⟨i, hi, he, hl⟩
    exact (hsnk k hk).2 (v (i + 1)) (by rw [he, ← hl]; exact hE (i + 1) (by omega))
  have hRin_k : ∀ k : Fin (2 * h + e1 + e2), (∃ a, R a (D.t k)) → e1 + h + e2 ≤ k.val := by
    intro k ⟨a, ha⟩
    obtain ⟨x, hx⟩ := hRin_E _ _ ha
    by_contra hc
    by_cases h1 : k.val < e1 ∨ (e1 + h ≤ k.val ∧ k.val < e1 + h + e2)
    · exact (hskip k h1).2 x hx
    · exact (hsrc k (by omega) (by omega)).2 x hx
  have hidx : ∀ i : Fin (2 * h + e1 + e2 + 1),
      (splitIdx j i).val = if i.val ≤ e1 + b then i.val else i.val - 1 := fun i => wm_idx j i
  set σ : ℕ → ℕ := fun k => if k < a then e1 + k else e1 + k + 1 with hσdef
  set τ : ℕ → ℕ := fun k => e1 + h + e2 + 1 + k with hτdef
  have hσN : ∀ k, k < h → σ k < 2 * h + e1 + e2 + 1 := fun k hk => by
    simp only [hσdef]; split_ifs <;> omega
  have hτN : ∀ k, k < h → τ k < 2 * h + e1 + e2 + 1 := fun k hk => by
    simp only [hτdef]; omega
  have hσold : ∀ k (hk : k < h), e1 ≤ (splitIdx j ⟨σ k, hσN k hk⟩).val ∧
      (splitIdx j ⟨σ k, hσN k hk⟩).val < e1 + h ∧ (splitIdx j ⟨σ k, hσN k hk⟩).val ≠ e1 + a := by
    intro k hk
    rw [hidx]
    simp only [hσdef]
    split_ifs <;> omega
  have hτold : ∀ k (hk : k < h), e1 + h + e2 ≤ (splitIdx j ⟨τ k, hτN k hk⟩).val := by
    intro k hk
    rw [hidx]
    simp only [hτdef]
    split_ifs <;> omega
  have hmap : ∀ k (hk : k < h), ∃ k', k' < h ∧ (Q.π ⟨σ k, hσN k hk⟩).val = τ k' := by
    intro k hk
    obtain ⟨o1, o2, o3⟩ := hσold k hk
    obtain ⟨-, a', ha'⟩ := h1 _ (hsrcR _ o1 o2 o3)
    have h4 := hRin_k _ ⟨a', ha'⟩
    have h5 := hidx (Q.π ⟨σ k, hσN k hk⟩)
    have := (Q.π ⟨σ k, hσN k hk⟩).isLt
    refine ⟨(Q.π ⟨σ k, hσN k hk⟩).val - (e1 + h + e2 + 1), ?_, ?_⟩
    · split_ifs at h5 <;> omega
    · simp only [hτdef]; split_ifs at h5 <;> omega
  have hnc := L.nonCrossing
  have hpair := ws_pair_gen Q hnc h σ τ
    (fun k k' hkk hk' => by simp only [hσdef]; split_ifs <;> omega)
    (fun k k' hkk hk' => by simp only [hτdef]; omega)
    (fun k k' hk hk' => by simp only [hσdef, hτdef]; split_ifs <;> omega) hσN hmap
  have hfix : ∀ i : Fin (2 * h + e1 + e2 + 1), (i.val < e1 ∨ i.val = e1 + a ∨
      (e1 + h + 1 ≤ i.val ∧ i.val < e1 + h + 1 + e2)) → Q.π i = i := by
    intro i hi
    have hk := hidx i
    have hk3 : (splitIdx j i).val < e1 ∨ (splitIdx j i).val = e1 + a ∨
        (e1 + h ≤ (splitIdx j i).val ∧ (splitIdx j i).val < e1 + h + e2) := by
      split_ifs at hk <;> omega
    exact h3 i (hnone _ hk3).1 (hnone _ hk3).2
  have hsink : ∀ k (hk : k < h), (Q.π ⟨τ k, hτN k hk⟩).val = σ (h - 1 - k) := by
    intro k hk
    have e := hpair (h - 1 - k) (by omega)
    rw [show h - 1 - (h - 1 - k) = k by omega] at e
    have e2' : Q.π ⟨σ (h - 1 - k), hσN _ (by omega)⟩ = ⟨τ k, hτN k hk⟩ := Fin.ext e
    rw [← e2', Q.invol]
  refine ⟨p, hp, Q, L, fun k hk => hpair k hk, hfix, hnc, ?_, fun k hk => ?_, fun k hk => ?_⟩
  · refine wm_leaves Q ⟨if e1 = 1 then 0 else 2 * h + e1 + e2, by split_ifs <;> omega⟩
      ⟨e1 + a, by omega⟩ ⟨if e2 = 1 then e1 + h + 1 else e1 + h, by split_ifs <;> omega⟩
      fun i hc1 hc2 hc3 => ?_
    have hc1' : i.val ≠ (if e1 = 1 then 0 else 2 * h + e1 + e2) := fun e => hc1 (Fin.ext e)
    have hc2' : i.val ≠ e1 + a := fun e => hc2 (Fin.ext e)
    have hc3' : i.val ≠ (if e2 = 1 then e1 + h + 1 else e1 + h) := fun e => hc3 (Fin.ext e)
    have hiN := i.isLt
    by_cases hlo : i.val ≤ e1 + h
    ·
      have he1i : e1 ≤ i.val := by split_ifs at hc1' <;> omega
      set k := if i.val < e1 + a then i.val - e1 else i.val - e1 - 1 with hkdef
      have hk : k < h := by simp only [hkdef]; split_ifs <;> split_ifs at hc3' <;> omega
      have hσk : σ k = i.val := by simp only [hσdef, hkdef]; split_ifs <;> omega
      have e := hpair k hk
      simp only [hτdef] at e
      have hi' : i = ⟨σ k, hσN k hk⟩ := Fin.ext hσk.symm
      rw [← hi'] at e
      refine ⟨fun h' => ?_, fun h' => ?_⟩
      · have := congrArg Fin.val h'; omega
      · rw [e] at h'
        rw [Nat.mod_eq_of_lt (by omega)] at h'
        simp only [hkdef] at h'
        split_ifs at h' <;> split_ifs at hc3' <;> omega
    ·
      have hsk : e1 + h + e2 + 1 ≤ i.val := by split_ifs at hc3' <;> omega
      set k := i.val - (e1 + h + e2 + 1) with hkdef
      have hk : k < h := by omega
      have hi' : i = ⟨τ k, hτN k hk⟩ := Fin.ext (by simp only [hτdef, hkdef]; omega)
      have e := hsink k hk
      rw [← hi'] at e
      refine ⟨fun h' => ?_, fun h' => ?_⟩
      · have := congrArg Fin.val h'
        simp only [hσdef] at e; split_ifs at e <;> omega
      · rw [e] at h'
        by_cases hl : i.val + 1 < 2 * h + e1 + e2 + 1
        · rw [Nat.mod_eq_of_lt hl] at h'
          simp only [hσdef] at h'; split_ifs at h' <;> omega
        · have : i.val + 1 = 2 * h + e1 + e2 + 1 := by omega
          rw [this, Nat.mod_self] at h'
          simp only [hσdef] at h'
          split_ifs at h' with hh1 <;> split_ifs at hc1' <;> omega
  · obtain ⟨o1, o2, o3⟩ := hσold k hk
    exact (h1 _ (hsrcR _ o1 o2 o3)).1
  · exact (h2 _ (hsnkR _ (hτold k hk))).1
theorem flip_witness_neg {n h e1 e2 a b : ℕ} (hab : a < b) (hbh : b < h) (he1 : e1 ≤ 1)
    (he2 : e2 ≤ 1) (hn : n = 2 * h + e1 + e2) (D : PDisc V n) (E : V → V → Prop)
    (hadjE : ∀ a b, E a b → D.Γ.adj a b) (hωE : ∀ a, ¬ E a D.ω)
    (houtE : ∀ a b c, E a b → E a c → b = c) (hinE : ∀ a b c, E a c → E b c → a = b)
    (hbalE : ∀ a, (∀ i, D.t i ≠ a) → ((∃ x, E x a) ↔ ∃ w, E a w))
    (hsrc : ∀ i : Fin n, e1 ≤ i.val → i.val < e1 + h →
      (∃ w, E (D.t i) w) ∧ ∀ x, ¬ E x (D.t i))
    (hsnk : ∀ i : Fin n, e1 + h + e2 ≤ i.val →
      (∃ x, E x (D.t i)) ∧ ∀ w, ¬ E (D.t i) w)
    (hskip : ∀ i : Fin n, (i.val < e1 ∨ (e1 + h ≤ i.val ∧ i.val < e1 + h + e2)) →
      (∀ w, ¬ E (D.t i) w) ∧ ∀ x, ¬ E x (D.t i))
    {u v : ℕ → V} {t : ℕ} (ht : 1 ≤ t) (hE : ∀ j ≤ t, E (u j) (v j))
    (hu : ∀ i ≤ t, ∀ j ≤ t, u i = u j → i = j)
    (hins : ∀ j < t, u (j + 1) ≠ v j → D.Γ.adj (u (j + 1)) (v j))
    (hv0 : v 0 = D.t ⟨e1 + h + e2 + (h - 1 - a), by omega⟩)
    (hvt : v t = D.t ⟨e1 + h + e2 + (h - 1 - b), by omega⟩) :
    ∃ p, ∃ hp : D.SplitOK ⟨e1 + h + e2 + (h - 1 - a), by omega⟩ p, ∃ (Q : Pairing (n + 1))
      (L : (D.splitEnd ⟨e1 + h + e2 + (h - 1 - a), by omega⟩ p hp).Linkage Q),
      (∀ k (hk : k < h), (Q.π ⟨e1 + k, by omega⟩).val =
        if h - 1 - k < h - 1 - b then e1 + h + e2 + (h - 1 - k)
        else e1 + h + e2 + (h - 1 - k) + 1) ∧
      (∀ i : Fin (n + 1), (i.val < e1 ∨ (e1 + h ≤ i.val ∧ i.val < e1 + h + e2) ∨
          i.val = e1 + h + e2 + (h - 1 - b)) → Q.π i = i) ∧
      Q.NonCrossing ∧ Q.leaves.card ≤ 3 ∧
      (∀ m (hm : m < h), ((L.path ⟨if m < h - 1 - b then e1 + h + e2 + m
          else e1 + h + e2 + m + 1, by split_ifs <;> omega⟩).map
          (D.splitProj ⟨e1 + h + e2 + (h - 1 - a), by omega⟩)).IsChain
          (flipR (fun a b => E b a) (fun j => v (t - j)) (fun j => u (t - j)) t)) ∧
      (∀ k (hk : k < h), ((L.path ⟨e1 + k, by omega⟩).map
          (D.splitProj ⟨e1 + h + e2 + (h - 1 - a), by omega⟩)).reverse.IsChain
          (flipR (fun a b => E b a) (fun j => v (t - j)) (fun j => u (t - j)) t)) := by
  subst hn
  set w₀ := e1 + h + e2 with hw₀
  set j : Fin (2 * h + e1 + e2) := ⟨w₀ + (h - 1 - a), by omega⟩ with hjdef
  set py := w₀ + (h - 1 - b) with hpy
  set E' : V → V → Prop := fun a b => E b a with hE'def
  set u' : ℕ → V := fun j => v (t - j) with hu'def
  set v' : ℕ → V := fun j => u (t - j) with hv'def
  set R := flipR E' u' v' t with hR
  have hvinj : ∀ i ≤ t, ∀ k ≤ t, v i = v k → i = k := fun i hi k hk e =>
    v_inj hinE hE hu hi hk e
  have hadjE' : ∀ a b, E' a b → D.Γ.adj a b := fun a b hab => D.Γ.adj_symm (hadjE _ _ hab)
  have htω : ∀ i, D.t i ≠ D.ω := fun i e => D.Γ.adj_irrefl _ (e ▸ D.t_adj i)
  have hωE' : ∀ a, ¬ E' a D.ω := by
    intro a ha
    obtain ⟨x, hx⟩ := (hbalE D.ω fun i e => htω i e).2 ⟨a, ha⟩
    exact hωE x hx
  have houtE' : ∀ a b c, E' a b → E' a c → b = c := fun a b c h1 h2 => hinE b c a h1 h2
  have hinE' : ∀ a b c, E' a c → E' b c → a = b := fun a b c h1 h2 => houtE c a b h1 h2
  have hbalE' : ∀ a, (∀ i, D.t i ≠ a) → ((∃ x, E' x a) ↔ ∃ w, E' a w) :=
    fun a ha => (hbalE a ha).symm
  have hendE' : ∀ i, (∃ x, E' x (D.t i)) → ∀ w, ¬ E' (D.t i) w := by
    intro i ⟨x, hx⟩ w hw
    by_cases h1 : i.val < e1 ∨ (e1 + h ≤ i.val ∧ i.val < e1 + h + e2)
    · exact (hskip i h1).1 x hx
    by_cases h2 : e1 ≤ i.val ∧ i.val < e1 + h
    · exact (hsrc i h2.1 h2.2).2 w hw
    · exact (hsnk i (by omega)).2 x hx
  have hE' : ∀ k ≤ t, E' (u' k) (v' k) := fun k hk => hE (t - k) (by omega)
  have hu' : ∀ i ≤ t, ∀ k ≤ t, u' i = u' k → i = k := fun i hi k hk e => by
    have := hvinj (t - i) (by omega) (t - k) (by omega) e
    omega
  have hins' : ∀ k < t, u' (k + 1) ≠ v' k → D.Γ.adj (u' (k + 1)) (v' k) := by
    intro k hk hne
    have e : t - k = t - (k + 1) + 1 := by omega
    simp only [hu'def, hv'def] at hne ⊢
    rw [e] at hne ⊢
    exact D.Γ.adj_symm (hins _ (by omega) (Ne.symm hne))
  have hu0 : u' 0 = D.t ⟨py, by omega⟩ := by simp only [hu'def, Nat.sub_zero]; exact hvt
  have hut : u' t = D.t j := by simp only [hu'def, Nat.sub_self]; exact hv0
  have hy : ∀ x, ¬ E' x (u' t) := fun x hx =>
    (hsnk j (by simp [hjdef])).2 x (by rw [← hut]; exact hx)
  obtain ⟨p, hp, Q, L, h1, h2, h3⟩ :=
    flip_core D E' hadjE' hωE' houtE' hinE' hbalE' hendE' ht hE' hu' hins' hu0 hut hy
  have hRout_E : ∀ a w, R a w → ∃ w', E' a w' := fun a w h =>
    ((flip_out_iff hE' hu' ht a).1 ⟨w, h⟩).1
  have hRin_E : ∀ a c, R a c → ∃ x, E' x c := fun a c h =>
    ((flip_in_iff houtE' hinE' hE' hu' c).1 ⟨a, h⟩).1
  have hnone : ∀ k : Fin (2 * h + e1 + e2),
      (k.val < e1 ∨ (e1 + h ≤ k.val ∧ k.val < e1 + h + e2) ∨ k.val = py) →
      (∀ w, ¬ R (D.t k) w) ∧ ∀ a, ¬ R a (D.t k) := by
    intro k hk
    by_cases hky : k.val = py
    · have hk1 : k = ⟨py, by omega⟩ := Fin.ext hky
      rw [hk1, ← hu0]
      exact flip_u0 houtE' hinE' hE' hu' ht (fun x hx =>
        (hsnk ⟨py, by omega⟩ (by simp [hpy])).2 x (by rw [← hu0]; exact hx))
    · have hsk : k.val < e1 ∨ (e1 + h ≤ k.val ∧ k.val < e1 + h + e2) := by omega
      exact ⟨fun w hw => by
        obtain ⟨w', hw'⟩ := hRout_E _ _ hw
        exact (hskip k hsk).2 w' hw', fun a ha => by
        obtain ⟨x, hx⟩ := hRin_E _ _ ha
        exact (hskip k hsk).1 x hx⟩
  have hsrcR : ∀ k : Fin (2 * h + e1 + e2), w₀ ≤ k.val → k.val ≠ py → ∃ w, R (D.t k) w := by
    intro k hk1 hky
    have hk2 := k.isLt
    by_cases hkh : k.val = w₀ + (h - 1 - a)
    · have hkj : k = j := Fin.ext hkh
      rw [hkj, ← hut]
      exact ⟨_, (flip_ut houtE' hinE' hE' hu' ht hy).2.1⟩
    · refine (flip_out_iff hE' hu' ht _).2 ⟨(hsnk k (by omega)).1, fun e => ?_, ?_⟩
      · have := congrArg Fin.val (D.t_inj (e.trans hu0))
        simp at this; omega
      · rintro ⟨i, hi, he, hl⟩
        have hE'' := hE' i (by omega)
        rw [← hl, ← he] at hE''
        exact (hsnk k (by omega)).2 (u' i) hE''
  have hsnkR : ∀ k : Fin (2 * h + e1 + e2), e1 ≤ k.val → k.val < e1 + h →
      ∃ a, R a (D.t k) := by
    intro k hk1 hk2
    refine (flip_in_iff houtE' hinE' hE' hu' _).2 ⟨(hsrc k hk1 hk2).1, ?_⟩
    rintro ⟨i, hi, he, hl⟩
    have hE'' := hE' (i + 1) (by omega)
    rw [hl, ← he] at hE''
    exact (hsrc k hk1 hk2).2 (v' (i + 1)) hE''
  have hRout_k : ∀ k : Fin (2 * h + e1 + e2), (∃ w, R (D.t k) w) →
      w₀ ≤ k.val ∧ k.val ≠ py := by
    intro k ⟨w, hw⟩
    obtain ⟨⟨w', hw'⟩, hne0, -⟩ := (flip_out_iff hE' hu' ht _).1 ⟨w, hw⟩
    have hk1 : k.val ≠ py := fun e => hne0 (by rw [hu0]; congr 1; exact Fin.ext e)
    refine ⟨?_, hk1⟩
    by_contra hc
    by_cases h1 : k.val < e1 ∨ (e1 + h ≤ k.val ∧ k.val < e1 + h + e2)
    · exact (hskip k h1).2 w' hw'
    · exact (hsrc k (by omega) (by omega)).2 w' hw'
  have hidx : ∀ i : Fin (2 * h + e1 + e2 + 1),
      (splitIdx j i).val = if i.val ≤ w₀ + (h - 1 - a) then i.val else i.val - 1 :=
    fun i => wm_idx j i
  set σ : ℕ → ℕ := fun k => e1 + k with hσdef
  set τ : ℕ → ℕ := fun m => if m < h - 1 - b then w₀ + m else w₀ + m + 1 with hτdef
  have hσN : ∀ k, k < h → σ k < 2 * h + e1 + e2 + 1 := fun k hk => by
    simp only [hσdef]; omega
  have hτN : ∀ m, m < h → τ m < 2 * h + e1 + e2 + 1 := fun m hm => by
    simp only [hτdef]; split_ifs <;> omega
  have hτold : ∀ m (hm : m < h), w₀ ≤ (splitIdx j ⟨τ m, hτN m hm⟩).val ∧
      (splitIdx j ⟨τ m, hτN m hm⟩).val ≠ py := by
    intro m hm
    rw [hidx]
    simp only [hτdef]
    split_ifs <;> omega
  have hmap : ∀ k (hk : k < h), ∃ m, m < h ∧ (Q.π ⟨σ k, hσN k hk⟩).val = τ m := by
    intro k hk
    have hold : (splitIdx j ⟨σ k, hσN k hk⟩).val = e1 + k := by
      rw [hidx]; simp only [hσdef]; split_ifs <;> omega
    obtain ⟨-, w', hw'⟩ := h2 ⟨σ k, hσN k hk⟩ (hsnkR _ (by rw [hold]; omega) (by rw [hold]; omega))
    have h4 := hRout_k _ ⟨w', hw'⟩
    have h5 := hidx (Q.π ⟨σ k, hσN k hk⟩)
    have := (Q.π ⟨σ k, hσN k hk⟩).isLt
    set np := (Q.π ⟨σ k, hσN k hk⟩).val with hnp
    refine ⟨if np < py then np - w₀ else np - w₀ - 1, ?_, ?_⟩
    · split_ifs at h5 <;> (repeat' split_ifs) <;> omega
    · simp only [hτdef]
      split_ifs at h5 <;> (repeat' split_ifs) <;> omega
  have hnc := L.nonCrossing
  have hpair := ws_pair_gen Q hnc h σ τ
    (fun k k' hkk hk' => by simp only [hσdef]; omega)
    (fun k k' hkk hk' => by simp only [hτdef]; split_ifs <;> omega)
    (fun k k' hk hk' => by simp only [hσdef, hτdef]; split_ifs <;> omega) hσN hmap
  have hfix : ∀ i : Fin (2 * h + e1 + e2 + 1), (i.val < e1 ∨
      (e1 + h ≤ i.val ∧ i.val < e1 + h + e2) ∨ i.val = py) → Q.π i = i := by
    intro i hi
    have hk := hidx i
    have hk3 : (splitIdx j i).val < e1 ∨ (e1 + h ≤ (splitIdx j i).val ∧
        (splitIdx j i).val < e1 + h + e2) ∨ (splitIdx j i).val = py := by
      split_ifs at hk <;> omega
    exact h3 i (hnone _ hk3).1 (hnone _ hk3).2
  have hupper : ∀ m (hm : m < h), (Q.π ⟨τ m, hτN m hm⟩).val = σ (h - 1 - m) := by
    intro m hm
    have e := hpair (h - 1 - m) (by omega)
    rw [show h - 1 - (h - 1 - m) = m by omega] at e
    have e2' : Q.π ⟨σ (h - 1 - m), hσN _ (by omega)⟩ = ⟨τ m, hτN m hm⟩ := Fin.ext e
    rw [← e2', Q.invol]
  refine ⟨p, hp, Q, L, fun k hk => ?_, hfix, hnc, ?_, fun m hm => ?_, fun k hk => ?_⟩
  · have e := hpair k hk
    simp only [hτdef] at e
    exact e
  · refine wm_leaves Q ⟨if e1 = 1 then 0 else 2 * h + e1 + e2, by split_ifs <;> omega⟩
      ⟨py, by omega⟩ ⟨if e2 = 1 then e1 + h else e1 + h - 1, by split_ifs <;> omega⟩
      fun i hc1 hc2 hc3 => ?_
    have hc1' : i.val ≠ (if e1 = 1 then 0 else 2 * h + e1 + e2) := fun e => hc1 (Fin.ext e)
    have hc2' : i.val ≠ py := fun e => hc2 (Fin.ext e)
    have hc3' : i.val ≠ (if e2 = 1 then e1 + h else e1 + h - 1) := fun e => hc3 (Fin.ext e)
    have hiN := i.isLt
    by_cases hlo : i.val < e1 + h
    ·
      have he1i : e1 ≤ i.val := by split_ifs at hc1' <;> omega
      have hk : i.val - e1 < h := by omega
      have hi' : i = ⟨σ (i.val - e1), hσN _ hk⟩ := Fin.ext (by simp only [hσdef]; omega)
      have e := hpair (i.val - e1) hk
      rw [← hi'] at e
      simp only [hτdef] at e
      refine ⟨fun h' => ?_, fun h' => ?_⟩
      · have := congrArg Fin.val h'
        split_ifs at e <;> omega
      · rw [e] at h'
        rw [Nat.mod_eq_of_lt (by omega)] at h'
        split_ifs at h' <;> split_ifs at hc3' <;> omega
    ·
      have hsk : w₀ ≤ i.val := by split_ifs at hc3' <;> omega
      set m := if i.val < py then i.val - w₀ else i.val - w₀ - 1 with hmdef
      have hm : m < h := by simp only [hmdef]; split_ifs <;> omega
      have hi' : i = ⟨τ m, hτN m hm⟩ := Fin.ext (by
        simp only [hτdef, hmdef]; (repeat' split_ifs) <;> omega)
      have e := hupper m hm
      rw [← hi'] at e
      simp only [hσdef] at e
      refine ⟨fun h' => ?_, fun h' => ?_⟩
      · have := congrArg Fin.val h'; omega
      · rw [e] at h'
        by_cases hl : i.val + 1 < 2 * h + e1 + e2 + 1
        · rw [Nat.mod_eq_of_lt hl] at h'; omega
        · have : i.val + 1 = 2 * h + e1 + e2 + 1 := by omega
          rw [this, Nat.mod_self] at h'
          simp only [hmdef] at h'
          split_ifs at h' <;> split_ifs at hc1' <;> omega
  · obtain ⟨o1, o2⟩ := hτold m hm
    have := (h1 _ (hsrcR _ o1 o2)).1
    simpa only [hτdef] using this
  · have hold : (splitIdx j ⟨e1 + k, by omega⟩).val = e1 + k := by
      rw [hidx]; simp only [Fin.val_mk]; split_ifs <;> omega
    exact (h2 ⟨e1 + k, by omega⟩ (hsnkR _ (by rw [hold]; omega) (by rw [hold]; omega))).1
end GNW.FiveW
end

namespace OMA.R_wp_grunbaum_nash_williams_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open GNW CMap CMap.TorusCoords SimpleGraph

/-- 在假设没有 Hamilton 圈时构造短弧。 -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ),
    ¬ G.IsHamiltonian → F.coverRowGraph.ShortArc

/-- 用合适的一对重接点得到 Hamilton 圈。 -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ),
    ∀ {P Q : F.coverRowGraph.X}, F.coverRowGraph.RewiringPoints P Q → G.IsHamiltonian

theorem main : H1 → H2 → OMA.R_wp_grunbaum_nash_williams_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro short join V _ _ G _ ρ τ F
  exact F.hamiltonian_of_parts (short F) (fun hp => join F hp)

end OMA.R_wp_grunbaum_nash_williams_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
