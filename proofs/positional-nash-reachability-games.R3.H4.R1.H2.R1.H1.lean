import OMAReductions.R_positional_nash_reachability_games_R3_H4_R1_H2_R1

namespace OMA.P_positional_nash_reachability_games_R3_H4_R1_H2_R1_H1

open Function Finset
open scoped Classical
open OMA.S_positional_nash_reachability_games

private noncomputable def edgeCard {m : ℕ} (E : Fin m → Fin m → Prop) : ℕ :=
  (univ.filter fun p : Fin m × Fin m => E p.1 p.2).card

private noncomputable def missCard {m k : ℕ} (T : Fin k → Set (Fin m)) : ℕ :=
  ∑ i : Fin k, (univ.filter fun v : Fin m => v ∉ T i).card

private lemma edgeCard_lt {m : ℕ} {R E : Fin m → Fin m → Prop}
    (hsub : ∀ v w, R v w → E v w) (hstrict : ∃ v w, E v w ∧ ¬ R v w) :
    edgeCard R < edgeCard E := by
  unfold edgeCard
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun p hp => ?_, fun heq => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact hsub p.1 p.2 hp
  · obtain ⟨v, w, he, hnr⟩ := hstrict
    have hmem : (v, w) ∈ univ.filter (fun p : Fin m × Fin m => E p.1 p.2) := by
      simp [he]
    rw [← heq] at hmem
    simp only [mem_filter, mem_univ, true_and] at hmem
    exact hnr hmem

private lemma missCard_insert_lt {m k : ℕ} (T : Fin k → Set (Fin m))
    (i : Fin k) (v : Fin m) (hmiss : v ∉ T i) :
    missCard (fun j => {x | x ∈ T j ∨ (j = i ∧ x = v)}) < missCard T := by
  unfold missCard
  apply Finset.sum_lt_sum
  · intro j _
    apply Finset.card_le_card
    intro x hx
    simp only [mem_filter, mem_univ, true_and, Set.mem_ofPred_eq, not_or] at hx ⊢
    exact hx.1
  · refine ⟨i, mem_univ i, ?_⟩
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx => ?_, fun heq => ?_⟩
    · simp only [mem_filter, mem_univ, true_and, Set.mem_ofPred_eq, not_or] at hx ⊢
      exact hx.1
    · have hv : v ∈ univ.filter (fun x : Fin m => x ∉ T i) := by simp [hmiss]
      rw [← heq] at hv
      simp only [mem_filter, mem_univ, true_and, Set.mem_ofPred_eq, not_or] at hv
      exact hv.2 trivial

private lemma exists_tight_counterexample {m k : ℕ} (G : Game m k)
    (hbad : ¬ ∃ σ, IsPositionalNash G σ) :
    ∃ G' : Game m k,
      G'.owner = G.owner ∧ G'.start = G.start ∧
      (∀ v w, G'.E v w → G.E v w) ∧
      (¬ ∃ σ, IsPositionalNash G' σ) ∧
      (∀ R : Fin m → Fin m → Prop,
        ∀ h : (∀ v, ∃ w, R v w) ∧ (∀ v w, R v w → G'.E v w) ∧ ∃ v w, G'.E v w ∧ ¬ R v w,
        ∀ T, ∃ σ, IsPositionalNash {G' with E := R, hasSucc := h.1, target := T} σ) ∧
      (∀ i v, v ∉ G'.target i → ∃ σ, IsPositionalNash
        {G' with target := fun j => {x | x ∈ G'.target j ∨ (j = i ∧ x = v)}} σ) := by
  let P_edge (c : ℕ) : Prop :=
    ∃ (E' : Fin m → Fin m → Prop) (hs : ∀ v, ∃ w, E' v w) (T' : Fin k → Set (Fin m)),
      (∀ v w, E' v w → G.E v w) ∧
      (¬ ∃ σ, IsPositionalNash {G with E := E', hasSucc := hs, target := T'} σ) ∧
      edgeCard E' = c
  have hPe : ∃ c, P_edge c :=
    ⟨edgeCard G.E, G.E, G.hasSucc, G.target, fun _ _ h => h, hbad, rfl⟩
  obtain ⟨E', hs', T0, hsubE, hbad0, hcE⟩ := Nat.find_spec hPe
  let P_miss (d : ℕ) : Prop :=
    ∃ T' : Fin k → Set (Fin m),
      (¬ ∃ σ, IsPositionalNash {G with E := E', hasSucc := hs', target := T'} σ) ∧
      missCard T' = d
  have hPm : ∃ d, P_miss d := ⟨missCard T0, T0, hbad0, rfl⟩
  obtain ⟨T', hbad', hdT⟩ := Nat.find_spec hPm
  let G' : Game m k := {G with E := E', hasSucc := hs', target := T'}
  refine ⟨G', rfl, rfl, hsubE, hbad', ?_, ?_⟩
  · intro R hR T
    by_contra hno
    have hlt : edgeCard R < Nat.find hPe := by
      rw [← hcE]
      exact edgeCard_lt hR.2.1 hR.2.2
    exact Nat.find_min hPe hlt ⟨R, hR.1, T, fun v w h => hsubE v w (hR.2.1 v w h), hno, rfl⟩
  · intro i v hmiss
    by_contra hno
    let T1 : Fin k → Set (Fin m) := fun j => {x | x ∈ T' j ∨ (j = i ∧ x = v)}
    have hlt : missCard T1 < Nat.find hPm := by
      rw [← hdT]
      exact missCard_insert_lt T' i v hmiss
    exact Nat.find_min hPm hlt ⟨T1, hno, rfl⟩

private lemma avoid_one {m k : ℕ} (G : Game m k)
    (bad : ¬ ∃ σ, IsPositionalNash G σ)
    (sat : ∀ i v, v ∉ G.target i → ∃ σ, IsPositionalNash
      {G with target := fun j => {x | x ∈ G.target j ∨ (j = i ∧ x = v)}} σ)
    (i : Fin k) (v : Fin m) (miss : v ∉ G.target i) :
    ∃ w, G.E v w ∧ w ∉ G.target i := by
  by_contra! all
  obtain ⟨σ, leg, eq⟩ := sat i v miss
  apply bad
  refine ⟨σ, leg, ?_⟩
  rintro j loss ρ dev ⟨t, hit⟩
  apply eq j _ ρ dev ⟨t, Or.inl hit⟩
  rintro ⟨n, hn⟩
  change play G σ n ∈ G.target j ∨ (j = i ∧ play G σ n = v) at hn
  rcases hn with win | ⟨rfl, e⟩
  · exact loss ⟨n, win⟩
  apply loss
  refine ⟨n + 1, ?_⟩
  rw [play, iterate_succ_apply', show σ^[n] G.start = v from e]
  exact all _ (leg _)

private lemma own_avoid {m k : ℕ} (G : Game m k)
    (bad : ¬ ∃ σ, IsPositionalNash G σ)
    (minimal : ∀ R : Fin m → Fin m → Prop,
      ∀ h : (∀ v, ∃ w, R v w) ∧ (∀ v w, R v w → G.E v w) ∧ ∃ v w, G.E v w ∧ ¬ R v w,
        ∀ T, ∃ σ, IsPositionalNash {G with E := R, hasSucc := h.1, target := T} σ)
    (avoid : ∀ i v, v ∉ G.target i → ∃ w, G.E v w ∧ w ∉ G.target i)
    (v w : Fin m) (edge : G.E v w) (miss : v ∉ G.target (G.owner v)) :
    w ∉ G.target (G.owner v) := by
  intro hit
  obtain ⟨z, ez, no⟩ := avoid _ _ miss
  let R := fun x y => G.E x y ∧ (x = v → y = w)
  have h : (∀ x, ∃ y, R x y) ∧ (∀ x y, R x y → G.E x y) ∧ ∃ x y, G.E x y ∧ ¬ R x y := by
    refine ⟨?_, fun _ _ e => e.1, v, z, ez, fun e => no ((e.2 rfl).symm ▸ hit)⟩
    intro x
    by_cases xv : x = v
    · subst x
      exact ⟨w, edge, fun _ => rfl⟩
    obtain ⟨y, ey⟩ := G.hasSucc x
    exact ⟨y, ey, fun h => (xv h).elim⟩
  obtain ⟨σ, leg, eq⟩ := minimal R h G.target
  apply bad
  refine ⟨σ, fun x => (leg x).1, ?_⟩
  rintro i loss ρ dev win
  by_cases passes : G.owner v = i ∧ ∃ n, ρ n = v
  · obtain ⟨rfl, hv⟩ := passes
    let n := Nat.find hv
    have hn : ρ n = v := Nat.find_spec hv
    let τ := fun t => if t ≤ n then ρ t else σ^[t - n] v
    have follow (t : ℕ) (ht : n ≤ t) : τ t = σ^[t - n] v := by
      by_cases e : t = n
      · subst t
        simp [τ, hn]
      simp only [τ, if_neg (by omega : ¬ t ≤ n)]
    have ok : τ (n + 1) ∈ G.target (G.owner v) := by
      rw [follow (n + 1) (by omega), Nat.add_sub_cancel_left, iterate_one, (leg v).2 rfl]
      exact hit
    apply eq _ loss τ _ ⟨n + 1, ok⟩
    refine ⟨by simpa [τ] using dev.1, ?_⟩
    intro t
    change R (τ t) (τ (t + 1)) ∧ (G.owner (τ t) ≠ G.owner v → τ (t + 1) = σ (τ t))
    by_cases ht : t < n
    · rw [show τ t = ρ t from if_pos ht.le, show τ (t + 1) = ρ (t + 1) from if_pos ht]
      exact ⟨⟨(dev.2 t).1, fun h => (Nat.find_min hv ht h).elim⟩, (dev.2 t).2⟩
    rw [follow _ (by omega : n ≤ t + 1), follow t (by omega),
        show t + 1 - n = (t - n) + 1 by omega, iterate_succ_apply']
    exact ⟨leg _, fun _ => rfl⟩
  apply eq _ loss ρ _ win
  refine ⟨dev.1, fun t => ⟨⟨(dev.2 t).1, ?_⟩, (dev.2 t).2⟩⟩
  intro e
  have ne : G.owner (ρ t) ≠ i := by rw [e]; exact fun a => passes ⟨a, t, e⟩
  exact ((dev.2 t).2 ne).trans ((leg _).2 e)

private lemma shortest_deviation_positional {m k : ℕ} (G : Game m k) (f : Fin m → Fin m)
    (i : Fin k) (hf : ∀ v, G.E v (f v)) (hex : ∃ ρ, IsDeviation G f i ρ ∧ Wins G i ρ) :
    ∃ (g : Fin m → Fin m) (d : ℕ), (∀ v, G.E v (g v)) ∧
      (∀ v, G.owner v ≠ i → g v = f v) ∧ play G g d ∈ G.target i ∧
      (∀ t < d, play G g t ∉ G.target i) ∧
      ∀ r s, r < s → s ≤ d → play G g r ≠ play G g s := by
  have hhit : ∃ d : ℕ, ∃ ρ, IsDeviation G f i ρ ∧ ρ d ∈ G.target i := by
    obtain ⟨ρ, hdev, t, ht⟩ := hex
    exact ⟨t, ρ, hdev, ht⟩
  let d : ℕ := Nat.find hhit
  obtain ⟨ρ, hdev, hρd⟩ := Nat.find_spec hhit
  have hfirst : ∀ t < d, ρ t ∉ G.target i := by
    intro t ht hmem
    exact Nat.find_min hhit ht ⟨ρ, hdev, hmem⟩
  have hnodup : ∀ r s, r < s → s ≤ d → ρ r ≠ ρ s := by
    intro r s hrs hsd heq
    let ρ' : ℕ → Fin m := fun t => if t < r then ρ t else ρ (t + (s - r))
    have hdev' : IsDeviation G f i ρ' := by
      refine ⟨?_, ?_⟩
      · simp only [ρ']
        split_ifs with h0
        · exact hdev.1
        · have hr0 : r = 0 := by omega
          subst hr0
          simpa [Nat.sub_zero, ← heq] using hdev.1
      · intro t
        simp only [ρ']
        by_cases ht1 : t + 1 < r
        · have ht : t < r := by omega
          simp only [ht, ht1, ↓reduceIte]
          exact hdev.2 t
        · by_cases ht : t < r
          · have htr : t + 1 = r := by omega
            simp only [ht, ht1, ↓reduceIte]
            have hstep : t + 1 + (s - r) = s := by omega
            rw [hstep, ← heq, ← htr]
            exact hdev.2 t
          · simp only [ht, ht1, ↓reduceIte]
            have hstep : t + 1 + (s - r) = (t + (s - r)) + 1 := by omega
            rw [hstep]
            exact hdev.2 (t + (s - r))
    have hmem' : ρ' (d - (s - r)) ∈ G.target i := by
      have hge : ¬ (d - (s - r) < r) := by omega
      simp only [ρ', hge, ↓reduceIte]
      have hadd : d - (s - r) + (s - r) = d := by omega
      rw [hadd]
      exact hρd
    exact Nat.find_min hhit (show d - (s - r) < d by omega) ⟨ρ', hdev', hmem'⟩
  let g : Fin m → Fin m := fun v =>
    if h : ∃ t < d, ρ t = v then ρ (Nat.find h + 1) else f v
  have hgE : ∀ v, G.E v (g v) := by
    intro v
    dsimp only [g]
    split_ifs with h
    · have hspec := Nat.find_spec h
      have he := (hdev.2 (Nat.find h)).1
      rwa [hspec.2] at he
    · exact hf v
  have hgsame : ∀ v, G.owner v ≠ i → g v = f v := by
    intro v hne
    dsimp only [g]
    split_ifs with h
    · have hspec := Nat.find_spec h
      have hne' : G.owner (ρ (Nat.find h)) ≠ i := by rwa [hspec.2]
      exact ((hdev.2 (Nat.find h)).2 hne').trans (congrArg f hspec.2)
    · rfl
  have hplay : ∀ t ≤ d, play G g t = ρ t := by
    intro t ht
    induction t with
    | zero => exact hdev.1.symm
    | succ t ih =>
      rw [play, iterate_succ_apply', ← play, ih (by omega)]
      have hex' : ∃ s < d, ρ s = ρ t := ⟨t, by omega, rfl⟩
      dsimp only [g]
      rw [dif_pos hex']
      have hspec := Nat.find_spec hex'
      have heqt : Nat.find hex' = t := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hnodup _ _ hlt (by omega) hspec.2
        · exact hnodup _ _ hgt (by omega) hspec.2.symm
      rw [heqt]
  refine ⟨g, d, hgE, hgsame, ?_, ?_, ?_⟩
  · rw [hplay d le_rfl]; exact hρd
  · intro t ht; rw [hplay t (by omega)]; exact hfirst t ht
  · intro r s hrs hsd; rw [hplay r (by omega), hplay s hsd]; exact hnodup r s hrs hsd

private lemma escape_restricted {m k : ℕ} (G : Game m k)
    (R : Fin m → Fin m → Prop) (total : ∀ v, ∃ w, R v w)
    (f q : Fin m → Fin m) (i : Fin k) (t : ℕ)
    (eq : IsPositionalNash {G with E := R, hasSucc := total} f)
    (loss : ¬ Wins G i (play G f))
    (hit : play G q (t + 1) ∈ G.target i)
    (same : ∀ a ≤ t, G.owner (play G q a) ≠ i → q (play G q a) = f (play G q a)) :
    ∃ a ≤ t, ¬ R (play G q a) (q (play G q a)) := by
  by_contra! stays
  let seen := fun v => ∃ a ≤ t, play G q a = v
  let g := fun v => if seen v then q v else f v
  have act (v) : R v (g v) ∧ (G.owner v ≠ i → g v = f v) := by
    unfold g
    split
    · rename_i h
      obtain ⟨a, ha, rfl⟩ := h
      exact ⟨stays a ha, same a ha⟩
    · exact ⟨eq.1 _, fun _ => rfl⟩
  have prefix_eq (a) (ha : a ≤ t + 1) : play G g a = play G q a := by
    induction a with
    | zero => rfl
    | succ a ih =>
      have e : seen (play G q a) := ⟨a, by omega, rfl⟩
      rw [show play G g (a + 1) = g (play G g a) by rw [play, iterate_succ_apply']; rfl,
        show play G q (a + 1) = q (play G q a) by rw [play, iterate_succ_apply']; rfl]
      rw [ih (by omega)]
      exact if_pos e
  apply eq.2 i loss (play G g) _ ⟨t + 1, (prefix_eq _ le_rfl).symm ▸ hit⟩
  refine ⟨rfl, fun a => ?_⟩
  change R (play G g a) (play G g (a + 1)) ∧
    (G.owner (play G g a) ≠ i → play G g (a + 1) = f (play G g a))
  simpa only [play, iterate_succ_apply'] using act (play G g a)

private lemma same_orbit {m k : ℕ} (G : Game m k) (p f : Fin m → Fin m)
    (agree : ∀ t, f (play G p t) = p (play G p t)) : play G f = play G p := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [play, iterate_succ_apply'] at ih ⊢
    rw [ih]
    exact agree t

private lemma play_step {m k : ℕ} (G : Game m k) (f : Fin m → Fin m) (t : ℕ) :
    play G f (t + 1) = f (play G f t) := by
  simp only [play, iterate_succ_apply']

private theorem tight_bound {m k : ℕ} (G : Game m k)
    (bad : ¬ ∃ σ, IsPositionalNash G σ)
    (minimal : ∀ R : Fin m → Fin m → Prop,
      ∀ h : (∀ v, ∃ w, R v w) ∧ (∀ v w, R v w → G.E v w) ∧ ∃ v w, G.E v w ∧ ¬ R v w,
        ∀ T, ∃ σ, IsPositionalNash {G with E := R, hasSucc := h.1, target := T} σ)
    (sat : ∀ i v, v ∉ G.target i → ∃ σ, IsPositionalNash
      {G with target := fun j => {x | x ∈ G.target j ∨ (j = i ∧ x = v)}} σ) :
    8 ≤ m ∧ ∃ f, (∀ v, G.E v (f v)) ∧
      ∀ a b : ℕ, a < b → b ≤ 4 → play G f a ≠ play G f b := by
  have avoid := avoid_one G bad sat
  have own := own_avoid G bad minimal avoid
  let J := fun v : Fin m => ∃ a b, G.E v a ∧ G.E v b ∧ a ≠ b
  let A := fun v : Fin m => univ.filter (G.E v)
  have capture : ∀ (p : Fin m → Fin m), (∀ v, G.E v (p v)) →
      ∃ (i : Fin k) (q : Fin m → Fin m) (t : ℕ),
        (∀ v, G.E v (q v)) ∧
        ¬ Wins G i (play G p) ∧ play G q (t + 1) ∈ G.target i ∧
        (∀ a ≤ t, play G q a ∉ G.target i) ∧
        (∀ a b, a < b → b ≤ t + 1 → play G q a ≠ play G q b) ∧
        J (play G q t) ∧ G.owner (play G q t) ≠ i ∧
        (∀ a ≤ t, G.owner (play G q a) ≠ i → q (play G q a) = p (play G q a)) := by
    intro p hp
    obtain ⟨i, hloss, hdev⟩ : ∃ i, ¬ Wins G i (play G p) ∧
        ∃ ρ, IsDeviation G p i ρ ∧ Wins G i ρ := by
      by_contra hno
      push Not at hno
      exact bad ⟨p, hp, hno⟩
    obtain ⟨q, d, hqE, hqsame, hwin, hfirst, hnodup⟩ :=
      shortest_deviation_positional G p i hp hdev
    have hd_pos : 0 < d := by
      by_contra! hd0
      have h0 : d = 0 := by omega
      rw [h0] at hwin
      exact hloss ⟨0, hwin⟩
    let t := d - 1
    have ht1 : t + 1 = d := by omega
    let u := play G q t
    have hu_miss : u ∉ G.target i := hfirst t (by omega)
    have hqu_hit : q u ∈ G.target i := by
      dsimp only [u]
      rw [← play_step G q t, ht1]
      exact hwin
    have hu_own : G.owner u ≠ i := by
      intro hown
      have := own u (q u) (hqE u)
      rw [hown] at this
      exact this hu_miss hqu_hit
    obtain ⟨z, hzE, hz_miss⟩ := avoid i u hu_miss
    have hJu : J u := ⟨q u, z, hqE u, hzE, fun heq => hz_miss (heq ▸ hqu_hit)⟩
    refine ⟨i, q, t, hqE, hloss, ?_, ?_, ?_, hJu, hu_own, fun a _ hne => hqsame _ hne⟩
    · rw [ht1]; exact hwin
    · intro a ha; exact hfirst a (by omega)
    · intro a b hab hb; exact hnodup a b hab (by omega)
  have edge_wit : ∀ v, J v → ∀ w, G.E v w →
      ∃ (q : Fin m → Fin m) (r t : ℕ), (∀ x, G.E x (q x)) ∧ r < t ∧
        play G q r = v ∧ play G q (r + 1) = w ∧
        J (play G q t) ∧ G.owner (play G q t) ≠ G.owner v ∧
        ∀ a b, a < b → b ≤ t + 1 → play G q a ≠ play G q b := by
    intro v hv w hw
    let R := fun x y => G.E x y ∧ (x = v → y ≠ w)
    have hface : (∀ x, ∃ y, R x y) ∧ (∀ x y, R x y → G.E x y) ∧
        ∃ x y, G.E x y ∧ ¬ R x y := by
      refine ⟨?_, fun _ _ h => h.1, v, w, hw, fun h => h.2 rfl rfl⟩
      intro x
      by_cases xv : x = v
      · subst x
        obtain ⟨a, b, ea, eb, ne⟩ := hv
        by_cases e : a = w
        · subst a; exact ⟨b, eb, fun _ => ne.symm⟩
        · exact ⟨a, ea, fun _ => e⟩
      obtain ⟨y, ey⟩ := G.hasSucc x
      exact ⟨y, ey, fun h => (xv h).elim⟩
    obtain ⟨f, hf_eq⟩ := minimal R hface G.target
    have hfE : ∀ x, G.E x (f x) := fun x => (hf_eq.1 x).1
    obtain ⟨i, q, t, hqE, hloss, hhit, _, hsimple, hJt, hown_t, hsame⟩ := capture f hfE
    obtain ⟨r, hrle, hmiss⟩ := escape_restricted G R hface.1 f q i t hf_eq hloss hhit hsame
    have her : play G q r = v := by
      by_contra hne
      exact hmiss ⟨hqE _, fun h => (hne h).elim⟩
    have hew : q (play G q r) = w := by
      by_contra hne
      exact hmiss ⟨hqE _, fun _ => hne⟩
    have hwho : G.owner v = i := by
      by_contra hne
      have he := hsame r hrle (her.symm ▸ hne)
      exact hmiss (show R (play G q r) (q (play G q r)) by rw [he]; exact hf_eq.1 _)
    have hlt : r < t := lt_of_le_of_ne hrle (fun h => hown_t (by rw [← h, her, hwho]))
    refine ⟨q, r, t, hqE, hlt, her, (play_step G q r).trans hew, hJt, ?_, hsimple⟩
    rwa [hwho]
  have noLoop : ∀ v, J v → ¬ G.E v v := by
    intro v hv hloop
    obtain ⟨q, r, t, _, hlt, her, hew, _, _, hsimple⟩ := edge_wit v hv v hloop
    exact hsimple r (r + 1) (by omega) (by omega) (her.trans hew.symm)
  have fan : ∀ (p : Fin m → Fin m), (∀ v, G.E v (p v)) →
      ∃ x, J x ∧ (∀ a, play G p a ≠ x) ∧
        (univ.filter fun v => ∃ a, play G p a = v).card + 1 + (A x).card ≤ m := by
    intro p hp
    have hex_x : ∃ x, (∀ a, play G p a ≠ x) ∧
        ∀ w, G.E x w → ∃ i, ¬ Wins G i (play G p) ∧ x ∉ G.target i ∧
          G.owner x ≠ i ∧ w ∈ G.target i := by
      by_contra! hall
      have hpick : ∀ x, ∃ w, G.E x w ∧
          ((∀ a, play G p a ≠ x) →
            ∀ i, ¬ Wins G i (play G p) → x ∉ G.target i → G.owner x ≠ i → w ∉ G.target i) := by
        intro x
        by_cases hx : ∀ a, play G p a ≠ x
        · obtain ⟨w, hwE, hsafe⟩ := hall x hx
          exact ⟨w, hwE, fun _ => hsafe⟩
        · exact ⟨p x, hp x, fun h => (hx h).elim⟩
      choose g hgE hgsafe using hpick
      let f : Fin m → Fin m := fun x => if ∃ a, play G p a = x then p x else g x
      have hfE : ∀ x, G.E x (f x) := by
        intro x; dsimp only [f]; split_ifs
        · exact hp x
        · exact hgE x
      have horb : play G f = play G p :=
        same_orbit G p f (fun t => if_pos ⟨t, rfl⟩)
      obtain ⟨i, q, t, hqE, hloss, hhit, hfirst, _, _, hown_t, hsame⟩ := capture f hfE
      rw [horb] at hloss
      let u := play G q t
      have hu_miss : u ∉ G.target i := hfirst t le_rfl
      have hqu_hit : q u ∈ G.target i := by
        dsimp only [u]
        rw [← play_step G q t]
        exact hhit
      have hqu_eq : q u = f u := hsame t le_rfl hown_t
      by_cases horbu : ∃ a, play G p a = u
      · obtain ⟨a, ha⟩ := horbu
        have hfu : f u = p u := if_pos ⟨a, ha⟩
        apply hloss
        refine ⟨a + 1, ?_⟩
        rw [play_step, ha, ← hfu, ← hqu_eq]
        exact hqu_hit
      · have hfu : f u = g u := if_neg horbu
        have hnot : ∀ a, play G p a ≠ u := fun a ha => horbu ⟨a, ha⟩
        exact hgsafe u hnot i hloss hu_miss hown_t (hfu ▸ hqu_eq ▸ hqu_hit)
    obtain ⟨x, hx_off, hx_all⟩ := hex_x
    obtain ⟨w0, hw0E⟩ := G.hasSucc x
    obtain ⟨i0, _, hx_miss, _, hw0_hit⟩ := hx_all w0 hw0E
    obtain ⟨z0, hz0E, hz0_miss⟩ := avoid i0 x hx_miss
    have hJx : J x := ⟨w0, z0, hw0E, hz0E, fun h => hz0_miss (h ▸ hw0_hit)⟩
    let reach := univ.filter (fun v : Fin m => ∃ a, play G p a = v)
    have hx_not : x ∉ reach := by
      simp only [reach, mem_filter, mem_univ, true_and, not_exists]
      exact hx_off
    have hdisj : Disjoint (insert x reach) (A x) := by
      refine Finset.disjoint_left.mpr fun y hy hy' => ?_
      have he : G.E x y := (mem_filter.mp hy').2
      rcases mem_insert.mp hy with rfl | hy
      · exact noLoop _ hJx he
      · obtain ⟨i, hloss, _, _, hwin⟩ := hx_all y he
        obtain ⟨a, ha⟩ := (mem_filter.mp hy).2
        exact hloss ⟨a, ha.symm ▸ hwin⟩
    have hbound := Finset.card_le_univ (insert x reach ∪ A x)
    rw [card_union_of_disjoint hdisj, card_insert_of_notMem hx_not, Fintype.card_fin] at hbound
    exact ⟨x, hJx, hx_off, hbound⟩
  -- Part 2: prove there exists a legal positional profile visiting 5 distinct vertices.
  have hfive : ∃ f, (∀ v, G.E v (f v)) ∧
      ∀ a b : ℕ, a < b → b ≤ 4 → play G f a ≠ play G f b := by
    by_contra hshort
    push Not at hshort
    have hlen_le3 : ∀ (q : Fin m → Fin m), (∀ v, G.E v (q v)) →
        ∀ L : ℕ, (∀ a b, a < b → b ≤ L → play G q a ≠ play G q b) → L ≤ 3 := by
      intro q hq L hinj
      by_contra! hL4
      obtain ⟨a, b, hab, hb4, heq⟩ := hshort q hq
      exact hinj a b hab (by omega) heq
    let B := fun v : Fin m => v ≠ G.start ∧ J v
    have hB_nonempty : ∃ v, B v := by
      choose p0 hp0 using G.hasSucc
      obtain ⟨x, hJx, hx_off, _⟩ := fan p0 hp0
      exact ⟨x, (hx_off 0).symm, hJx⟩
    have hB_edge : ∀ v, B v → ∀ w, G.E v w →
        G.E G.start v ∧ B w ∧ w ≠ v := by
      intro v hv w hw
      obtain ⟨q, r, t, hqE, hrt, her, hew, hJt, _, hsimple⟩ := edge_wit v hv.2 w hw
      have ht1 : t + 1 ≤ 3 := hlen_le3 q hqE (t + 1) hsimple
      have hr_pos : 0 < r := by
        by_contra! hr0
        have h0 : r = 0 := by omega
        rw [h0] at her
        exact hv.1 her.symm
      have hr1 : r = 1 := by omega
      have ht2 : t = 2 := by omega
      have hstart_v : G.E G.start v := by
        have h01 : play G q 1 = q G.start := by simp [play]
        rw [hr1] at her
        rw [← her, h01]
        exact hqE G.start
      have hw_eq : play G q t = w := by rw [ht2, show (2 : ℕ) = r + 1 by omega]; exact hew
      have hw_ne_start : w ≠ G.start := by
        have := hsimple 0 2 (by omega) (by omega)
        rw [← hw_eq, ht2]
        exact this.symm
      have hw_ne_v : w ≠ v := by
        have := hsimple 1 2 (by omega) (by omega)
        rw [← hw_eq, ht2, ← her, hr1]
        exact this.symm
      exact ⟨hstart_v, ⟨hw_ne_start, hw_eq ▸ hJt⟩, hw_ne_v⟩
    have hB_start : ∀ v, B v → G.E G.start v := by
      intro v hv
      obtain ⟨w, hw⟩ := G.hasSucc v
      exact (hB_edge v hv w hw).1
    have hstep3 : ∀ x y z : Fin m, B x → B y → B z →
        x ≠ y → x ≠ z → y ≠ z → G.E x y → G.E y z →
        (∀ w, G.E z w → w = x ∨ w = y) ∧ G.E z x ∧ G.E z y := by
      intro x y z hx hy hz hxy hxz hyz exy eyz
      have hcl : ∀ w, G.E z w → w = x ∨ w = y := by
        intro w ezw
        by_contra hnot
        push Not at hnot
        obtain ⟨hwx, hwy⟩ := hnot
        have ⟨_, hBw, hwz⟩ := hB_edge z hz w ezw
        choose defF hdefF using G.hasSucc
        let f : Fin m → Fin m := fun u =>
          if u = G.start then x
          else if u = x then y
          else if u = y then z
          else if u = z then w
          else defF u
        have hfE : ∀ u, G.E u (f u) := by
          intro u
          dsimp only [f]
          split_ifs with h1 h2 h3 h4
          · subst h1; exact hB_start x hx
          · subst h2; exact exy
          · subst h3; exact eyz
          · subst h4; exact ezw
          · exact hdefF u
        have hp0 : play G f 0 = G.start := rfl
        have hp1 : play G f 1 = x := by rw [play_step, hp0]; simp [f]
        have hp2 : play G f 2 = y := by rw [play_step, hp1]; simp [f, hx.1]
        have hp3 : play G f 3 = z := by rw [play_step, hp2]; simp [f, hy.1, hxy.symm]
        have hp4 : play G f 4 = w := by rw [play_step, hp3]; simp [f, hz.1, hxz.symm, hyz.symm]
        have h4 : (4 : ℕ) ≤ 3 := hlen_le3 f hfE 4 (by
          intro a b hab hb
          have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
          have hb' : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
          rcases ha with rfl | rfl | rfl | rfl
          · rcases hb' with rfl | rfl | rfl | rfl
            · rw [hp0, hp1]; exact hx.1.symm
            · rw [hp0, hp2]; exact hy.1.symm
            · rw [hp0, hp3]; exact hz.1.symm
            · rw [hp0, hp4]; exact hBw.1.symm
          · rcases hb' with rfl | rfl | rfl | rfl
            · omega
            · rw [hp1, hp2]; exact hxy
            · rw [hp1, hp3]; exact hxz
            · rw [hp1, hp4]; exact hwx.symm
          · rcases hb' with rfl | rfl | rfl | rfl
            · omega
            · omega
            · rw [hp2, hp3]; exact hyz
            · rw [hp2, hp4]; exact hwy.symm
          · rcases hb' with rfl | rfl | rfl | rfl
            · omega
            · omega
            · omega
            · rw [hp3, hp4]; exact hwz.symm)
        omega
      obtain ⟨w1, w2, ew1, ew2, hne12⟩ := hz.2
      have h1 := hcl w1 ew1
      have h2 := hcl w2 ew2
      refine ⟨hcl, ?_, ?_⟩
      · rcases h1 with rfl | rfl
        · exact ew1
        · rcases h2 with rfl | rfl
          · exact ew2
          · exact (hne12 rfl).elim
      · rcases h1 with rfl | rfl
        · rcases h2 with rfl | rfl
          · exact (hne12 rfl).elim
          · exact ew2
        · exact ew1
    have hK3 : ∀ v, B v → ∃ u2 u3,
        v ≠ u2 ∧ v ≠ u3 ∧ u2 ≠ u3 ∧
        G.E v u2 ∧ G.E u2 u3 ∧ G.E u3 v ∧
        ∀ a, (a = v ∨ a = u2 ∨ a = u3) → ∀ w, G.E a w → (w = v ∨ w = u2 ∨ w = u3) := by
      intro v hv
      obtain ⟨u2, ev2⟩ := G.hasSucc v
      obtain ⟨_, hu2, hu2v⟩ := hB_edge v hv u2 ev2
      obtain ⟨a, b, ea, eb, hab⟩ := hu2.2
      have hex3 : ∃ u3, G.E u2 u3 ∧ u3 ≠ v := by
        by_cases hav : a = v
        · exact ⟨b, eb, fun hbv => hab (hav.trans hbv.symm)⟩
        · exact ⟨a, ea, hav⟩
      obtain ⟨u3, e23, hu3v⟩ := hex3
      obtain ⟨_, hu3, hu32⟩ := hB_edge u2 hu2 u3 e23
      obtain ⟨hcl3, e3v, e32⟩ := hstep3 v u2 u3 hv hu2 hu3 hu2v.symm hu3v.symm hu32.symm ev2 e23
      obtain ⟨hcl1, _, _⟩ := hstep3 u2 u3 v hu2 hu3 hv hu32.symm hu2v hu3v e23 e3v
      obtain ⟨hcl2, _, _⟩ := hstep3 u3 v u2 hu3 hv hu2 hu3v hu32 hu2v.symm e3v ev2
      refine ⟨u2, u3, hu2v.symm, hu3v.symm, hu32.symm, ev2, e23, e3v, ?_⟩
      intro a ha w eaw
      rcases ha with rfl | rfl | rfl
      · rcases hcl1 w eaw with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rcases hcl2 w eaw with rfl | rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl rfl
      · rcases hcl3 w eaw with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
    let i0 : Fin k := G.owner G.start
    have hK3_prof : ∀ v, B v →
        ∃ p : Fin m → Fin m, (∀ u, G.E u (p u)) ∧
          play G p 1 = v ∧
          ¬ Wins G i0 (play G p) ∧
          ∃ ρ, IsDeviation G p i0 ρ ∧ Wins G i0 ρ := by
      intro v hv
      obtain ⟨u2, u3, hv2, hv3, h23, ev2, e23, e3v, hclosed⟩ := hK3 v hv
      choose defF hdefF using G.hasSucc
      let p : Fin m → Fin m := fun u =>
        if u = G.start then v
        else if u = v then u2
        else if u = u2 then u3
        else if u = u3 then v
        else defF u
      have hu2_ne : u2 ≠ G.start := (hB_edge v hv u2 ev2).2.1.1
      have hu3_ne : u3 ≠ G.start := (hB_edge u2 (hB_edge v hv u2 ev2).2.1 u3 e23).2.1.1
      have hpE : ∀ u, G.E u (p u) := by
        intro u; dsimp only [p]; split_ifs with h1 h2 h3 h4
        · subst h1; exact hB_start v hv
        · subst h2; exact ev2
        · subst h3; exact e23
        · subst h4; exact e3v
        · exact hdefF u
      have hp0 : play G p 0 = G.start := rfl
      have hp1 : play G p 1 = v := by rw [play_step, hp0]; simp [p]
      have hp2 : play G p 2 = u2 := by rw [play_step, hp1]; simp [p, hv.1]
      have hp3 : play G p 3 = u3 := by rw [play_step, hp2]; simp [p, hu2_ne, hv2.symm]
      have hp_in : ∀ t, play G p t = G.start ∨ play G p t = v ∨ play G p t = u2 ∨ play G p t = u3 := by
        intro t
        induction t with
        | zero => exact Or.inl rfl
        | succ t ih =>
          rw [play_step]
          rcases ih with h | h | h | h <;> rw [h]
          · exact Or.inr (Or.inl (by simp [p]))
          · exact Or.inr (Or.inr (Or.inl (by simp [p, hv.1])))
          · exact Or.inr (Or.inr (Or.inr (by simp [p, hu2_ne, hv2.symm])))
          · exact Or.inr (Or.inl (by simp [p, hu3_ne, hv3.symm, h23.symm]))
      obtain ⟨i, hloss, ρ, hdev, hwin⟩ : ∃ i, ¬ Wins G i (play G p) ∧
          ∃ ρ, IsDeviation G p i ρ ∧ Wins G i ρ := by
        by_contra hno
        push Not at hno
        exact bad ⟨p, hpE, hno⟩
      have hi_eq : i = i0 := by
        let S := fun x : Fin m => x = G.start ∨ x = v ∨ x = u2 ∨ x = u3
        have hex_out : ∃ t, ¬ S (ρ t) := by
          obtain ⟨t, ht⟩ := hwin
          refine ⟨t, fun hS => hloss ?_⟩
          rcases hS with h | h | h | h
          · exact ⟨0, by rw [hp0]; exact h ▸ ht⟩
          · exact ⟨1, by rw [hp1]; exact h ▸ ht⟩
          · exact ⟨2, by rw [hp2]; exact h ▸ ht⟩
          · exact ⟨3, by rw [hp3]; exact h ▸ ht⟩
        let t := Nat.find hex_out
        have ht_out : ¬ S (ρ t) := Nat.find_spec hex_out
        have ht_pos : 0 < t := by
          by_contra! ht0
          have h0 : t = 0 := by omega
          rw [h0] at ht_out
          exact ht_out (Or.inl hdev.1)
        have hprev_in : S (ρ (t - 1)) := by
          by_contra hno
          exact Nat.find_min hex_out (show t - 1 < t by omega) hno
        have hstepE : G.E (ρ (t - 1)) (ρ t) := by
          have := (hdev.2 (t - 1)).1
          rwa [show t - 1 + 1 = t by omega] at this
        have hprev_start : ρ (t - 1) = G.start := by
          rcases hprev_in with h | h | h | h
          · exact h
          · exfalso; exact ht_out (Or.inr (hclosed _ (Or.inl h) _ hstepE))
          · exfalso; exact ht_out (Or.inr (hclosed _ (Or.inr (Or.inl h)) _ hstepE))
          · exfalso; exact ht_out (Or.inr (hclosed _ (Or.inr (Or.inr h)) _ hstepE))
        by_contra hne
        have hfollow := (hdev.2 (t - 1)).2 (by rw [hprev_start]; exact Ne.symm hne)
        rw [show t - 1 + 1 = t by omega, hprev_start] at hfollow
        have hps : p G.start = v := by simp [p]
        exact ht_out (Or.inr (Or.inl (hfollow.trans hps)))
      subst hi_eq
      exact ⟨p, hpE, hp1, hloss, ρ, hdev, hwin⟩
    have hB_not_i0 : ∀ v, B v → v ∉ G.target i0 := by
      intro v hv hv_mem
      obtain ⟨p, _, hp1, hloss, _⟩ := hK3_prof v hv
      exact hloss ⟨1, hp1.symm ▸ hv_mem⟩
    -- Now contradict using any v0 ∈ B!
    obtain ⟨v0, hv0⟩ := hB_nonempty
    obtain ⟨p, hpE, _, hloss, hdev⟩ := hK3_prof v0 hv0
    obtain ⟨q, d, hqE, _, hwin, hfirst, _⟩ :=
      shortest_deviation_positional G p i0 hpE hdev
    have hd_pos : 0 < d := by
      by_contra! hd0
      have h0 : d = 0 := by omega
      rw [h0] at hwin
      exact hloss ⟨0, hwin⟩
    let u := play G q (d - 1)
    have hu_miss : u ∉ G.target i0 := hfirst (d - 1) (by omega)
    have hqu_hit : q u ∈ G.target i0 := by
      dsimp only [u]
      rw [← play_step G q (d - 1), show d - 1 + 1 = d by omega]
      exact hwin
    have hu_own : G.owner u ≠ i0 := by
      intro hown
      have := own u (q u) (hqE u)
      rw [hown] at this
      exact this hu_miss hqu_hit
    have hu_ne_start : u ≠ G.start := fun h => hu_own (by rw [h])
    obtain ⟨z, hzE, hz_miss⟩ := avoid i0 u hu_miss
    have hBu : B u := ⟨hu_ne_start, ⟨q u, z, hqE u, hzE, fun h => hz_miss (h ▸ hqu_hit)⟩⟩
    have hBqu : B (q u) := (hB_edge u hBu (q u) (hqE u)).2.1
    exact hB_not_i0 (q u) hBqu hqu_hit
  -- Part 1: 8 ≤ m follows immediately from hfive + fan!
  obtain ⟨f, hfE, hsep⟩ := hfive
  obtain ⟨x, hJx, _, hbound⟩ := fan f hfE
  have h5 : 5 ≤ (univ.filter fun v => ∃ a, play G f a = v).card := by
    let g : Fin 5 → Fin m := fun a => play G f a.val
    have hinj : Injective g := by
      intro a b hab
      rcases lt_trichotomy a.val b.val with hlt | heq | hgt
      · exact (hsep _ _ hlt (by omega) hab).elim
      · exact Fin.ext heq
      · exact (hsep _ _ hgt (by omega) hab.symm).elim
    have hsub : univ.image g ⊆ univ.filter (fun v => ∃ a, play G f a = v) := by
      intro z hz
      obtain ⟨a, _, rfl⟩ := mem_image.mp hz
      exact mem_filter.mpr ⟨mem_univ _, a.val, rfl⟩
    simpa only [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] using card_le_card hsub
  have h2 : 2 ≤ (A x).card := by
    obtain ⟨a, b, ea, eb, hab⟩ := hJx
    have hsub : ({a, b} : Finset (Fin m)) ⊆ A x := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl <;> simp [A, ea, eb]
    have hcard : ({a, b} : Finset (Fin m)).card = 2 := card_pair hab
    exact hcard ▸ card_le_card hsub
  exact ⟨by omega, f, hfE, hsep⟩

end OMA.P_positional_nash_reachability_games_R3_H4_R1_H2_R1_H1

open OMA.S_positional_nash_reachability_games in
theorem OMA.solution : OMA.R_positional_nash_reachability_games_R3_H4_R1_H2_R1.H1 := by
  intro m k G hbad
  obtain ⟨G', _, hstart, hsub, hbad', hmin, hsat⟩ :=
    OMA.P_positional_nash_reachability_games_R3_H4_R1_H2_R1_H1.exists_tight_counterexample G hbad
  obtain ⟨hm, f, hfE, hsep⟩ :=
    OMA.P_positional_nash_reachability_games_R3_H4_R1_H2_R1_H1.tight_bound G' hbad' hmin hsat
  refine ⟨hm, f, fun v => hsub v (f v) (hfE v), ?_⟩
  have hplay : ∀ t, play G f t = play G' f t := by
    intro t
    simp only [play, hstart]
  intro a b hab hb
  rw [hplay a, hplay b]
  exact hsep a b hab hb
