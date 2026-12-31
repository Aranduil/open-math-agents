import OMAStatements.S_lee_yang_first_zero_covering_conjecture

-- Credit: @qtyan0721. AI assistance: Codex.
-- Inspired by Y. Watanabe, arXiv:2612.02542, Thm 11.6 and Cor 11.9.
-- Use the rational circle parameter x with field angle 2 arctan x.
-- The mesh test below uses unnormalized moduli and only finitely many
-- evaluations per input. No zero, minimum or root finder occurs in H3.

namespace OMA.R_lee_yang_first_zero_covering_conjecture_R1

open OMA.S_lee_yang_first_zero_covering_conjecture
open Filter Topology

/-- A connected base has a first zero, with a one-sided linear upper bound. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (e : E → Sym2 V)
    (J : E → ℝ), (∀ b, ¬ (e b).IsDiag) → (adj e).Connected → (∀ b, 0 < J b) →
    ∃ T : ℝ, 0 < T ∧ Z e J (2 * Real.arctan T) = 0 ∧
      (∀ t : ℝ, 0 < t → t < 2 * Real.arctan T → Z e J t ≠ 0) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → x < T →
        ‖Z e J (2 * Real.arctan x)‖ ≤ C * (T - x)

/-- The order at the end of a zero-free interval is bounded by the
number of components. An endpoint which is not a zero has order zero. -/
def H2 : Prop :=
  ∀ (W D : Type) [Fintype W] [DecidableEq W] [Fintype D] (d : D → Sym2 W)
    (K : D → ℝ), (∀ b, 0 < K b) → ∀ T : ℝ, 0 < T →
    (∀ x : ℝ, 0 < x → x < T → Z d K (2 * Real.arctan x) ≠ 0) →
    ∃ k : ℕ, k ≤ Nat.card (adj d).ConnectedComponent ∧
      (0 < k → Z d K (2 * Real.arctan T) = 0) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 ≤ x → x < T →
        c * (T - x) ^ k ≤ ‖Z d K (2 * Real.arctan x)‖

/-- Rational weights and a rational mesh. Either the endpoint comparison
holds or some sample on the lift is within a mesh error of zero. -/
def H3 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (e : E → Sym2 V),
    (∀ b, ¬ (e b).IsDiag) → (adj e).Connected →
    ∀ (W D : Type) [Fintype W] [DecidableEq W] [Fintype D] (d : D → Sym2 W)
      (p : W → V) (f : D → E), IsCover e d p f →
    ∀ a : E → ℚ, (∀ b, 1 < a b) →
    ∀ u : ℚ, 0 < u → ∀ m : ℕ, 0 < m →
      let J := fun b => Real.log (a b : ℝ)
      ‖Z d (J ∘ f) (2 * Real.arctan u)‖ ^ Fintype.card V ≤
        ‖Z e J (2 * Real.arctan u)‖ ^ Fintype.card W ∨
      ∃ i : Fin (m + 1),
        (m : ℝ) * ‖Z d (J ∘ f) (2 * Real.arctan ((i.val : ℝ) * u / m))‖ ≤
          2 * Fintype.card W * (u : ℝ) * ‖Z d (J ∘ f) 0‖

lemma common_edge {W D : Type} {d : D → Sym2 W} {b : D} {x y : W}
    (hx : x ∈ d b) (hy : y ∈ d b) : (adj d).Reachable x y := by
  by_cases h : x = y
  · subst y
    exact .refl _
  obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hx
  rw [hz, Sym2.mem_iff] at hy
  have h' : (adj d).Adj x y := by
    rw [adj, SimpleGraph.fromRel_adj]
    exact ⟨h, Or.inl ⟨b, by rw [hy.resolve_left (Ne.symm h)]; exact hz⟩⟩
  exact h'.reachable

lemma lift_walk {V E W D : Type} {e : E → Sym2 V} {d : D → Sym2 W}
    {p : W → V} {f : D → E} (hc : IsCover e d p f)
    {u v : V} (w : (adj e).Walk u v) (x : W) (hx : p x = u) :
    ∃ y, (adj d).Reachable x y ∧ p y = v := by
  induction w generalizing x with
  | nil => exact ⟨x, .refl _, hx⟩
  | @cons u v z h _ ih =>
    rw [adj, SimpleGraph.fromRel_adj] at h
    obtain ⟨b, hb⟩ : ∃ b, e b = s(u, v) := by
      rcases h.2 with hh | ⟨b, hb⟩
      · exact hh
      · exact ⟨b, hb.trans Sym2.eq_swap⟩
    have hx' : p x ∈ e b := by rw [hx, hb]; exact Sym2.mem_mk_left _ _
    obtain ⟨b', hbx, hfb⟩ := (hc.2.2 x).2.2 hx'
    have hv : v ∈ Sym2.map p (d b') := by
      rw [← hc.1, hfb, hb]
      exact Sym2.mem_mk_right _ _
    obtain ⟨y, hy, hpy⟩ := Sym2.mem_map.mp hv
    obtain ⟨s, hs, hps⟩ := ih y hpy
    exact ⟨s, (common_edge (d := d) (b := b') hbx hy).trans hs, hps⟩

lemma over_component {V E W D : Type} {e : E → Sym2 V} {d : D → Sym2 W}
    {p : W → V} {f : D → E} (hg : (adj e).Connected) (hc : IsCover e d p f)
    (x : W) (v : V) : ∃ y, (adj d).Reachable x y ∧ p y = v := by
  obtain ⟨w⟩ := hg.preconnected (p x) v
  exact lift_walk hc w x rfl

lemma edge_point {V : Type} (a : Sym2 V) : ∃ y, y ∈ a := by
  induction a using Sym2.inductionOn with
  | _ u v => exact ⟨u, Sym2.mem_mk_left _ _⟩

/-- A nontrivial cover has a component with more than one sheet. -/
lemma component_count :
  ∀ (V E : Type) [Fintype V] (e : E → Sym2 V), (∀ b, ¬ (e b).IsDiag) →
    (adj e).Connected → ∀ (W D : Type) [Fintype W] (d : D → Sym2 W)
      (p : W → V) (f : D → E), IsCover e d p f → ¬ IsTrivial d p f →
      Nat.card (adj d).ConnectedComponent * Fintype.card V < Fintype.card W := by
  intro V E _ e _ hg W D _ d p f hc hn
  let q : W → (adj d).ConnectedComponent × V := fun y => ((adj d).connectedComponentMk y, p y)
  have hsur : Function.Surjective q := by
    rintro ⟨c, v⟩
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ x =>
      obtain ⟨y, hy, hpy⟩ := over_component hg hc x v
      exact ⟨y, Prod.ext (SimpleGraph.ConnectedComponent.sound hy.symm) hpy⟩
  have hle := Nat.card_le_card_of_surjective q hsur
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_prod]
  apply lt_of_le_of_ne hle
  intro heq
  have hbij := (Nat.bijective_iff_surjective_and_card q).mpr ⟨hsur, heq.symm⟩
  apply hn
  intro x
  have hinj : Set.InjOn p {y | (adj d).Reachable x y} := by
    intro y hy z hz he
    apply hbij.1
    apply Prod.ext _ he
    exact SimpleGraph.ConnectedComponent.sound
      ((show (adj d).Reachable x y from hy).symm.trans hz)
  refine ⟨⟨fun _ _ => Set.mem_univ _, hinj, fun v _ => over_component hg hc x v⟩,
      fun _ _ => Set.mem_univ _, ?_, ?_⟩
  · rintro a ⟨y, hy, hya⟩ b ⟨z, hz, hzb⟩ hab
    have hyb : p y ∈ Sym2.map p (d b) := by
      rw [← hc.1, ← hab, hc.1]
      exact Sym2.mem_map.mpr ⟨y, hya, rfl⟩
    obtain ⟨y', hy', he⟩ := Sym2.mem_map.mp hyb
    have hxy' : (adj d).Reachable x y' := hz.trans (common_edge hzb hy')
    have : y' = y := hinj hxy' hy he
    subst y'
    exact (hc.2.2 y).2.1 hya hy' hab
  · intro b _
    obtain ⟨v, hv⟩ := edge_point (e b)
    obtain ⟨y, hy, hpy⟩ := over_component hg hc x v
    rw [← hpy] at hv
    obtain ⟨a, ha, hfa⟩ := (hc.2.2 y).2.2 hv
    exact ⟨a, ⟨y, hy, ha⟩, hfa⟩

lemma z_cont {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (e : E → Sym2 V) (t : ℝ) :
    Continuous (fun J : E → ℝ => ‖Z e J t‖) := by
  unfold Z
  fun_prop

lemma mesh_closed {I : Type} [Finite I]
    {A B : ℕ → ℝ} {C : I → ℕ → ℝ} {D : ℕ → ℝ}
    {a b : ℝ} {c : I → ℝ} {d : ℝ}
    (hA : Tendsto A atTop (𝓝 a)) (hB : Tendsto B atTop (𝓝 b))
    (hC : ∀ i, Tendsto (C i) atTop (𝓝 (c i)))
    (hD : Tendsto D atTop (𝓝 d))
    (h : ∀ r, A r ≤ B r ∨ ∃ i, C i r ≤ D r) :
    a ≤ b ∨ ∃ i, c i ≤ d := by
  by_contra hn
  have hba := hB.eventually_lt hA (lt_of_not_ge (not_or.mp hn).1)
  have hall : ∀ᶠ r in atTop, ∀ i, D r < C i r := by
    apply eventually_all.mpr
    exact fun i => hD.eventually_lt (hC i) (lt_of_not_ge fun hi => (not_or.mp hn).2 ⟨i, hi⟩)
  obtain ⟨r, hr, hs⟩ := (hba.and hall).exists
  rcases h r with hr' | ⟨i, hi⟩
  · exact (not_le_of_gt hr) hr'
  · exact (not_le_of_gt (hs i)) hi

lemma rat_weights {E : Type} (J : E → ℝ) (hj : ∀ e, 0 < J e) :
    ∃ a : ℕ → E → ℚ, (∀ r b, 1 < a r b) ∧
      Tendsto (fun r b => Real.log (a r b : ℝ)) atTop (𝓝 J) := by
  choose a _ha hb ht using fun b : E => Real.exists_seq_rat_strictAnti_tendsto (Real.exp (J b))
  refine ⟨fun r b => a b r, ?_, tendsto_pi_nhds.mpr ?_⟩
  · intro r b
    have h' : 1 < (a b r : ℝ) := lt_trans (Real.one_lt_exp_iff.mpr (hj b)) (hb b r)
    exact_mod_cast h'
  · intro b
    simpa only [Real.log_exp] using (ht b).log (Real.exp_pos (J b)).ne'

lemma rational_test {E I : Type} [Finite I] (A B : (E → ℝ) → ℝ)
    (C : I → (E → ℝ) → ℝ) (D : (E → ℝ) → ℝ)
    (ha : Continuous A) (hb : Continuous B) (hc : ∀ i, Continuous (C i)) (hd : Continuous D)
    (h : ∀ a : E → ℚ, (∀ b, 1 < a b) →
      let K := fun b => Real.log (a b : ℝ)
      A K ≤ B K ∨ ∃ i, C i K ≤ D K)
    (J : E → ℝ) (hj : ∀ b, 0 < J b) :
    A J ≤ B J ∨ ∃ i, C i J ≤ D J := by
  obtain ⟨a, ha', ht⟩ := rat_weights J hj
  exact mesh_closed (C := fun i r => C i (fun b => Real.log (a r b : ℝ)))
    (c := fun i => C i J) ((ha.tendsto J).comp ht) ((hb.tendsto J).comp ht)
    (fun i => ((hc i).tendsto J).comp ht) ((hd.tendsto J).comp ht)
    (fun r => h (a r) (ha' r))

lemma z_lift_cont {W D E : Type} [Fintype W] [Fintype D] [DecidableEq W]
    (d : D → Sym2 W) (f : D → E) (t : ℝ) :
    Continuous (fun J : E → ℝ => ‖Z d (J ∘ f) t‖) := by
  unfold Z
  simp only [Function.comp_apply]
  fun_prop

/-- For a fixed mesh the alternative is closed. Approximate the positive
edge weights from above, before selecting a sample from the mesh. -/
lemma real_mesh (h : H3)
    {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (e : E → Sym2 V)
    (J : E → ℝ) (he : ∀ b, ¬ (e b).IsDiag) (hg : (adj e).Connected) (hj : ∀ b, 0 < J b)
    {W D : Type} [Fintype W] [DecidableEq W] [Fintype D] (d : D → Sym2 W)
    (p : W → V) (f : D → E) (hc : IsCover e d p f)
    (u : ℚ) (hu : 0 < u) (m : ℕ) (hm : 0 < m) :
    ‖Z d (J ∘ f) (2 * Real.arctan u)‖ ^ Fintype.card V ≤
      ‖Z e J (2 * Real.arctan u)‖ ^ Fintype.card W ∨
    ∃ i : Fin (m + 1),
      (m : ℝ) * ‖Z d (J ∘ f) (2 * Real.arctan ((i.val : ℝ) * u / m))‖ ≤
        2 * Fintype.card W * (u : ℝ) * ‖Z d (J ∘ f) 0‖ := by
  exact rational_test
    (fun K => ‖Z d (K ∘ f) (2 * Real.arctan u)‖ ^ Fintype.card V)
    (fun K => ‖Z e K (2 * Real.arctan u)‖ ^ Fintype.card W)
    (fun (i : Fin (m+1)) K =>
      (m : ℝ) * ‖Z d (K ∘ f) (2 * Real.arctan ((i.val : ℝ) * u / m))‖)
    (fun K => 2 * Fintype.card W * (u : ℝ) * ‖Z d (K ∘ f) 0‖)
    ((z_lift_cont d f _).pow _) ((z_cont e _).pow _)
    (fun _ => continuous_const.mul (z_lift_cont d f _))
    (continuous_const.mul (z_lift_cont d f 0))
    (fun a ha => h V E e he hg W D d p f hc a ha u hu m hm) J hj

/-- The rational meshes detect the exponent gap without taking a limit
of the minimizing indices. All norms on the shorter interval have the
same explicit positive lower bound. -/
lemma order_bound (n N k : ℕ) (A B : ℝ → ℝ) (T c C L : ℝ)
    (ht : 0 < T) (hlo : 0 < c) (hhi : 0 < C) (hl : 0 ≤ L)
    (ha : ∀ x, 0 < x → x < T → 0 ≤ A x ∧ A x ≤ C * (T-x))
    (hb : ∀ x, 0 ≤ x → x < T → c * (T-x)^k ≤ B x)
    (hm : ∀ u : ℚ, 0 < u → ∀ m : ℕ, 0 < m →
       B u ^ n ≤ A u ^ N ∨
       ∃ i : Fin (m+1), (m : ℝ) * B ((i.val : ℝ) * u / m) ≤ L * u) :
    N ≤ k * n := by
  by_contra! hk
  have hp : 0 < c ^ n / C ^ N := by positivity
  obtain ⟨u, hu, hT⟩ := exists_rat_btwn (show max 0 (max (T-1) (T-c^n/C^N)) < T from
    max_lt ht (max_lt (sub_lt_self _ one_pos) (sub_lt_self _ hp)))
  obtain ⟨hu0, hu'⟩ := max_lt_iff.mp hu
  obtain ⟨hu1, hu2⟩ := max_lt_iff.mp hu'
  have huq : 0 < u := by exact_mod_cast hu0
  let v := T - (u : ℝ)
  have hv : 0 < v := sub_pos.mpr hT
  have hv1 : v ≤ 1 := (sub_lt_comm.mp hu1).le
  have hv2 : v * C ^ N < c ^ n := (lt_div_iff₀ (by positivity)).mp (sub_lt_comm.mp hu2)
  have hcomp : A u ^ N < B u ^ n := by
    calc
      A u ^ N ≤ (C * v) ^ N := pow_le_pow_left₀ (ha u hu0 hT).1 (ha u hu0 hT).2 _
      _ = C ^ N * v ^ N := mul_pow _ _ _
      _ ≤ C ^ N * v ^ (k*n+1) := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hv.le hv1 hk) (by positivity)
      _ = (v * C ^ N) * v ^ (k*n) := by rw [pow_succ]; ring
      _ < c ^ n * v ^ (k*n) := mul_lt_mul_of_pos_right hv2 (by positivity)
      _ = (c * v^k) ^ n := by rw [mul_pow, pow_mul]
      _ ≤ B u ^ n := pow_le_pow_left₀ (by positivity) (hb u hu0.le hT) _
  have hd : 0 < c * v ^ k := by positivity
  obtain ⟨m, hm'⟩ := exists_nat_gt (L * (u : ℝ) / (c * v ^ k))
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm'
  have hmp : 0 < m := by exact_mod_cast hm0
  rcases hm u huq m hmp with hh | ⟨i, hi⟩
  · exact (not_le_of_gt hcomp) hh
  let x := (i.val : ℝ) * u / m
  have hx : 0 ≤ x := by unfold x; positivity
  have hix : (i.val : ℝ) ≤ m := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
  have hxu : x ≤ u := by
    apply (div_le_iff₀ hm0).mpr
    rw [mul_comm (u : ℝ)]
    exact mul_le_mul_of_nonneg_right hix hu0.le
  have hxb : c * v ^ k ≤ B x := by
    apply le_trans _ (hb x hx (hxu.trans_lt hT))
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hv.le (sub_le_sub_left hxu T) k) hlo.le
  exact (not_le_of_gt ((div_lt_iff₀ hd).mp hm')) <|
    (mul_le_mul_of_nonneg_left hxb hm0.le).trans hi

lemma zero_bound {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (e : E → Sym2 V)
    (J : E → ℝ) {t : ℝ} (ht : 0 < t) (hz : Z e J t = 0) :
    firstZero e J ≤ t := by
  apply csInf_le
  · exact ⟨0, fun _ hx => hx.1.le⟩
  · exact ⟨ht, hz⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_lee_yang_first_zero_covering_conjecture.main := by
  intro h1 h2 h3 V E _ _ _ e J he hg hj W D _ _ _ d p f hc
  obtain ⟨T, ht, hz, hfirst, C, hC, hupper⟩ := h1 V E e J he hg hj
  have hang : 0 < 2 * Real.arctan T := mul_pos (by norm_num) (Real.arctan_pos.mpr ht)
  have hbase : firstZero e J = 2 * Real.arctan T := by
    apply le_antisymm (zero_bound e J hang hz)
    apply le_csInf
    · exact ⟨_, hang, hz⟩
    · intro s hs
      exact le_of_not_gt fun hlt => hfirst s hs.1 hlt hs.2
  rw [hbase]
  by_cases hfree : ∀ x : ℝ, 0 < x → x < T → Z d (J ∘ f) (2 * Real.arctan x) ≠ 0
  · obtain ⟨k, hk, hz', c, hC', hlower⟩ :=
      h2 W D d (J ∘ f) (fun b => hj (f b)) T ht hfree
    have hcard : Fintype.card W ≤ k * Fintype.card V := by
      apply order_bound (Fintype.card V) (Fintype.card W) k
        (fun x => ‖Z e J (2 * Real.arctan x)‖)
        (fun x => ‖Z d (J ∘ f) (2 * Real.arctan x)‖)
        T c C (2 * Fintype.card W * ‖Z d (J ∘ f) 0‖)
        ht hC' hC (by positivity) (fun x hx hx' => ⟨norm_nonneg _, hupper x hx hx'⟩) hlower
      intro u hu m hm
      rw [mul_right_comm (2 * (Fintype.card W : ℝ)) ‖Z d (J ∘ f) 0‖ (u : ℝ)]
      exact real_mesh h3 e J he hg hj d p f hc u hu m hm
    have hw : Nonempty W := by
      obtain ⟨x⟩ := hg.nonempty
      obtain ⟨y, _⟩ := hc.2.1 x
      exact ⟨y⟩
    have hk' : 0 < k := by
      by_contra! hk0
      rw [Nat.eq_zero_of_le_zero hk0, zero_mul] at hcard
      exact (not_le_of_gt (Fintype.card_pos_iff.mpr hw)) hcard
    refine ⟨zero_bound d (J ∘ f) hang (hz' hk'), fun _ => ?_⟩
    by_contra hn
    exact (not_le_of_gt (component_count V E e he hg W D d p f hc hn))
      (hcard.trans (Nat.mul_le_mul_right _ hk))
  · push Not at hfree
    obtain ⟨x, hx, hxT, hxz⟩ := hfree
    have hlt := lt_of_le_of_lt (zero_bound d (J ∘ f)
      (mul_pos (by norm_num : (0:ℝ) < 2) (Real.arctan_pos.mpr hx)) hxz)
      (mul_lt_mul_of_pos_left (Real.arctan_strictMono hxT) (by norm_num : (0:ℝ) < 2))
    exact ⟨hlt.le, fun heq => (hlt.ne heq).elim⟩

end OMA.R_lee_yang_first_zero_covering_conjecture_R1
