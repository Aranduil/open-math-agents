import OMAReductions.R_opg_simultaneous_partition_of_hypergraphs_R2

-- Reduction opg-simultaneous-partition-of-hypergraphs.R2.H2.R2 of step opg-simultaneous-partition-of-hypergraphs.R2.H2
-- Credit: @Jinxboy

namespace OMA.R_opg_simultaneous_partition_of_hypergraphs_R2_H2_R2

/-!
## Two stages of colouring and the location of large codegrees

For a family with m edges, call a vertex or a pair heavy if it occurs in
more than sqrt(m) edges. Freeze the heavy vertices U of H. Unless K has
a heavy pair inside U, its conditional mean concentrates. Simultaneously
the conditional mean of H can reach its benchmark. Now complete the
colouring, using concentration for H and positive mass at the mean for K.
This gives separate errors C(r) m_i^(3/4), regardless of the size ratio.

Apply this in both directions. It remains to study a common heavy pair
(H1), or disjoint sets of heavy pairs with each family having a heavy
pair among the other family's heavy vertices (H2).

The translated exchange is due to @Deldor14 (PR 275603).
The local fourth moment, conditional averaging and completion estimates
are adapted from @para1lel's weighted-trace reduction and @Deldor14's
PR 285481. Below, all edges contribute, even those wholly inside U.
-/
open Finset Filter Asymptotics OMA.S_opg_simultaneous_partition_of_hypergraphs
open scoped Classical
noncomputable section

def H1 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ g : ℕ → ℝ, g =o[atTop] (fun m : ℕ => (m:ℝ)) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H K : Finset (Finset V)),
    (∀ e ∈ H, e.card = r) → (∀ e ∈ K, e.card = r) →
    ((H.card:ℝ) ^ (3/4:ℝ))^2 < (∑ e ∈ H, (#{f ∈ H | 2 ≤ (e ∩ f).card} : ℝ)) →
    ((K.card:ℝ) ^ (3/4:ℝ))^2 < (∑ e ∈ K, (#{f ∈ K | 2 ≤ (e ∩ f).card} : ℝ)) →
    let pair := fun (S : Finset (Finset V)) (x y : V) =>
      Real.sqrt S.card < (#{e ∈ S | x ∈ e ∧ y ∈ e} : ℝ)
    (∃ x y, x ≠ y ∧ pair H x y ∧ pair K x y) →
    ∃ c : V → Fin r,
      (r.factorial : ℝ) * H.card / (r : ℝ)^r - g H.card ≤ numMeetingAll c H ∧
      (r.factorial : ℝ) * K.card / (r : ℝ)^r - g K.card ≤ numMeetingAll c K

def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ g : ℕ → ℝ, g =o[atTop] (fun m : ℕ => (m:ℝ)) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H K : Finset (Finset V)),
    (∀ e ∈ H, e.card = r) → (∀ e ∈ K, e.card = r) →
    ((H.card:ℝ) ^ (3/4:ℝ))^2 < (∑ e ∈ H, (#{f ∈ H | 2 ≤ (e ∩ f).card} : ℝ)) →
    ((K.card:ℝ) ^ (3/4:ℝ))^2 < (∑ e ∈ K, (#{f ∈ K | 2 ≤ (e ∩ f).card} : ℝ)) →
    let pair := fun (S : Finset (Finset V)) (x y : V) =>
      Real.sqrt S.card < (#{e ∈ S | x ∈ e ∧ y ∈ e} : ℝ)
    let hot := fun (S : Finset (Finset V)) (x : V) =>
      Real.sqrt S.card < (#{e ∈ S | x ∈ e} : ℝ)
    (¬ ∃ x y, x ≠ y ∧ pair H x y ∧ pair K x y) →
    (∃ x y, x ≠ y ∧ hot H x ∧ hot H y ∧ pair K x y) →
    (∃ x y, x ≠ y ∧ hot K x ∧ hot K y ∧ pair H x y) →
    ∃ c : V → Fin r,
      (r.factorial : ℝ) * H.card / (r : ℝ)^r - g H.card ≤ numMeetingAll c H ∧
      (r.factorial : ℝ) * K.card / (r : ℝ)^r - g K.card ≤ numMeetingAll c K

variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} [NeZero r]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/reductions/opg-simultaneous-partition-of-hypergraphs.R2.H2.R1.lean#L81-L361 (via LTS Wiki)
set_option maxHeartbeats 2400000 in
private theorem local_mass (hr : 2 ≤ r) (K0 : Finset (Finset V)) (hk0 : ∀ e ∈ K0, e.card = r)
    (X0 : Finset V → (V → Fin r) → ℝ)
    (loc0 : ∀ e ∈ K0, ∀ c b, (∀ v ∈ e, c v = b v) → X0 e c = X0 e b)
    (z0 : ∀ e ∈ K0, ∑ c, X0 e c = 0) :
    (Fintype.card (V → Fin r) : ℝ) ≤
      (#{c | 0 ≤ ∑ e ∈ K0, X0 e c} : ℝ) * (8*(16*(r:ℝ))^r) := by
  let av {I : Type} [Fintype I] (f : I → ℝ) : ℝ := (∑ i, f i) / Fintype.card I
  have av_def {I : Type} [Fintype I] (f : I → ℝ) : av f = (∑ i, f i) / Fintype.card I := rfl
  have mono {I : Type} [Fintype I] {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : av f ≤ av g :=
    div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)
  have nn {I : Type} [Fintype I] {f : I → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ av f :=
    div_nonneg (sum_nonneg fun i _ => h i) (by positivity)
  have con {I : Type} [Fintype I] [Nonempty I] (x : ℝ) : av (fun _ : I => x) = x := by
    have t : (Fintype.card I : ℝ) ≠ 0 := by positivity
    simp only [av,sum_const,card_univ,nsmul_eq_mul]
    field_simp
  have add {I : Type} [Fintype I] (f g : I → ℝ) :
      av (fun i => f i + g i) = av f + av g := by rw [av_def,sum_add_distrib,add_div]
  have sub {I : Type} [Fintype I] (f g : I → ℝ) :
      av (fun i => f i - g i) = av f - av g := by rw [av_def,sum_sub_distrib,sub_div]
  have mul {I : Type} [Fintype I] (a : ℝ) (g : I → ℝ) :
      av (fun i => a * g i) = a * av g := by rw [av_def,← mul_sum,mul_div_assoc]
  have commute {I J : Type} [Fintype I] [Fintype J] (f : I → J → ℝ) :
      av (fun i => av (f i)) = av (fun j => av fun i => f i j) := by
    simp only [av,div_eq_mul_inv,← sum_mul]
    rw [sum_comm,mul_right_comm]
  have avsum {I : Type} [Fintype I] {A : Type} (s : Finset A) (f : A → I → ℝ) :
      av (fun i => ∑ a ∈ s, f a i) = ∑ a ∈ s, av (f a) := by
    simp only [av,div_eq_mul_inv,← sum_mul]
    rw [sum_comm]

  let m2 {I : Type} [Fintype I] (f : I → ℝ) := av fun i => f i ^ 2
  let m4 {I : Type} [Fintype I] (f : I → ℝ) := av fun i => f i ^ 4
  have pos2 {I : Type} [Fintype I] (f : I → ℝ) : 0 ≤ m2 f := nn fun _ => sq_nonneg _
  have cross {I : Type} [Fintype I] (a b : I → ℝ) :
      (av fun i => a i ^ 2 * b i ^ 2)^2 ≤ m4 a * m4 b := by
    have h := sum_mul_sq_le_sq_mul_sq univ (fun i => a i ^ 2) (fun i => b i ^ 2)
    simp only [← pow_mul] at h
    unfold m4 av
    rw [div_pow,div_mul_div_comm, sq (Fintype.card I : ℝ)]
    exact div_le_div_of_nonneg_right h (by positivity)

  have mixed {I : Type} [Fintype I] (a b : I → ℝ) (L K : ℝ) (hL : 0 ≤ L) (hk : 16*L ≤ K)
      (ha : m4 a ≤ K * m2 a ^ 2) (hb : m4 b ≤ L * m2 b ^ 2) :
      4 * (av fun i => a i ^ 2 * b i ^ 2) ≤ K * m2 a * m2 b := by
    have hn : 0 ≤ K := by linarith
    have u := pos2 a
    have v := pos2 b
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ = 16 * (av fun i => a i ^ 2 * b i ^ 2)^2 := by ring
      _ ≤ 16 * (m4 a * m4 b) := by gcongr; exact cross a b
      _ ≤ 16 * (K * m2 a ^ 2 * (L * m2 b ^ 2)) := by
        have h : 0 ≤ m4 b := nn fun i => by positivity
        gcongr
      _ = 16*L * (K * m2 a ^ 2 * m2 b ^ 2) := by ring
      _ ≤ K * (K * m2 a ^ 2 * m2 b ^ 2) := by gcongr
      _ = _ := by ring

  have bound {J : Type} [Fintype J] [Nonempty J] (g : J → ℝ) (h : ∀ j, 0 ≤ g j) (j : J) :
      g j ≤ Fintype.card J * av g := by
    have hn : (Fintype.card J:ℝ) ≠ 0 := by positivity
    rw [av_def,mul_div_cancel₀ _ hn]
    exact single_le_sum (fun i _ => h i) (mem_univ j)

  have resample {J : Type} [Fintype J] [Nonempty J] (v : V)
      (f : (V → J) → ℝ) :
      av (fun c : V → J => av fun j => f (Function.update c v j)) = av f := by
    let T : ((V → J) × J) → ((V → J) × J) := fun p => (Function.update p.1 v p.2,p.1 v)
    have ht : Function.Involutive T := by
      rintro ⟨c,j⟩
      simp [T, Function.update_idem,Function.update_eq_self]
    have h := Fintype.sum_equiv (Function.Involutive.toPerm T ht)
      (fun p => f (Function.update p.1 v p.2)) (fun p => f p.1) (fun _ => rfl)
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
    suffices av (fun c : V → J => av fun j => f (Function.update c v j)) =
        av (fun c : V → J => av fun _ : J => f c) by simpa only [con] using this
    simp only [av,div_eq_mul_inv,← sum_mul,h]

  have second {J : Type} [Fintype J] [Nonempty J] (x : ℝ) (b : J → ℝ) (h : av b = 0) :
      (av fun j => (x + b j)^2) = x^2 + av fun j => b j ^ 2 := by
    simp only [add_sq,add,con,mul (2*x),h,mul_zero,add_zero]

  have fourth {J : Type} [Fintype J] [Nonempty J] (x : ℝ) (b : J → ℝ) (h : av b = 0) :
      (av fun j => (x + b j)^4) ≤
        x^4 + 8 * (av fun j => x^2 * b j ^ 2) + 3 * av fun j => b j ^ 4 := by
    calc
      _ ≤ av fun j => x^4 + 4*x^3*b j + 8 * (x^2 * b j^2) + 3 * b j^4 := by
        apply mono
        intro j
        nlinarith only [sq_nonneg (x*b j-b j^2)]
      _ = _ := by simp only [add,con,mul (4*x^3),mul 8,mul 3,h,mul_zero,add_zero]

  have combine {I J : Type} [Fintype I] [Fintype J] [Nonempty J] (a : I → ℝ) (b : J → I → ℝ) (z : ∀ i, (av fun j => b j i) = 0)
      (L K : ℝ) (hL : 0 ≤ L) (hk : 16 * L ≤ K) (hr : 3 * L * Fintype.card J ≤ K)
      (ha : m4 a ≤ K * m2 a ^ 2) (hb : ∀ j, m4 (b j) ≤ L * m2 (b j) ^ 2) :
      (av fun i => av fun j => (a i + b j i)^4) ≤
        K * (av fun i => av fun j => (a i + b j i)^2)^2 := by
    let W := av fun j => m2 (b j)
    have w : 0 ≤ W := nn fun j => pos2 (b j)
    have k : 0 ≤ K := by linarith
    have e2 : (av fun i => av fun j => (a i + b j i)^2) = m2 a + W := by
      simp only [second _ _ (z _),add]
      rw [commute (fun i j => b j i ^ 2)]
    have hm : 4 * (av fun i => av fun j => a i ^ 2 * b j i ^ 2) ≤ K * m2 a * W := by
      rw [commute,← mul]
      unfold W
      rw [← mul]
      exact mono fun j => mixed a (b j) L K hL hk ha (hb j)
    have hq : 3 * (av fun i => av fun j => b j i ^ 4) ≤ K * W * W := by
      rw [commute,← mul]
      change _ ≤ K * W * av (fun j => m2 (b j))
      rw [← mul]
      apply mono
      intro j
      have uj := pos2 (b j)
      calc
        3 * m4 (b j) ≤ 3 * (L * m2 (b j)^2) := by gcongr; exact hb j
        _ = 3 * L * m2 (b j) * m2 (b j) := by ring
        _ ≤ 3 * L * (Fintype.card J * W) * m2 (b j) := by
          gcongr
          exact bound _ (fun j => pos2 (b j)) j
        _ = 3 * L * Fintype.card J * W * m2 (b j) := by ring
        _ ≤ _ := by gcongr
    rw [e2]
    refine le_trans (mono (fun i => fourth (a i) (fun j => b j i) (z i))) ?_
    rw [add,add,mul 8,mul 3]
    unfold m4 at ha
    linarith only [ha,hm,hq]

  let localSum (H : Finset (Finset V)) (T : Finset V) (d : ℕ)
      (X : Finset V → (V → Fin r) → ℝ) : Prop :=
    ∀ e ∈ H, (∀ c b, (∀ v ∈ e ∩ T, c v = b v) → X e c = X e b) ∧
      (d < (e ∩ T).card → ∀ c, X e c = 0)

  have flat (H : Finset (Finset V)) (T : Finset V) (d : ℕ)
      (X : Finset V → (V → Fin r) → ℝ) (h : localSum H T d X) (h0 : T = ∅ ∨ d = 0) :
      m4 (fun c => ∑ e ∈ H, X e c) ≤ (16*(r:ℝ))^d * m2 (fun c => ∑ e ∈ H, X e c)^2 := by
    let c₀ : V → Fin r := fun _ => 0
    have eq (c) : (∑ e ∈ H, X e c) = ∑ e ∈ H, X e c₀ := by
      refine sum_congr rfl fun e he => ?_
      by_cases hz : d < (e ∩ T).card
      · rw [(h e he).2 hz,(h e he).2 hz]
      apply (h e he).1
      intro v hv
      have := card_pos.mpr ⟨v,hv⟩
      rcases h0 with h0|h0
      · simp [h0] at hv
      · omega
    have hr : (1:ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
    have hl : (1:ℝ) ≤ (16*(r:ℝ))^d := one_le_pow₀ (by linarith)
    change m4 (fun c => ∑ e ∈ H, X e c) ≤ _
    rw [show (fun c => ∑ e ∈ H, X e c) = (fun _ : V → Fin r => ∑ e ∈ H, X e c₀) from funext eq]
    simp only [m2,m4,con,← pow_mul]
    exact le_mul_of_one_le_left (by positivity) hl

  have pieces (H : Finset (Finset V)) (S : Finset V) (v : V) (hv : v ∉ S) (d : ℕ)
      (X : Finset V → (V → Fin r) → ℝ) (h : localSum H (insert v S) (d+1) X) :
      let Y := fun e c => av fun j => X e (Function.update c v j)
      localSum H S (d+1) Y ∧
      ∀ j, localSum H S d (fun e c => X e (Function.update c v j) - Y e c) := by
    intro Y
    have eq (e) (he : e ∈ H) (c b : V → Fin r) (u : ∀ w ∈ e ∩ S, c w = b w) (j : Fin r) :
        X e (Function.update c v j) = X e (Function.update b v j) := by
      apply (h e he).1
      intro w hw
      obtain ⟨hw1,hw2⟩ := mem_inter.mp hw
      rcases mem_insert.mp hw2 with rfl|hw2
      · simp
      · have hne : w ≠ v := by rintro rfl; contradiction
        simp only [Function.update_of_ne hne, u w (mem_inter.mpr ⟨hw1,hw2⟩)]
    have ey (e) (he : e ∈ H) (c b : V → Fin r) (u : ∀ w ∈ e ∩ S, c w = b w) :
        Y e c = Y e b := congrArg av (funext (eq e he c b u))
    have vanish (e) (he : e ∈ H) (hd : d+1 < (e ∩ insert v S).card) (c) : Y e c = 0 := by
      simp only [Y,(h e he).2 hd,con]
    constructor
    · intro e he
      refine ⟨ey e he,fun hd => vanish e he (lt_of_lt_of_le hd (card_le_card ?_))⟩
      exact inter_subset_inter (Subset.refl _) (subset_insert _ _)
    · intro j e he
      refine ⟨fun c b u => by simp only [eq e he c b u,ey e he c b u],?_⟩
      intro hd c
      by_cases u : v ∈ e
      · have hs : v ∉ e ∩ S := fun q => hv (mem_inter.mp q).2
        have hh : d+1 < (e ∩ insert v S).card := by
          rw [inter_insert_of_mem u,card_insert_of_notMem hs]
          omega
        simp only [vanish e he hh,(h e he).2 hh,sub_zero]
      · have same (k : Fin r) : X e (Function.update c v k) = X e c := by
          apply (h e he).1
          intro w hw
          have hn : w ≠ v := fun h' => u (h' ▸ (mem_inter.mp hw).1)
          exact Function.update_of_ne hn _ _
        simp only [Y,same,con,sub_self]

  /- Fourth moment of a sum of arbitrary real observables of at most d coordinates. -/
  have tensor (H : Finset (Finset V)) (T : Finset V) (d : ℕ)
      (X : Finset V → (V → Fin r) → ℝ) (h : localSum H T d X) :
      m4 (fun c => ∑ e ∈ H, X e c) ≤ (16*(r:ℝ))^d * m2 (fun c => ∑ e ∈ H, X e c)^2 := by
    induction T using Finset.induction_on generalizing d X with
    | empty => exact flat H ∅ d X h (.inl rfl)
    | @insert v S hv ih =>
      cases d with
      | zero => exact flat H _ 0 X h (.inr rfl)
      | succ d =>
        let Y := fun e c => av fun j => X e (Function.update c v j)
        let Z := fun j e c => X e (Function.update c v j) - Y e c
        let F := fun c => ∑ e ∈ H, X e c
        let A := fun c => ∑ e ∈ H, Y e c
        let B := fun j c => ∑ e ∈ H, Z j e c
        obtain ⟨hy,hz⟩ := pieces H S v hv d X h
        have eq (c) (j) : A c + B j c = F (Function.update c v j) := by
          simp only [A,B,F,Z,sum_sub_distrib,add_sub_cancel]
        have hB (c) : (av fun j => B j c) = 0 := by
          unfold B
          rw [avsum H (fun e j => Z j e c)]
          exact sum_eq_zero fun e _ => by simp only [Z,sub,con,Y,sub_self]
        have hr : (1:ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
        have hk : 16 * (16*(r:ℝ))^d ≤ (16*(r:ℝ))^(d+1) := by
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have hj : 3 * (16*(r:ℝ))^d * Fintype.card (Fin r) ≤ (16*(r:ℝ))^(d+1) := by
          rw [Fintype.card_fin,pow_succ]
          nlinarith only [show 0 ≤ (16*(r:ℝ))^d * r by positivity]
        have t := combine A B hB _ _ (by positivity) hk hj (ih _ Y hy) (fun j => ih _ (Z j) (hz j))
        simp only [eq] at t
        rw [resample v (fun c => F c ^ 4),resample v (fun c => F c ^ 2)] at t
        exact t

  have minor (x s : ℝ) (hs : 0 ≤ s) :
      s^2*x^2 - x^4 + 2*s^3*x ≤ 2*s^4*(if 0 ≤ x then 1 else 0) := by
    split
    · nlinarith only [sq_nonneg (s^2-s*x),sq_nonneg (s^2-x^2)]
    · rename_i h
      have hx : x < 0 := lt_of_not_ge h
      have hn := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hs 3) hx.le
      rcases le_total x (-s) with u|u
      · have hq : s^2 ≤ x^2 := by nlinarith
        nlinarith only [hn,mul_le_mul_of_nonneg_right hq (sq_nonneg x)]
      · have hq : x^2 ≤ -(s*x) := by nlinarith
        nlinarith only [hn,mul_le_mul_of_nonneg_left hq (sq_nonneg s),sq_nonneg (x^2)]

  have tailBound {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ) (L : ℝ) (hl : 1 ≤ L)
      (h : av f = 0) (h4 : m4 f ≤ L * m2 f ^ 2) :
      (Fintype.card I : ℝ) ≤ (#{i | 0 ≤ f i} : ℝ) * (8*L) := by
    have hn : (0:ℝ) < Fintype.card I := by positivity
    rcases (pos2 f).eq_or_lt with hz|hp
    · have eq : (∑ i, f i ^ 2) = 0 := by
        exact (div_eq_zero_iff.mp (show (∑ i, f i ^ 2) / Fintype.card I = 0 from hz.symm)).resolve_right hn.ne'
      have hz' (i) : f i = 0 := by
        have hh := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (f j))).mp eq i (mem_univ i)
        simpa using hh
      simp only [hz',le_refl,filter_true,card_univ]
      exact le_mul_of_one_le_right hn.le (by linarith)
    have hl' : 0 < L := by linarith
    let s := Real.sqrt (2*L*m2 f)
    let p := av (fun i => if 0 ≤ f i then (1:ℝ) else 0)
    have hs : s^2 = 2*L*m2 f := Real.sq_sqrt (by positivity)
    have hs' : s^4 = (2*L*m2 f)^2 := by rw [← hs,← pow_mul]
    have hw := mono (fun i => minor (f i) s (Real.sqrt_nonneg _))
    rw [add,sub,mul (s^2),mul (2*s^3),h,mul (2*s^4)] at hw
    change s^2*m2 f - m4 f + 2*s^3*0 ≤ 2*s^4*p at hw
    rw [hs,hs'] at hw
    have h1 : 1 ≤ p * (8*L) := by
      apply le_of_mul_le_mul_left _ (show 0 < L * m2 f ^ 2 by positivity)
      linarith only [hw,h4]
    simp only [p,av_def,sum_boole] at h1
    rw [div_mul_eq_mul_div,le_div_iff₀ hn,one_mul] at h1
    exact h1
  let F := fun c => ∑ e ∈ K0, X0 e c
  have cent : av F = 0 := by
    unfold F
    rw [avsum]
    exact sum_eq_zero fun e he => by rw [av_def,z0 e he,zero_div]
  have loc : localSum K0 univ r X0 := by
    intro e he
    rw [inter_univ,hk0 e he]
    exact ⟨loc0 e he, fun h => (lt_irrefl _ h).elim⟩
  have hrr : (2:ℝ) ≤ r := by exact_mod_cast hr
  exact tailBound F _ (one_le_pow₀ (by linarith)) cent (tensor K0 univ r X0 loc)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/reductions/opg-simultaneous-partition-of-hypergraphs.R2.H2.R1.lean#L363-L380 (via LTS Wiki)
private theorem select_near {A : Type} [Fintype A] [Nonempty A] (X : A → ℝ)
    (B : Finset A) (μ s C : ℝ) (ns : 0 ≤ s) (nc : 0 ≤ C)
    (mass : (Fintype.card A : ℝ) ≤ B.card * C^2)
    (var : ∑ a, (X a - μ)^2 ≤ (Fintype.card A : ℝ) * s^2) :
    ∃ a ∈ B, μ - C*s ≤ X a := by
  have bn : B.Nonempty := by
    by_contra hb
    rw [not_nonempty_iff_eq_empty.mp hb,card_empty,Nat.cast_zero,zero_mul] at mass
    exact (by positivity : 0 < (Fintype.card A : ℝ)).not_ge mass
  by_contra bad
  have strict : (∑ _a ∈ B, (C*s)^2) < ∑ a ∈ B, (X a - μ)^2 := by
    refine sum_lt_sum_of_nonempty bn fun a ha => ?_
    have h := lt_of_not_ge (fun hh => bad ⟨a,ha,hh⟩)
    nlinarith [mul_nonneg nc ns]
  have sub : ∑ a ∈ B, (X a - μ)^2 ≤ ∑ a, (X a - μ)^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun _ _ _ => sq_nonneg _)
  rw [sum_const,nsmul_eq_mul,mul_pow,← mul_assoc] at strict
  exact strict.not_ge (sub.trans (var.trans (mul_le_mul_of_nonneg_right mass (sq_nonneg _))))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/reductions/opg-simultaneous-partition-of-hypergraphs.R2.H2.R1.lean#L384-L407 (via LTS Wiki)
private theorem orthogonal (W : Finset V) (X Y : (V → Fin r) → ℝ)
    (hx : ∀ c d, (∀ v ∈ W, c v = d v) → X c = X d)
    (hy : ∀ c d, (∀ v ∉ W, c v = d v) → Y c = Y d)
    (zero : ∑ c, Y c = 0) : ∑ c, X c * Y c = 0 := by
  let A := V → Fin r
  let mix := fun (c d : A) v => if v ∈ W then c v else d v
  let F : A × A → A × A := fun u => (mix u.1 u.2, mix u.2 u.1)
  have undo (c d) : mix (mix c d) (mix d c) = c := by
    funext v
    by_cases h : v ∈ W <;> simp [mix,h]
  have inv : Function.Involutive F := fun u => Prod.ext (undo u.1 u.2) (undo u.2 u.1)
  have t := Fintype.sum_equiv (Equiv.ofBijective F inv.bijective)
    (fun u => X u.1 * Y u.2) (fun u => X u.1 * Y u.1) (by
      rintro ⟨c,d⟩
      change X c * Y d = X (mix c d) * Y (mix c d)
      rw [hx c (mix c d) (fun v hv => (if_pos hv).symm),
          hy d (mix c d) (fun v hv => (if_neg hv).symm)])
  unfold A at t
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at t
  simp only [← mul_sum,zero,mul_zero,sum_const_zero,sum_const,card_univ,nsmul_eq_mul] at t
  have pos : (0:ℝ) < Fintype.card (V → Fin r) := by positivity
  apply (mul_eq_zero.mp (show (Fintype.card (V → Fin r) : ℝ) * (∑ c, X c * Y c) = 0 from ?_)).resolve_left pos.ne'
  rw [mul_sum,t]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/reductions/opg-simultaneous-partition-of-hypergraphs.R2.H2.R1.lean#L410-L459 (via LTS Wiki)
private theorem variance (H : Finset (Finset V)) (h : ∀ e ∈ H, e.card = r)
    (U : Finset V) (t : ℝ) (ht : 0 ≤ t)
    (low : ∀ v ∉ U, (#{e ∈ H | v ∈ e} : ℝ) ≤ t)
    (X : Finset V → (V → Fin r) → ℝ)
    (loc : ∀ e ∈ H, ∀ c b, (∀ v ∈ e \ U, c v = b v) → X e c = X e b)
    (cent : ∀ e ∈ H, ∑ c, X e c = 0) (bd : ∀ e c, |X e c| ≤ 1) :
    (∑ c, (∑ e ∈ H, X e c)^2) ≤ (Fintype.card (V → Fin r) : ℝ) * (H.card * (r*t)) := by
  let A := V → Fin r
  let D := (Fintype.card A : ℝ)
  have nn : 0 ≤ D := by unfold D; positivity
  have step (e) (he : e ∈ H) (f) (hf : f ∈ H) :
      ∑ c, X e c * X f c ≤ D * ∑ v ∈ e \ U, (if v ∈ f then (1:ℝ) else 0) := by
    by_cases hv : ∃ v ∈ e \ U, v ∈ f
    · obtain ⟨v,hv,hw⟩ := hv
      calc
        _ ≤ ∑ _c : A, (1:ℝ) := by
          apply sum_le_sum
          intro c _
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact (mul_le_mul (bd e c) (bd f c) (abs_nonneg _) zero_le_one).trans (by norm_num)
        _ = D * 1 := by simp [D]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ nn
          simpa only [if_pos hw] using single_le_sum (f := fun w => if w ∈ f then (1:ℝ) else 0)
            (s := e \ U) (fun _ _ => by split <;> norm_num) hv
    · have hy : ∀ c b, (∀ v ∉ e \ U, c v = b v) → X f c = X f b := by
        intro c b eq
        apply loc f hf
        exact fun v h => eq v fun k => hv ⟨v,k,(mem_sdiff.mp h).1⟩
      rw [orthogonal (e \ U) (X e) (X f) (loc e he) hy (cent f hf)]
      exact mul_nonneg nn (sum_nonneg fun _ _ => by split <;> norm_num)
  simp_rw [sq,sum_mul_sum]
  rw [sum_comm, ← nsmul_eq_mul H.card, ← sum_const, mul_sum]
  apply sum_le_sum
  intro e he
  rw [sum_comm]
  refine (sum_le_sum (step e he)).trans ?_
  rw [← mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ nn
  calc
    _ ≤ ∑ _ ∈ e \ U, t := by
      apply sum_le_sum
      intro v hv
      rw [sum_boole]
      exact low v (mem_sdiff.mp hv).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have l : (e \ U).card ≤ r := (card_le_card sdiff_subset).trans (h e he).le
      gcongr

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/reductions/opg-simultaneous-partition-of-hypergraphs.R2.H2.R1.lean#L461-L499 (via LTS Wiki)
private theorem average (e : Finset V) (he : e.card = r) :
    (∑ c : V → Fin r, if (∀ j, ∃ v ∈ e, c v = j) then (1:ℝ) else 0) =
      (Fintype.card (V → Fin r) : ℝ) * ((r.factorial : ℝ) / (r : ℝ)^r) := by
  let a := Fintype.equivFinOfCardEq (α := ↥e) (by simpa using he)
  let Y := {v : V // v ∉ e} → Fin r
  let E : (V → Fin r) ≃ (Fin r → Fin r) × Y :=
    (Equiv.piEquivPiSubtypeProd (fun x => x ∈ e) (fun _ => Fin r)).trans
      (Equiv.prodCongr (Equiv.arrowCongr a (Equiv.refl _)) (Equiv.refl _))
  have ok (c : V → Fin r) :
      (∀ j, ∃ v ∈ e, c v = j) ↔ Function.Bijective (E c).1 := by
    rw [← Finite.surjective_iff_bijective]
    constructor
    · intro h j
      obtain ⟨v,hv,eq⟩ := h j
      refine ⟨a ⟨v,hv⟩,?_⟩
      change c (a.symm (a ⟨v,hv⟩)).val = j
      rwa [a.symm_apply_apply]
    · intro h j
      obtain ⟨t,ht⟩ := h j
      exact ⟨_,(a.symm t).property,ht⟩
  let B := {f : Fin r → Fin r // Function.Bijective f}
  let D : B ≃ Equiv.Perm (Fin r) := {
    toFun := fun f => Equiv.ofBijective f.val f.property
    invFun := fun f => ⟨f,f.bijective⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => Equiv.ext (fun _ => rfl) }
  have n : #{f : Fin r → Fin r | Function.Bijective f} = r.factorial := by
    rw [← Fintype.card_subtype]
    simpa only [Fintype.card_perm, Fintype.card_fin] using Fintype.card_congr D
  have sm := Fintype.sum_equiv E
    (fun c => if (∀ j, ∃ v ∈ e, c v = j) then (1:ℝ) else 0)
    (fun t => if Function.Bijective t.1 then (1:ℝ) else 0)
    (fun c => by simp only [ok c])
  rw [sm,Fintype.sum_prod_type, Fintype.card_congr E,Fintype.card_prod,sum_comm]
  simp only [sum_const,card_univ,nsmul_eq_mul,sum_boole,n,
    Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
  have hr := NeZero.ne r
  have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast hr
  field_simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/reductions/opg-simultaneous-partition-of-hypergraphs.R2.H2.R1.lean#L574-L596 (via LTS Wiki)
private theorem recover_mean (e U : Finset V) (he : e.card = r)
    (mix : (V → Fin r) → (V → Fin r) → V → Fin r)
    (hm : ∀ a d v, mix a d v = if v ∈ U then a v else d v) :
    let D := (Fintype.card (V → Fin r) : ℝ)
    ∑ a, (∑ d, if ∀ j, ∃ v ∈ e, mix a d v = j then (1:ℝ) else 0) / D =
      D * ((r.factorial:ℝ) / (r:ℝ)^r) := by
  intro D
  let A := V → Fin r
  let P := fun c : A => if ∀ j, ∃ v ∈ e, c v = j then (1:ℝ) else 0
  let F := fun u : A × A => (mix u.1 u.2,mix u.2 u.1)
  have undo (a b) : mix (mix a b) (mix b a) = a := by
    funext v
    by_cases hv : v ∈ U <;> simp [hm,hv]
  have inv : Function.Involutive F := fun u => Prod.ext (undo u.1 u.2) (undo u.2 u.1)
  have t := Fintype.sum_equiv (Equiv.ofBijective F inv.bijective)
    (fun u => P (mix u.1 u.2)) (fun u => P u.1) (fun _ => rfl)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at t
  change (∑ a : A, ∑ d : A, P (mix a d)) = ∑ a : A, ∑ _d : A, P a at t
  have av : ∑ a : A, P a = D * ((r.factorial:ℝ) / (r:ℝ)^r) := average e he
  rw [← sum_div,t]
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum,av]
  have hD : D ≠ 0 := by unfold D; positivity
  exact mul_div_cancel_left₀ _ hD

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/reductions/opg-simultaneous-partition-of-hypergraphs.R2.lean#L108-L118 (via LTS Wiki)
omit [Fintype V] [DecidableEq V] in
private theorem translate (e : Finset V) (c d : V → Fin r) (t : Fin r)
    (h : ∀ v ∈ e, c v = d v + t) :
    (∀ j, ∃ v ∈ e, c v = j) ↔ (∀ j, ∃ v ∈ e, d v = j) := by
  constructor
  · intro hc j
    obtain ⟨v,hv,he⟩ := hc (j+t)
    exact ⟨v,hv,add_right_cancel ((h v hv).symm.trans he)⟩
  · intro hd j
    obtain ⟨v,hv,he⟩ := hd (j-t)
    exact ⟨v,hv,by rw [h v hv,he,sub_add_cancel]⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/reductions/opg-simultaneous-partition-of-hypergraphs.R2.lean#L68-L106 (via LTS Wiki)
private theorem shifted_orthogonal (e f : Finset V) (ne : e.Nonempty) (sm : (e ∩ f).card ≤ 1)
    (X Y : (V → Fin r) → ℝ)
    (hx : ∀ c d, (∀ v ∈ e, c v = d v) → X c = X d)
    (hy : ∀ c d t, (∀ v ∈ f, c v = d v + t) → Y c = Y d)
    (zero : ∑ c, Y c = 0) : ∑ c, X c * Y c = 0 := by
  obtain ⟨a,ha,only⟩ : ∃ a ∈ e, ∀ b ∈ e ∩ f, b = a := by
    by_cases h : (e ∩ f).Nonempty
    · obtain ⟨a,ha⟩ := h
      exact ⟨a,(mem_inter.mp ha).1,fun b hb => card_le_one.mp sm _ hb _ ha⟩
    · obtain ⟨a,ha⟩ := ne
      exact ⟨a,ha,fun b hb => (h ⟨b,hb⟩).elim⟩
  let mix := fun (c d : V → Fin r) v => if v ∈ e then c v else d v + (c a - d a)
  have keep (c d) (v) (hv : v ∈ e) : mix c d v = c v := if_pos hv
  have undo (c d) : mix (mix c d) (mix d c) = c := by
    funext v
    unfold mix
    by_cases h : v ∈ e
    · simp [h]
    · simp only [if_neg h,if_pos ha]; abel
  let A := V → Fin r
  let F : A × A → A × A := fun u => (mix u.1 u.2,mix u.2 u.1)
  have inv : Function.Involutive F := fun u => Prod.ext (undo u.1 u.2) (undo u.2 u.1)
  have t := Fintype.sum_equiv (Equiv.ofBijective F inv.bijective)
    (fun u => X u.1 * Y u.2) (fun u => X u.1 * Y u.1) (by
      rintro ⟨c,d⟩
      change X c * Y d = X (mix c d) * Y (mix c d)
      rw [hx _ _ (keep c d),hy (mix c d) d (c a - d a)]
      intro v hv
      by_cases h : v ∈ e
      · obtain rfl : v = a := only v (mem_inter.mpr ⟨h,hv⟩)
        simp [mix,ha]
      · simp [mix,h])
  unfold A at t
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at t
  simp only [← mul_sum,zero,mul_zero,sum_const_zero,sum_const,card_univ,nsmul_eq_mul] at t
  have pos : (0:ℝ) < Fintype.card (V → Fin r) := by positivity
  apply (mul_eq_zero.mp (show (Fintype.card (V → Fin r) : ℝ) * (∑ c, X c * Y c) = 0 from ?_)).resolve_left pos.ne'
  rw [mul_sum,t]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/reductions/opg-simultaneous-partition-of-hypergraphs.R2.lean#L178-L185 (via LTS Wiki)
private theorem saving :
    (fun m : ℕ => (m:ℝ) ^ (3/4:ℝ)) =o[atTop] (fun m : ℕ => (m:ℝ)) := by
  apply (isLittleO_iff_tendsto (fun m h => by rw [h, Real.zero_rpow (by norm_num)])).mpr
  refine ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  change (m:ℝ) ^ (-(1/4:ℝ)) = _
  rw [show -(1/4:ℝ) = 3/4 - 1 by norm_num,Real.rpow_sub (by positivity),Real.rpow_one]

/- Covariance for conditional averages is supported on pairs of vertices
inside U. Count ordered pairs, charging at most the codegree bound per pair. -/
set_option maxHeartbeats 1100000 in
private theorem trace_variance (K : Finset (Finset V)) (k : ∀ e ∈ K, e.card = r)
    (U : Finset V)
    (low : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → (#{e ∈ K | x ∈ e ∧ y ∈ e} : ℝ) ≤ Real.sqrt K.card)
    (X : Finset V → (V → Fin r) → ℝ)
    (shift : ∀ e c d t, (∀ v ∈ e ∩ U, c v = d v + t) → X e c = X e d)
    (cent : ∀ e ∈ K, ∑ c, X e c = 0) (bd : ∀ e c, |X e c| ≤ 1) :
    (∑ c, (∑ e ∈ K, X e c)^2) ≤ (Fintype.card (V → Fin r) : ℝ) *
      (K.card * ((r:ℝ)^2 * Real.sqrt K.card)) := by
  let A := V → Fin r
  let D := (Fintype.card A : ℝ)
  have nn : 0 ≤ D := by unfold D; positivity
  let J := fun (x y : V) (f : Finset V) =>
    if x ∈ U ∧ y ∈ U ∧ x ≠ y then (if x ∈ f ∧ y ∈ f then (1:ℝ) else 0) else 0
  have jn (x y f) : 0 ≤ J x y f := by unfold J; split_ifs <;> norm_num
  have total (x y : V) : ∑ f ∈ K, J x y f ≤ Real.sqrt K.card := by
    by_cases a : x ∈ U ∧ y ∈ U ∧ x ≠ y
    · simp only [J, if_pos a, sum_boole]
      exact low x a.1 y a.2.1 a.2.2
    · simp only [J, if_neg a, sum_const_zero]
      positivity
  have pair (e) (he : e ∈ K) (f) (hf : f ∈ K) :
      ∑ c, X e c * X f c ≤ D * (∑ x ∈ e, ∑ y ∈ e, J x y f) := by
    by_cases hs : (e ∩ (f ∩ U)).card ≤ 1
    · have ne : e.Nonempty := card_pos.mp ((k e he).symm ▸ NeZero.pos r)
      have loc : ∀ c d, (∀ v ∈ e, c v = d v) → X e c = X e d := by
        intro c d h
        exact shift e c d 0 (fun v hv => by rw [h v (mem_inter.mp hv).1,add_zero])
      rw [shifted_orthogonal e (f ∩ U) ne hs (X e) (X f) loc (shift f) (cent f hf)]
      exact mul_nonneg nn (sum_nonneg fun _ _ => sum_nonneg fun _ _ => jn _ _ _)
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (lt_of_not_ge hs)
    obtain ⟨xe,xf,xu⟩ := (show x ∈ e ∧ x ∈ f ∧ x ∈ U by simpa only [mem_inter] using hx)
    obtain ⟨ye,yf,yu⟩ := (show y ∈ e ∧ y ∈ f ∧ y ∈ U by simpa only [mem_inter] using hy)
    calc
      _ ≤ ∑ _c : A, (1:ℝ) := by
        apply sum_le_sum
        intro c _
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact (mul_le_mul (bd e c) (bd f c) (abs_nonneg _) zero_le_one).trans (by norm_num)
      _ = D * (J x y f) := by simp [D,J,xu,yu,hxy,xf,yf]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ nn
        exact (single_le_sum (f := fun v => J x v f) (fun _ _ => jn _ _ _) ye).trans
          (single_le_sum (f := fun u => ∑ v ∈ e, J u v f)
            (fun _ _ => sum_nonneg fun _ _ => jn _ _ _) xe)
  simp_rw [sq, sum_mul_sum]
  rw [sum_comm, ← nsmul_eq_mul K.card, ← sum_const, mul_sum]
  apply sum_le_sum
  intro e he
  rw [sum_comm]
  refine (sum_le_sum (pair e he)).trans ?_
  rw [← mul_sum, sum_comm]
  apply mul_le_mul_of_nonneg_left _ nn
  calc
    _ ≤ ∑ _x ∈ e, ∑ _y ∈ e, Real.sqrt K.card := by
      apply sum_le_sum
      intro x _
      rw [sum_comm]
      exact sum_le_sum (fun y _ => total x y)
    _ = _ := by simp only [sum_const, nsmul_eq_mul, k e he, mul_assoc]


/- First selection. A partial colouring keeps H at its mean and K near
its mean. The outside vertices are still independent and uniform. -/
set_option maxHeartbeats 1300000 in
private theorem freeze_mean (hr : 2 ≤ r)
    (U : Finset V) (H K : Finset (Finset V))
    (h : ∀ e ∈ H, e.card = r) (k : ∀ e ∈ K, e.card = r)
    (z : ℝ) (hz : 0 ≤ z)
    (low : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → (#{e ∈ K | x ∈ e ∧ y ∈ e} : ℝ) ≤ Real.sqrt K.card)
    (kSq : (K.card : ℝ) * ((r:ℝ)^2 * Real.sqrt K.card) ≤ z^2)
    (mix : (V → Fin r) → (V → Fin r) → V → Fin r)
    (hm : ∀ a d v, mix a d v = if v ∈ U then a v else d v) :
    let p := (r.factorial:ℝ) / (r:ℝ)^r
    let C := Real.sqrt (8*(16*(r:ℝ))^r)
    let D := (Fintype.card (V → Fin r) : ℝ)
    let μ := fun (e : Finset V) a =>
      (∑ d, if ∀ j, ∃ v ∈ e, mix a d v = j then (1:ℝ) else 0) / D
    ∃ a : V → Fin r,
      p * H.card ≤ ∑ e ∈ H, μ e a ∧ p * K.card - C*z ≤ ∑ e ∈ K, μ e a := by
  intro p C D μ
  have hd : 0 < D := by unfold D; positivity
  let X := fun e a => μ e a - p
  have cent (e : Finset V) (he : e.card = r) : ∑ a, X e a = 0 := by
    have avg : ∑ a, μ e a = D * p := recover_mean e U he mix hm
    simp only [X, sum_sub_distrib, avg, sum_const, card_univ, nsmul_eq_mul]
    exact sub_self _
  have shift (e : Finset V) (c b : V → Fin r) (t : Fin r)
      (eq : ∀ v ∈ e ∩ U, c v = b v + t) : X e c = X e b := by
    unfold X μ
    congr 2
    let E : Equiv.Perm (V → Fin r) := Equiv.addRight (fun _ => t)
    symm
    apply Fintype.sum_equiv E
    intro d
    have a (v) (hv : v ∈ e) : mix c (E d) v = mix b d v + t := by
      rw [hm,hm]
      by_cases hv' : v ∈ U
      · rw [if_pos hv',if_pos hv',eq v (mem_inter.mpr ⟨hv,hv'⟩)]
      · rw [if_neg hv',if_neg hv']; rfl
    simp only [translate e _ _ t a]
  have bd (e a) : |X e a| ≤ 1 := by
    have ml : 0 ≤ μ e a := div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) hd.le
    have mu : μ e a ≤ 1 := by
      apply (div_le_one hd).mpr
      refine le_trans (b := ∑ _d : V → Fin r, (1:ℝ)) ?_ (by simp [D])
      exact sum_le_sum fun _ _ => by split <;> norm_num
    have pl : 0 ≤ p := by unfold p; positivity
    have pu : p ≤ 1 := by
      have hr' : 0 < (r:ℝ) := by exact_mod_cast NeZero.pos r
      apply (div_le_one (by positivity : 0 < (r:ℝ)^r)).mpr
      exact_mod_cast Nat.factorial_le_pow r
    unfold X
    rw [abs_le]
    constructor <;> linarith
  let B := univ.filter fun a => 0 ≤ ∑ e ∈ H, X e a
  have mass : D ≤ B.card * C^2 := by
    dsimp only [C]
    rw [Real.sq_sqrt (by positivity)]
    refine local_mass hr H h X ?_ (fun e he => cent e (h e he))
    intro e _ c b eq
    exact shift e c b 0 (fun v hv => by rw [eq v (mem_inter.mp hv).1, add_zero])
  have v := trace_variance K k U low X shift (fun e he => cent e (k e he)) bd
  obtain ⟨a,ha,ga⟩ := select_near (fun a => ∑ e ∈ K, X e a) B 0 z C hz
    (Real.sqrt_nonneg _) mass (by
      simp only [sub_zero]
      exact v.trans (mul_le_mul_of_nonneg_left kSq hd.le))
  have good := (mem_filter.mp ha).2
  simp only [X,sum_sub_distrib,sum_const,nsmul_eq_mul] at good ga
  exact ⟨a, by linarith, by linarith⟩


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/reductions/opg-simultaneous-partition-of-hypergraphs.R2.H2.R1.lean#L676-L739 (via LTS Wiki)
private theorem complete (hr : 2 ≤ r)
    (U : Finset V) (H K : Finset (Finset V))
    (h : ∀ e ∈ H, e.card = r) (k : ∀ e ∈ K, e.card = r)
    (t s z : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) (hsq : H.card * (r*t) ≤ s^2)
    (low : ∀ v ∉ U, (#{e ∈ H | v ∈ e} : ℝ) ≤ t)
    (lowK : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → (#{e ∈ K | x ∈ e ∧ y ∈ e} : ℝ) ≤ Real.sqrt K.card)
    (kSq : (K.card : ℝ) * ((r:ℝ)^2 * Real.sqrt K.card) ≤ z^2) (hz : 0 ≤ z) :
    let p := (r.factorial:ℝ) / (r:ℝ)^r
    let C := Real.sqrt (8*(16*(r:ℝ))^r)
    ∃ c : V → Fin r,
      p * H.card - C*s ≤ numMeetingAll c H ∧
      p * K.card - C*z ≤ numMeetingAll c K := by
  intro p C
  let mix := fun (a d : V → Fin r) (v : V) => if v ∈ U then a v else d v
  obtain ⟨a,ah,ak⟩ := freeze_mean hr U H K h k z hz lowK kSq mix (fun _ _ _ => rfl)
  let D := (Fintype.card (V → Fin r) : ℝ)
  have hd : 0 < D := by unfold D; positivity
  let I := fun (e : Finset V) d => if ∀ j, ∃ v ∈ e, mix a d v = j then (1:ℝ) else 0
  let μ := fun e => (∑ d, I e d) / D
  let X := fun e d => I e d - μ e
  have bd (e d) : |X e d| ≤ 1 := by
    have il (e d) : 0 ≤ I e d := by unfold I; split <;> norm_num
    have iu (e d) : I e d ≤ 1 := by unfold I; split <;> norm_num
    have hl : 0 ≤ μ e := div_nonneg (sum_nonneg fun _ _ => il _ _) hd.le
    have hu : μ e ≤ 1 := by
      apply (div_le_one hd).mpr
      exact (sum_le_sum (s := univ) fun d _ => iu e d).trans (by simp [D])
    rw [abs_le]
    unfold X
    constructor <;> linarith [il e d,iu e d]
  have cent (e) : ∑ d, X e d = 0 := by
    simp only [X,μ,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    exact sub_eq_zero.mpr (mul_div_cancel₀ _ hd.ne').symm
  have loc (e : Finset V) (c b : V → Fin r) (eq : ∀ v ∈ e \ U, c v = b v) :
      X e c = X e b := by
    have eq' (v) (hv : v ∈ e) : mix a c v = mix a b v := by
      by_cases h : v ∈ U
      · simp [mix,h]
      · simp [mix,h,eq v (mem_sdiff.mpr ⟨hv,h⟩)]
    have iso : (∀ j, ∃ v ∈ e, mix a c v = j) ↔ (∀ j, ∃ v ∈ e, mix a b v = j) := by
      constructor
      · intro h j
        obtain ⟨v,hv,hj⟩ := h j
        exact ⟨v,hv,(eq' v hv).symm.trans hj⟩
      · intro h j
        obtain ⟨v,hv,hj⟩ := h j
        exact ⟨v,hv,(eq' v hv).trans hj⟩
    simp only [X,I,iso]
  let B := univ.filter fun d => 0 ≤ ∑ e ∈ K, X e d
  have mass : D ≤ B.card * C^2 := by
    dsimp only [C]
    rw [Real.sq_sqrt (by positivity)]
    exact local_mass hr K k X (fun e _ c b eq => loc e c b (fun v hv => eq v (mem_sdiff.mp hv).1))
      (fun e _ => cent e)
  have v := variance H h U t ht low X (fun e _ => loc e) (fun e _ => cent e) bd
  obtain ⟨d,hdB,gd⟩ := select_near (fun d => ∑ e ∈ H, X e d) B 0 s C hs
    (Real.sqrt_nonneg _) mass (by
      simp only [sub_zero]
      exact v.trans (mul_le_mul_of_nonneg_left hsq hd.le))
  have kd := (mem_filter.mp hdB).2
  have eq (S) : ∑ e ∈ S, X e d = (numMeetingAll (mix a d) S : ℝ) - ∑ e ∈ S, μ e := by
    simp only [X,I,sum_sub_distrib,sum_boole,numMeetingAll]
  change p * H.card ≤ ∑ e ∈ H, μ e at ah
  change p * K.card - C*z ≤ ∑ e ∈ K, μ e at ak
  rw [eq] at gd kd
  exact ⟨mix a d, by linarith, by linarith⟩

private theorem scale_sq (m r : ℕ) :
    (m:ℝ) * ((r:ℝ)^2 * Real.sqrt m) = ((r:ℝ) * (m:ℝ)^(3/4:ℝ))^2 := by
  have hn : (0:ℝ) ≤ m := by positivity
  have aux : ((m:ℝ) ^ (3/4:ℝ))^2 = (m:ℝ) * Real.sqrt m := by
    rw [← Real.rpow_mul_natCast hn, Real.sqrt_eq_rpow]
    rw [show (3/4:ℝ) * (↑(2:ℕ):ℝ) = 1 + 1/2 by norm_num,
        Real.rpow_add_of_nonneg hn (by norm_num) (by norm_num), Real.rpow_one]
  rw [mul_pow, aux]
  ring

/-- Unconditional estimate. No comparison of the two sizes and no
assumption on the number of edges wholly contained in the frozen set. -/
theorem separated_pair (hr : 2 ≤ r) (H K : Finset (Finset V))
    (h : ∀ e ∈ H, e.card = r) (k : ∀ e ∈ K, e.card = r)
    (sep : ¬ ∃ x y : V, x ≠ y ∧
      Real.sqrt H.card < (#{e ∈ H | x ∈ e} : ℝ) ∧
      Real.sqrt H.card < (#{e ∈ H | y ∈ e} : ℝ) ∧
      Real.sqrt K.card < (#{e ∈ K | x ∈ e ∧ y ∈ e} : ℝ)) :
    let L := Real.sqrt (8*(16*(r:ℝ))^r) * r
    ∃ c : V → Fin r,
      (r.factorial : ℝ) * H.card / (r : ℝ)^r - L * (H.card:ℝ)^(3/4:ℝ) ≤ numMeetingAll c H ∧
      (r.factorial : ℝ) * K.card / (r : ℝ)^r - L * (K.card:ℝ)^(3/4:ℝ) ≤ numMeetingAll c K := by
  intro L
  let U := univ.filter fun x : V => Real.sqrt H.card < (#{e ∈ H | x ∈ e} : ℝ)
  have low (x) (hx : x ∉ U) : (#{e ∈ H | x ∈ e} : ℝ) ≤ Real.sqrt H.card :=
    le_of_not_gt fun a => hx (mem_filter.mpr ⟨mem_univ x,a⟩)
  have pair (x) (hx : x ∈ U) (y) (hy : y ∈ U) (hne : x ≠ y) :
      (#{e ∈ K | x ∈ e ∧ y ∈ e} : ℝ) ≤ Real.sqrt K.card :=
    le_of_not_gt fun a => sep ⟨x,y,hne,(mem_filter.mp hx).2,(mem_filter.mp hy).2,a⟩
  have rs : (r:ℝ) ≤ (r:ℝ)^2 := by
    have h2 : (2:ℝ) ≤ r := by exact_mod_cast hr
    nlinarith
  have sqH : (H.card:ℝ) * (r * Real.sqrt H.card) ≤ ((r:ℝ) * (H.card:ℝ)^(3/4:ℝ))^2 := by
    rw [← scale_sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right rs (Real.sqrt_nonneg _)) (by positivity)
  obtain ⟨c,hc,kc⟩ := complete hr U H K h k (Real.sqrt H.card)
    ((r:ℝ) * (H.card:ℝ)^(3/4:ℝ)) ((r:ℝ) * (K.card:ℝ)^(3/4:ℝ))
    (Real.sqrt_nonneg _) (by positivity) sqH low pair (scale_sq K.card r).le (by positivity)
  refine ⟨c,?_,?_⟩
  · unfold L
    rw [mul_assoc (Real.sqrt _), mul_div_right_comm]
    exact hc
  · unfold L
    rw [mul_assoc (Real.sqrt _), mul_div_right_comm]
    exact kc


end

theorem main : H1 → H2 → OMA.R_opg_simultaneous_partition_of_hypergraphs_R2.H2 := by
  intro common distinct r hr
  let : NeZero r := ⟨by omega⟩
  obtain ⟨f,hf,F⟩ := common r hr
  obtain ⟨g,hg,G⟩ := distinct r hr
  let L := Real.sqrt (8*(16*(r:ℝ))^r) * r
  let err := fun m : ℕ => |f m| + |g m| + L * (m:ℝ)^(3/4:ℝ)
  have fa : (fun m => |f m|) =o[atTop] (fun m : ℕ => (m:ℝ)) := by
    simpa only [Real.norm_eq_abs] using hf.norm_left
  have ga : (fun m => |g m|) =o[atTop] (fun m : ℕ => (m:ℝ)) := by
    simpa only [Real.norm_eq_abs] using hg.norm_left
  have fe (m) : f m ≤ err m := (le_abs_self _).trans
    ((le_add_of_nonneg_right (abs_nonneg (g m))).trans (le_add_of_nonneg_right (by unfold L; positivity)))
  have ge (m) : g m ≤ err m := (le_abs_self _).trans
    ((le_add_of_nonneg_left (abs_nonneg (f m))).trans (le_add_of_nonneg_right (by unfold L; positivity)))
  have le (m : ℕ) : L * (m:ℝ) ^ (3/4:ℝ) ≤ err m :=
    le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))
  refine ⟨err,(fa.add ga).add (saving.const_mul_left L),?_⟩
  intro V _ _ H K h k a b
  let pair := fun (S : Finset (Finset V)) (x y : V) =>
    Real.sqrt S.card < (#{e ∈ S | x ∈ e ∧ y ∈ e} : ℝ)
  let hot := fun (S : Finset (Finset V)) (x : V) =>
    Real.sqrt S.card < (#{e ∈ S | x ∈ e} : ℝ)
  by_cases c0 : ∃ x y, x ≠ y ∧ pair H x y ∧ pair K x y
  · obtain ⟨c,p,q⟩ := F V H K h k a b c0
    exact ⟨c,(sub_le_sub_left (fe _) _).trans p,(sub_le_sub_left (fe _) _).trans q⟩
  by_cases c1 : ∃ x y, x ≠ y ∧ hot H x ∧ hot H y ∧ pair K x y
  · by_cases c2 : ∃ x y, x ≠ y ∧ hot K x ∧ hot K y ∧ pair H x y
    · obtain ⟨c,p,q⟩ := G V H K h k a b c0 c1 c2
      exact ⟨c,(sub_le_sub_left (ge _) _).trans p,(sub_le_sub_left (ge _) _).trans q⟩
    · obtain ⟨c,q,p⟩ := separated_pair hr K H k h c2
      exact ⟨c,(sub_le_sub_left (le _) _).trans p,(sub_le_sub_left (le _) _).trans q⟩
  · obtain ⟨c,p,q⟩ := separated_pair hr H K h k c1
    exact ⟨c,(sub_le_sub_left (le _) _).trans p,(sub_le_sub_left (le _) _).trans q⟩


end OMA.R_opg_simultaneous_partition_of_hypergraphs_R2_H2_R2
