import OMAReductions.R_e_coloring_sqrt_delta_R1
import Mathlib

-- Credit: @Qwert-ly
-- Following the degree reduction method of Fuchs and Kuhn, arXiv:2610.16575,
-- Theorem 1.1. We use the extra exponent for finite separating tables.

section
open Classical Function Finset OMA.S_e_coloring_sqrt_delta
noncomputable section
namespace LocalLists

/-! Finite tables. The certificate determines which entries can be
overwritten from the entries outside the overwritten region. -/

theorem overwrite {X A I J : Type} [Fintype X] [Fintype A] [Nonempty A]
    [Fintype I] [Fintype J]
    (bad : (X → A) → I → Prop)
    (pos : I → (X → A) → J → X) (val : I → (X → A) → J → A)
    (small : Fintype.card I < Fintype.card A ^ Fintype.card J)
    (inj : ∀ f i, bad f i → Injective (pos i f))
    (forced : ∀ f i, bad f i → ∀ j, f (pos i f j) = val i f j)
    (stable : ∀ f i, bad f i → ∀ g, (∀ x, (¬ ∃ j, pos i f j = x) → g x = f x) →
      pos i g = pos i f ∧ val i g = val i f) :
    ∃ f, ∀ i, ¬bad f i := by
  by_contra! no
  choose cert hc using no
  let pack (p : (X → A) × (J → A)) :=
    (cert p.1, extend (pos (cert p.1) p.1) p.2 p.1)
  have pinj : Injective pack := by
    rintro ⟨f,u⟩ ⟨g,v⟩ e
    change (cert f, extend (pos (cert f) f) u f) =
      (cert g, extend (pos (cert g) g) v g) at e
    obtain ⟨ei,ee⟩ := Prod.mk.inj e
    have hg := hc g
    rw [← ei] at hg ee
    have hf := hc f
    obtain ⟨pf,vf⟩ := stable f _ hf (extend (pos (cert f) f) u f)
      (fun x hx => extend_apply' _ _ _ hx)
    obtain ⟨pg,vg⟩ := stable g _ hg (extend (pos (cert f) g) v g)
      (fun x hx => extend_apply' _ _ _ hx)
    rw [ee,pg] at pf
    rw [ee,vg] at vf
    rw [pf] at ee
    have fg : f = g := by
      funext x
      by_cases h : ∃ j, pos (cert f) f j = x
      · obtain ⟨j,rfl⟩ := h
        rw [forced f _ hf, ← vf, ← forced g _ hg, pf]
      · have hxe := congrFun ee x
        rw [extend_apply' u f x h,extend_apply' v g x h] at hxe
        exact hxe
    refine Prod.ext fg ?_
    funext j
    simpa only [(inj f _ hf).extend_apply] using congrFun ee (pos (cert f) f j)
  have h := Fintype.card_le_of_injective pack pinj
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun (α := J), mul_comm] at h
  exact (not_lt.mpr h) (Nat.mul_lt_mul_of_pos_right small Fintype.card_pos)

lemma takeK {X : Type} (s : Finset X) {k : ℕ} (h : k ≤ s.card) :
    ∃ v : Fin k → X, Injective v ∧ ∀ i, v i ∈ s := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin k) (β := ↥s) (by simpa using h)
  exact ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, fun i => (e i).property⟩

def clip (n : ℕ) [NeZero n] (i : ℕ) := Fin.ofNat n i

lemma clip_eq {n : ℕ} [NeZero n] {i : ℕ} (hi : i < n) : (clip n i).val = i := by
  simp [clip, Fin.ofNat, Nat.mod_eq_of_lt hi]

def Hits (T : ℕ) (p : ℕ → Prop) [DecidablePred p] : ℕ := ((range T).filter p).card

theorem words (M T G h : ℕ) [NeZero G] [NeZero T]
    (sz : M * (M + G) * T^h < G^h) :
    ∃ w : Fin M → ℕ → Fin G,
      (∀ x y, x ≠ y → Hits T (fun s => w x s = w y s) < h) ∧
      (∀ x z, Hits T (fun s => w x s = z) < h) := by
  let I := Fin M × (Fin M ⊕ Fin G) × (Fin h → Fin T)
  let p (i : I) (_ : Fin M × Fin T → Fin G) (j : Fin h) := (i.1,i.2.2 j)
  let v (i : I) (f : Fin M × Fin T → Fin G) (j : Fin h) :=
    Sum.elim (fun y => f (y,i.2.2 j)) id i.2.1
  let bad (f : Fin M × Fin T → Fin G) (i : I) :=
    Injective i.2.2 ∧ (∀ y, i.2.1 = Sum.inl y → i.1 ≠ y) ∧
      ∀ j, f (p i f j) = v i f j
  obtain ⟨f,hf⟩ := overwrite bad p v (by simpa [I, mul_assoc] using sz)
    (fun _ _ b _ _ e => b.1 (congrArg Prod.snd e)) (fun _ _ b => b.2.2) (by
      intro f i b g hg
      refine ⟨rfl, ?_⟩
      funext j
      unfold v
      cases e : i.2.1 with
      | inr => rfl
      | inl y =>
        apply hg
        rintro ⟨k,he⟩
        exact b.2.1 y e (congrArg Prod.fst he))
  let w (x : Fin M) (s : ℕ) := f (x,clip T s)
  have aux (x : Fin M) (y : Fin M ⊕ Fin G)
      (hy : ∀ a, y = Sum.inl a → x ≠ a) :
      Hits T (fun s => w x s = Sum.elim (fun a => w a s) id y) < h := by
    by_contra! hh
    obtain ⟨a,ha,hm⟩ := takeK _ (show h ≤ ((range T).filter
      (fun s => w x s = Sum.elim (fun b => w b s) id y)).card from hh)
    have he j := clip_eq (mem_range.mp (mem_filter.mp (hm j)).1)
    apply hf (x,y,fun j => clip T (a j))
    refine ⟨?_,hy,fun j => (mem_filter.mp (hm j)).2⟩
    intro j k e
    apply ha
    exact (he j).symm.trans ((congrArg Fin.val e).trans (he k))
  exact ⟨w,fun x y hxy => aux x (.inl y) (by simp [hxy]),
    fun x z => aux x (.inr z) (by simp)⟩

abbrev Bins (M A : ℕ) := Fin M → ℕ → ℕ → Fin A

def Safe {M A : ℕ} (f : Bins M A) (b : ℕ) (x : Fin M)
    (t : ℕ) (L : Finset ℕ) (z : Fin A) : Prop :=
  ∀ U : Finset (Fin M × Fin A), U.card ≤ b → (∀ p ∈ U, x ≠ p.1) →
    ∃ c ∈ L, f x t c = z ∧ ∀ p ∈ U, f p.1 t c ≠ p.2

def Covers {M A : ℕ} (f : Bins M A) (H b C k : ℕ) : Prop :=
  ∀ x (L : Finset ℕ), (∀ c ∈ L, c < C) → k ≤ L.card →
    ∃ t < H, ∃ z, Safe f b x t L z


theorem bins (M H A b C k : ℕ) [NeZero H] [NeZero A] [NeZero C]
    (sz : M * (C^k * ((M*A)^(H*A*b) * b^(H*k))) < A^(H*k)) :
    ∃ f : Bins M A, Covers f H b C k := by
  let J := Fin H × Fin k
  let X := Fin M × Fin H × Fin C
  let I := Fin M × (Fin k → Fin C) ×
    (Fin H × Fin A × Fin b → Fin M × Fin A) × (J → Fin b)
  let r (i : I) (j : J) : X := (i.1,j.1,i.2.1 j.2)
  let tag (i : I) (f : X → Fin A) (j : J) :=
    i.2.2.1 (j.1,f (r i j),i.2.2.2 j)
  let p (i : I) (f : X → Fin A) (j : J) : X :=
    ((tag i f j).1,j.1,i.2.1 j.2)
  let v (i : I) (f : X → Fin A) (j : J) := (tag i f j).2
  let bad (f : X → Fin A) (i : I) := Injective i.2.1 ∧
    (∀ j, i.1 ≠ (tag i f j).1) ∧ ∀ j, f (p i f j) = v i f j
  obtain ⟨f,hf⟩ := overwrite bad p v (by simpa [I,J,mul_assoc] using sz)
    (by
      intro f i hi j l e
      exact Prod.ext (congrArg (fun z : X => z.2.1) e)
        (hi.1 (congrArg (fun z : X => z.2.2) e)))
    (fun _ _ hi => hi.2.2) (by
      intro f i hi g hg
      have eq (j : J) : g (r i j) = f (r i j) := by
        apply hg
        rintro ⟨l,he⟩
        exact hi.2.1 l (congrArg Prod.fst he.symm)
      constructor
      · funext j
        simp only [p,tag,eq]
      · funext j
        simp only [v,tag,eq])
  let F : Bins M A := fun x t c => f (x,clip H t,clip C c)
  refine ⟨F, ?_⟩
  intro x L hL hk
  by_contra! fail
  obtain ⟨a,ha,hm⟩ := takeK L hk
  let c (i : Fin k) : Fin C := ⟨a i,hL _ (hm i)⟩
  have aux (t : Fin H) (z : Fin A) :
      ∃ u : Fin b → Fin M × Fin A, ∀ l, F x t (a l) = z →
        ∃ j, x ≠ (u j).1 ∧ F (u j).1 t (a l) = (u j).2 := by
    have hn := fail t.val t.isLt z
    unfold Safe at hn
    push Not at hn
    obtain ⟨U,hu,hx,hc⟩ := hn
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (α := ↥U) (β := Fin b) (by simpa using hu)
    refine ⟨extend e Subtype.val (fun _ => (x,z)), ?_⟩
    intro l hl
    obtain ⟨y,hy,hey⟩ := hc _ (hm l) hl
    refine ⟨e ⟨y,hy⟩, ?_⟩
    rw [e.injective.extend_apply]
    exact ⟨hx y hy,hey⟩
  choose u hu using aux
  have ef (y : Fin M) (t : Fin H) (l : Fin k) :
      F y t (a l) = f (y,t,c l) := by
    have e₁ : clip H t.val = t := Fin.ext (clip_eq t.isLt)
    have e₂ : clip C (a l) = c l := Fin.ext (clip_eq (hL _ (hm l)))
    simp [F,e₁,e₂]
  have ex (j : J) := hu j.1 (f (x,j.1,c j.2)) j.2 (ef x j.1 j.2)
  choose w hw using ex
  let i : I := (x,c,fun a => u a.1 a.2.1 a.2.2,w)
  apply hf i
  refine ⟨fun _ _ e => ha (congrArg Fin.val e), fun j => (hw j).1, ?_⟩
  intro j
  exact (ef _ j.1 j.2).symm.trans (hw j).2

/-! A broadcast view on a family of pointed networks. -/

structure Net (V : Type) where
  N : V → List V
  L : V → Finset ℕ
  idn : V → ℕ
  view : ℕ → V → ℕ
  root : ∀ i j, view 0 i = view 0 j → (idn i,L i) = (idn j,L j)
  step : ∀ t i j, view (t+1) i = view (t+1) j →
    view t i = view t j ∧ (N i).map (view t) = (N j).map (view t)
  sym : ∀ i j, j ∈ N i → i ∈ N j
  sep : ∀ i j, j ∈ N i → idn i ≠ idn j
  slack : ∀ i, (N i).length < (L i).card

namespace Net
variable {V : Type} (g : Net V)

def Local {α : Type} (t : ℕ) (u : V → α) :=
  ∀ ⦃i j⦄, g.view t i = g.view t j → u i = u j

variable {g} {α δ : Type} {u : V → α} {v : V → δ} {t s : ℕ}

lemma Local.up (hu : g.Local t u) (h : t ≤ s) : g.Local s u := by
  induction s,h using Nat.le_induction with
  | base => exact hu
  | succ s _ ih => exact fun i j e => ih (g.step s i j e).1

lemma Local.pair (hu : g.Local t u) (hv : g.Local t v) :
    g.Local t (fun i => (u i,v i)) := fun _ _ e => Prod.ext (hu e) (hv e)

lemma Local.map (hu : g.Local t u) (F : α → δ) :
    g.Local t (fun i => F (u i)) := fun _ _ e => congrArg F (hu e)

lemma Local.near (hu : g.Local t u) :
    g.Local (t+1) (fun i => (g.N i).map u) := by
  intro i j e
  let F := extend (g.view t) u (fun _ => u i)
  have h (k : V) : F (g.view t k) = u k := by
    exact Function.FactorsThrough.extend_apply (f := g.view t) (g := u) (fun _ _ h => hu h) _ _
  simpa only [List.map_map,Function.comp_def,h] using
    congrArg (List.map F) (g.step t i j e).2

def Proper (g : Net V) (u : V → α) := ∀ i j, j ∈ g.N i → u i ≠ u j

lemma hitSum (T : ℕ) (N : List V) (P : ℕ → V → Prop) [∀ s j, Decidable (P s j)] :
    ∑ s ∈ range T, (N.filter fun j => decide (P s j)).length =
      (N.map fun j => Hits T (fun s => P s j)).sum := by
  induction N with
  | nil => simp
  | cons j N ih =>
    rw [List.map_cons,List.sum_cons,← ih,Hits,Finset.card_filter]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    by_cases e : P s j <;> simp [e,add_comm]

lemma sumBound (N : List V) (f : V → ℕ) (h : ℕ) (b : ∀ j ∈ N, f j ≤ h) :
    (N.map f).sum ≤ N.length * h := by
  induction N with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    rw [add_comm]
    exact Nat.add_le_add (ih fun k hk => b k (by simp [hk])) (b j (by simp))

lemma slot (N : List V) (P : ℕ → V → Prop) [∀ s j, Decidable (P s j)] (T h b : ℕ)
    (bound : ∀ j ∈ N, Hits T (fun s => P s j) ≤ h)
    (size : N.length * h < T * (b+1)) :
    ∃ s < T, (N.filter fun j => decide (P s j)).length ≤ b := by
  by_contra! fail
  have h₁ := sumBound N (fun j => Hits T (fun s => P s j)) h bound
  rw [← hitSum T N P] at h₁
  have h₂ := Finset.sum_le_sum (s := range T)
    (f := fun _ => b+1) (g := fun s => (N.filter fun j => decide (P s j)).length)
    (fun s hs => fail s (mem_range.mp hs))
  simp only [sum_const,card_range,smul_eq_mul] at h₂
  exact (not_le.mpr size) (h₂.trans h₁)


lemma reduce {m T a G D m' : ℕ} [NeZero T] [NeZero G]
    (c : V → Fin m) (hc : g.Local t c) (hp : g.Proper c)
    (hd : ∀ i, (g.N i).length ≤ D)
    (ht : D*a < T) (hs : m*(m+G)*T^a < G^a) (he : T*G ≤ m') :
    ∃ d : V → Fin m', g.Local (t+1) d ∧ g.Proper d := by
  obtain ⟨w,hw,_⟩ := words m T G a hs
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin T × Fin G) (β := Fin m') (by simpa using he)
  let Q (x : Fin m) (l : List (Fin m)) (s : ℕ) :=
    s < T ∧ ∀ y ∈ l, w x s ≠ w y s
  have ex i : ∃ s, Q (c i) ((g.N i).map c) s := by
    obtain ⟨s,hs,hs'⟩ := slot (g.N i) (fun s j => w (c i) s = w (c j) s)
      T a 0 (fun j hj => (hw _ _ (hp i j hj)).le)
      (by simpa using (Nat.mul_le_mul_right a (hd i)).trans_lt ht)
    refine ⟨s,hs,?_⟩
    intro y hy eq
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    have hm : j ∈ (g.N i).filter (fun k => decide (w (c i) s = w (c k) s)) :=
      List.mem_filter.mpr ⟨hj,decide_eq_true eq⟩
    exact (not_lt.mpr hs') (List.length_pos_of_mem hm)
  let s i := Nat.find (ex i)
  have spec i : Q (c i) ((g.N i).map c) (s i) := Nat.find_spec (ex i)
  let b (i : V) : Fin T := ⟨s i,(spec i).1⟩
  refine ⟨fun i => e (b i,w (c i) (s i)), ?_, ?_⟩
  · intro i j eq
    have h1 : c i = c j := hc (g.step _ _ _ eq).1
    have h2 : (g.N i).map c = (g.N j).map c := hc.near eq
    have h3 : s i = s j := by
      apply le_antisymm
      · apply Nat.find_min' (ex i)
        rw [h1,h2]
        exact spec j
      · apply Nat.find_min' (ex j)
        rw [← h1,← h2]
        exact spec i
    have hb : b i = b j := Fin.ext h3
    change e (b i, w (c i) (s i)) = e (b j, w (c j) (s j))
    rw [hb,h1,h3]
  · intro i j hj eq
    obtain ⟨h1,h2⟩ := Prod.mk.inj (e.injective eq)
    have h3 : s i = s j := congrArg Fin.val h1
    have h2' : w (c i) (s i) = w (c j) (s i) := by
      rw [← h3] at h2
      exact h2
    exact (spec i).2 _ (List.mem_map.mpr ⟨j,hj,rfl⟩) h2'

lemma idStep {q R r : ℕ} (hq : 5 ≤ q) (hr : 1024*q ≤ R) (hr' : 1 < r)
    (hd : ∀ i, (g.N i).length ≤ R^(4*q-16))
    (c : V → Fin (R^(16*q)*r^2)) (hc : g.Local t c) (hp : g.Proper c) :
    ∃ d : V → Fin (R^(16*q)*((r-1).log2+1)^2), g.Local (t+1) d ∧ g.Proper d := by
  let l := (r-1).log2+1
  let D := R^(4*q-16)
  let M := R^(16*q)
  let m := M*r^2
  let a := R^2*l
  let T := (D+1)*a
  have hr2 : 2 ≤ R := by omega
  have rp : 0 < R := by omega
  have dp : 0 < D := by unfold D; positivity
  have lp : 0 < l := Nat.succ_pos _
  have ap : 0 < a := by unfold a; positivity
  have tp : 0 < T := by unfold T; positivity
  have : NeZero T := ⟨tp.ne'⟩
  have : NeZero (2*T) := ⟨by omega⟩
  have ll : l < r := by
    unfold l
    rw [Nat.log2_eq_log_two]
    have := Nat.log_lt_self 2 (x := r-1) (by omega)
    omega
  have lr : r ≤ 2^l := by
    unfold l
    rw [Nat.log2_eq_log_two]
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (r-1)
    omega
  have out : T*(2*T) ≤ M*l^2 := by
    calc
      _ ≤ (2*D*a)*(2*(2*D*a)) := by unfold T; gcongr <;> omega
      _ = 8*R^((4*q-16)*2+4)*l^2 := by
        unfold D a
        rw [pow_add,pow_mul]
        ring
      _ ≤ R^3*R^((4*q-16)*2+4)*l^2 := by
        have h : 8 ≤ R^3 := by
          have h2 : 2^3 ≤ R^3 := by gcongr
          simpa using h2
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
      _ ≤ _ := by
        rw [← pow_add]
        unfold M
        apply Nat.mul_le_mul_right
        apply Nat.pow_le_pow_right rp
        omega
  have gm : 2*T ≤ m := by
    have e : M*l^2 ≤ m := by unfold m; gcongr
    exact (Nat.le_mul_of_pos_left _ tp).trans (out.trans e)
  let z := R*(16*q)+l*2
  have mz : m ≤ 2^z := by
    have hR : R ≤ 2^R := (Nat.lt_pow_self (by decide : 1 < 2)).le
    have hm1 : M * r^2 ≤ (2^R)^(16*q) * (2^l)^2 := by
      apply Nat.mul_le_mul
      · unfold M
        exact Nat.pow_le_pow_left hR _
      · exact Nat.pow_le_pow_left lr 2
    calc
      m = M * r^2 := rfl
      _ ≤ (2^R)^(16*q) * (2^l)^2 := hm1
      _ = 2^z := by
        unfold z
        rw [← pow_mul, ← pow_mul, ← pow_add]
  have za : z + (1+z) < a := by
    have h : 32*R*q + 6 ≤ R^2 := by nlinarith
    unfold z a
    nlinarith [Nat.mul_le_mul_right l h, Nat.mul_le_mul_left (32*R*q) lp]
  apply reduce (T := T) (G := 2*T) (a := a) c hc hp hd
    (by change D*a < (D+1)*a; nlinarith) _ out
  have hbound : m*(m+2*T) < 2^a := by
    calc
      m*(m+2*T) ≤ 2^z*(2*2^z) := Nat.mul_le_mul mz (by omega)
      _ = 2^(z+(1+z)) := by
        rw [show z+(1+z) = (z+1)+z by omega]
        conv_rhs => rw [pow_add,pow_succ]
        ring
      _ < 2^a := by gcongr; omega
  have h2T : (2*T)^a = 2^a * T^a := by rw [mul_pow]
  rw [h2T]
  exact Nat.mul_lt_mul_of_pos_right hbound (by positivity)

lemma ids {q R : ℕ} (hq : 5 ≤ q) (hr : 1024*q ≤ R)
    (hd : ∀ i, (g.N i).length ≤ R^(4*q-16))
    (fuel r : ℕ) (hr1 : 1 ≤ r) (hf : r ≤ fuel)
    (c : V → Fin (R^(16*q)*r^2)) (hc : g.Local t c) (hp : g.Proper c) :
    ∃ d : V → Fin (R^(16*q)), g.Local (t + logSteps fuel r) d ∧ g.Proper d := by
  induction fuel generalizing r t with
  | zero => omega
  | succ fuel ih =>
    rw [logSteps]
    split
    · have : r = 1 := by omega
      subst r
      let E := finCongr (show R^(16*q)*1^2 = R^(16*q) by simp)
      exact ⟨_,hc.map E,fun i j hj eq => hp i j hj (E.injective eq)⟩
    · obtain ⟨d,hd',hp'⟩ := idStep hq hr (by omega) hd c hc hp
      rw [← add_assoc]
      apply ih _ (Nat.succ_pos _) _ d hd' hp'
      rw [Nat.log2_eq_log_two]
      have := Nat.log_lt_self 2 (x := r-1) (by omega)
      omega

/-! Freezing. A stamp is zero until the node has frozen. -/

variable {M G : ℕ}

def offer (w : Fin M → ℕ → Fin G) (s : ℕ) (p : Fin M × ℕ) :=
  w p.1 (if p.2 = 0 then s else p.2-1)

def freeze (g : Net V) (N : V → List V) (c : V → Fin M)
    (w : Fin M → ℕ → Fin G) (b : ℕ) : ℕ → V → ℕ
  | 0, _ => 0
  | s+1, i =>
    let f := freeze g N c w b s
    if f i = 0 then
      if (((N i).map fun j => (c j,f j)).filter fun z =>
        decide (w (c i) s = offer w s z)).length ≤ b then s+1 else 0
    else f i

lemma filtLE {p q : V → Bool} (l : List V)
    (h : ∀ j ∈ l, p j → q j) : (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons j l ih =>
    specialize ih (fun k hk => h k (by simp [hk]))
    specialize h j (by simp)
    cases hp : p j <;> cases hq : q j <;> simp [hp,hq] at h ⊢ <;> omega

lemma partition {T d h b : ℕ} (N : V → List V) (c : V → Fin M)
    (cn : ∀ {α : Type} (a : V → α) (s : ℕ), t ≤ s → g.Local s a →
      g.Local (s+1) (fun i => (N i).map a))
    (hc : g.Local t c) (hp : ∀ i j, j ∈ N i → c i ≠ c j)
    (hd : ∀ i, (N i).length ≤ d)
    (w : Fin M → ℕ → Fin G)
    (hw : ∀ x y, x ≠ y → Hits T (fun s => w x s = w y s) < h)
    (hz : ∀ x z, Hits T (fun s => w x s = z) < h)
    (hb : d*(h+h) < T*(b+1)) :
    ∃ a : V → Fin G × ℕ, g.Local (t+T) a ∧ ∀ i,
      ((N i).filter fun j => decide ((a i).1 = (a j).1 ∧ (a j).2 ≤ (a i).2)).length ≤ b := by
  let f := freeze g N c w b
  let P (i : V) (s : ℕ) (j : V) := w (c i) s = offer w s (c j,f s j)
  let cnt i s := ((N i).filter fun j => decide (P i s j)).length
  have recF i s : f (s+1) i = if f s i = 0 then
      if cnt i s ≤ b then s+1 else 0 else f s i := by
    simp only [f,freeze,cnt,P,List.filter_map,List.length_map,Function.comp_def]
  have loc (s : ℕ) : g.Local (t+s) (fun i => f s i) := by
    induction s with
    | zero => exact fun _ _ _ => rfl
    | succ s ih =>
      have hc' := hc.up (Nat.le_add_right t s)
      have hn := cn _ _ (Nat.le_add_right t s) (hc'.pair ih)
      intro i j e
      have e' := (g.step _ _ _ e).1
      have hloc : freeze g N c w b s i = freeze g N c w b s j := ih e'
      have hci : c i = c j := hc' e'
      have hmap : (N i).map (fun j => (c j, freeze g N c w b s j)) =
          (N j).map (fun j => (c j, freeze g N c w b s j)) := hn e
      change freeze g N c w b (s+1) i = freeze g N c w b (s+1) j
      simp only [freeze]
      rw [hloc,hci,hmap]
  have persist i s u (hs : s ≤ u) (hn : f s i ≠ 0) : f u i = f s i := by
    induction u,hs using Nat.le_induction with
    | base => rfl
    | succ u _ ih => rw [recF,ih,if_neg hn]
  have witness i u (hn : f u i ≠ 0) :
      ∃ s < u, f u i = s+1 ∧ cnt i s ≤ b ∧ f (s+1) i ≠ 0 := by
    induction u with
    | zero => exact (hn rfl).elim
    | succ u ih =>
      by_cases h1 : f u i = 0
      · have h2 : cnt i u ≤ b := by
          by_contra h2
          simp only [recF,h1,if_true,if_neg h2,ne_eq,not_true_eq_false] at hn
        exact ⟨u,by omega,by rw [recF,if_pos h1,if_pos h2],h2,hn⟩
      · obtain ⟨s,hs,he,hc⟩ := ih h1
        exact ⟨s,by omega,by rw [recF,if_neg h1,he],hc⟩
  have frozen (i : V) : f T i ≠ 0 := by
    have bound (j : V) (hj : j ∈ N i) : Hits T (fun s => P i s j) ≤ h+h := by
      let A := (range T).filter fun s => w (c i) s = w (c j) s
      let B := (range T).filter fun s => w (c i) s = w (c j) (f T j - 1)
      refine (card_le_card (t := A ∪ B) ?_).trans
        ((card_union_le _ _).trans (Nat.add_le_add (hw _ _ (hp i j hj)).le (hz _ _).le))
      intro s hs
      obtain ⟨hs,he⟩ := mem_filter.mp hs
      simp only [P,offer] at he
      by_cases z : f s j = 0
      · exact mem_union_left _ (mem_filter.mpr ⟨hs,by simpa [z] using he⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hs,by
          rw [persist j s T (mem_range.mp hs).le z]
          simpa [z] using he⟩)
    obtain ⟨s,hs,hc⟩ := slot (N i) (P i) T (h+h) b bound ((Nat.mul_le_mul_right _ (hd i)).trans_lt hb)
    have hn : f (s+1) i ≠ 0 := by
      rw [recF,if_pos (show cnt i s ≤ b from hc)]
      split <;> omega
    rw [persist i (s+1) T hs hn]
    exact hn
  let a (i : V) := (w (c i) (f T i-1),f T i)
  refine ⟨a, ((hc.up (Nat.le_add_right t T)).pair (loc T)).map
    (fun p => (w p.1 (p.2-1),p.2)), ?_⟩
  intro i
  obtain ⟨s,hs,he,hc,_⟩ := witness i T (frozen i)
  have sub (j : V) (hj : (a i).1 = (a j).1 ∧ (a j).2 ≤ (a i).2) : P i s j := by
    obtain ⟨u,hu,eu,_,hz'⟩ := witness j T (frozen j)
    simp only [a,he,eu,Nat.add_sub_cancel] at hj
    have eq : (if f s j = 0 then s else f s j - 1) = u := by
      by_cases z : f s j = 0
      · rw [if_pos z]
        by_cases lt : u < s
        · exact (hz' ((persist j (u+1) s lt hz').symm.trans z)).elim
        · omega
      · rw [if_neg z]
        have := persist j s T hs.le z
        omega
    simpa only [P,offer,eq] using hj.1
  refine le_trans ?_ hc
  unfold cnt
  apply filtLE
  simpa only [decide_eq_true_eq] using fun j (_ : j ∈ N i) => sub j


variable {C : ℕ} {p : V → ℕ}

def OK (g : Net V) (C : ℕ) (p : V → ℕ) : Prop :=
  (∀ i, p i ≠ C → p i ∈ g.L i) ∧
  ∀ i j, j ∈ g.N i → p i ≠ C → p j ≠ C → p i ≠ p j

def Ext (C : ℕ) (p r : V → ℕ) := ∀ i, p i ≠ C → r i = p i

def avail (g : Net V) (p : V → ℕ) (i : V) :=
  g.L i \ ((g.N i).map p).toFinset

def left (g : Net V) (C : ℕ) (p : V → ℕ) (i : V) :=
  if p i = C then (g.N i).filter (fun j => decide (p j = C)) else []

lemma localAvail (hp : g.Local t p) : g.Local (t+1) (g.avail p) := by
  intro i j e
  have h : g.Local 0 g.L := fun i j eq => congrArg Prod.snd (g.root i j eq)
  have h1 : (g.N i).map p = (g.N j).map p := hp.near e
  have h2 : g.L i = g.L j := h.up (Nat.zero_le _) e
  unfold avail
  rw [h1,h2]

lemma localLeft (hp : g.Local t p) {s : ℕ} (hs : t ≤ s) (a : V → α) (ha : g.Local s a) :
    g.Local (s+1) (fun i => (g.left C p i).map a) := by
  intro i j e
  have h := hp.up hs
  have he := congrArg (fun l : List (ℕ × α) =>
    (l.filter (fun z => decide (z.1 = C))).map Prod.snd) ((h.pair ha).near e)
  simp only [List.filter_map,List.map_map,Function.comp_def] at he
  simp only [left]
  rw [h (g.step _ _ _ e).1]
  split <;> simp only [he]

lemma remaining (hL : ∀ i, ∀ x ∈ g.L i, x < C) (i : V) (hi : p i = C) :
    (g.left C p i).length < (g.avail p i).card := by
  let b := fun j => decide (p j = C)
  let used := ((g.N i).filter fun j => !b j).map p
  have sub : g.L i \ used.toFinset ⊆ g.avail p i := by
    intro x hx
    obtain ⟨hx,hnot⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨hx,?_⟩
    intro h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact hnot (List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨j,List.mem_filter.mpr ⟨hj,by simp [b,(hL _ _ hx).ne]⟩,rfl⟩))
  apply lt_of_lt_of_le _ (card_le_card sub)
  apply lt_of_lt_of_le _ (le_card_sdiff _ _)
  have hl := g.slack i
  have hs := List.length_eq_length_filter_add (l := g.N i) b
  have hu := used.toFinset_card_le
  simp only [used,List.length_map] at hu ⊢
  rw [left,if_pos hi]
  change ((g.N i).filter b).length < _
  omega

lemma extAvail {r : V → ℕ} (hL : ∀ i, ∀ x ∈ g.L i, x < C)
    (e : Ext C p r) (i : V) : g.avail r i ⊆ g.avail p i := by
  intro x hx
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨hx,?_⟩
  intro h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  exact hn (List.mem_toFinset.mpr (List.mem_map.mpr ⟨j,hj,e j (hL _ _ hx).ne⟩))

lemma extendOK {r : V → ℕ} (ho : g.OK C p) (e : Ext C p r)
    (hm : ∀ i, p i = C → r i ≠ C → r i ∈ g.avail p i)
    (hs : ∀ i j, j ∈ g.N i → p i = C → p j = C → r i ≠ C → r j ≠ C → r i ≠ r j) :
    g.OK C r := by
  constructor
  · intro i hi
    by_cases a : p i = C
    · exact (mem_sdiff.mp (hm i a hi)).1
    · rw [e _ a]; exact ho.1 i a
  intro i j hj hi hj' eq
  by_cases a : p i = C <;> by_cases b : p j = C
  · exact hs i j hj a b hi hj' eq
  · exact (mem_sdiff.mp (hm i a hi)).2
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨j,hj,(e j b).symm.trans eq.symm⟩))
  · exact (mem_sdiff.mp (hm j b hj')).2
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨i,g.sym _ _ hj,(e i a).symm.trans eq⟩))
  · exact ho.2 i j hj a b ((e i a).symm.trans (eq.trans (e j b)))

def pick {α : Type} (d : α) (P : α → Prop) := if h : ∃ x, P x then h.choose else d

lemma picked {P : α → Prop} (d : α) (h : ∃ x, P x) : P (pick d P) := by
  rw [pick,dif_pos h]
  exact h.choose_spec

variable {A b : ℕ} [NeZero A] {c : V → Fin M} {a : V → Fin G × ℕ}
  {f : Bins M A} {p₀ : V → ℕ}

def Can (g : Net V) (C b : ℕ) (a : V → Fin G × ℕ) (c : V → Fin M)
    (f : Bins M A) (p : V → ℕ) (task : Fin G × ℕ) (i : V) :=
  p i = C ∧ (a i).1 = task.1 ∧
    ∃ z, Safe f b (c i) task.2 (g.avail p i) z

def Few (N : V → List V) (a : V → Fin G × ℕ) (b : ℕ) :=
  ∀ i, ((N i).filter fun j =>
    decide ((a i).1 = (a j).1 ∧ (a j).2 ≤ (a i).2)).length ≤ b

lemma trial (hL : ∀ i, ∀ x ∈ g.L i, x < C)
    (hc : g.Local t c) (hp : g.Proper c) (ha : g.Local t a)
    (hf : Few (g.left C p₀) a b) (h₀ : g.Local t p₀)
    (h : g.Local t p) (ok : g.OK C p) (e : Ext C p₀ p)
    (f : Bins M A) (task : Fin G × ℕ) :
    ∃ r, g.Local (t+2) r ∧ g.OK C r ∧ Ext C p r ∧
      ∀ i, g.Can C b a c f p task i → r i ≠ C := by
  let N := g.left C p₀
  let z i := pick (0 : Fin A) (Safe f b (c i) task.2 (g.avail p i))
  let info i := (a i,c i,z i)
  let U i := ((((N i).map info).filter fun y =>
    decide ((a i).1 = y.1.1 ∧ y.1.2 ≤ (a i).2)).map Prod.snd).toFinset
  let P i x := x ∈ g.avail p i ∧ f (c i) task.2 x = z i ∧
    ∀ y ∈ U i, f y.1 task.2 x ≠ y.2
  let B := g.Can C b a c f p task
  let r i := if B i then pick C (P i) else p i
  have infoLoc : g.Local (t+1) info := by
    intro i j eq
    have eq' := (g.step _ _ _ eq).1
    unfold info z
    rw [ha eq',hc eq',localAvail h eq]
  have ul : g.Local (t+2) U := by
    intro i j eq
    have hmap : (g.left C p₀ i).map info = (g.left C p₀ j).map info :=
      localLeft (C := C) h₀ (Nat.le_succ _) info infoLoc eq
    have hla : a i = a j := ha.up (by omega : t ≤ t+2) eq
    unfold U N
    rw [hmap,hla]
  have us i : U i = (((N i).filter fun j =>
      decide ((a i).1 = (a j).1 ∧ (a j).2 ≤ (a i).2)).map fun j => (c j,z j)).toFinset := by
    simp only [U,info,List.filter_map,List.map_map,Function.comp_def]
  have spec i (hi : B i) : P i (r i) := by
    change P i (if B i then pick C (P i) else p i)
    rw [if_pos hi]
    apply picked
    apply (picked (0 : Fin A) hi.2.2) (U i)
    · rw [us]
      apply le_trans (List.toFinset_card_le _)
      rw [List.length_map]; exact hf i
    · intro y hy
      rw [us] at hy
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
      apply hp i j
      have hj' := (List.mem_filter.mp hj).1
      unfold N left at hj'
      split at hj'
      · exact (List.mem_filter.mp hj').1
      · contradiction
  have yes i (hi : p i = C) (hr : r i ≠ C) : B i := by
    by_contra hn
    simp [r,hn,hi] at hr
  have ex : Ext C p r := by
    intro i hi
    exact if_neg (fun h : B i => hi h.1)
  have conflict (i j : V) (hj : j ∈ g.N i) (hi : B i) (hj' : B j)
      (le : (a j).2 ≤ (a i).2) : r i ≠ r j := by
    have old k (hk : B k) : p₀ k = C := by
      by_contra hn
      exact hn ((e k hn).symm.trans hk.1)
    have mem : (c j,z j) ∈ U i := by
      rw [us]
      apply List.mem_toFinset.mpr
      apply List.mem_map.mpr
      refine ⟨j,List.mem_filter.mpr ⟨?_,decide_eq_true ⟨hi.2.1.trans hj'.2.1.symm,le⟩⟩,rfl⟩
      unfold N left
      rw [if_pos (old i hi)]
      exact List.mem_filter.mpr ⟨hj,decide_eq_true (old j hj')⟩
    intro eq
    exact (spec i hi).2.2 _ mem (by rw [eq]; exact (spec j hj').2.1)
  refine ⟨r,?_,extendOK ok ex (fun i hi hr => (spec i (yes i hi hr)).1) ?_,ex,?_⟩
  · intro i j eq
    have h1 := (g.step _ _ _ eq).1
    have h2 := (g.step _ _ _ h1).1
    have hz : z i = z j := congrArg (fun y => y.2.2) (infoLoc h1)
    unfold r B Can P
    rw [h h2,ha h2,hc h2,localAvail h h1,hz,ul eq]
  · intro i j hj hi hj' ri rj
    have bi := yes i hi ri
    have bj := yes j hj' rj
    rcases le_total (a j).2 (a i).2 with le|le
    · exact conflict i j hj bi bj le
    · exact (conflict j i (g.sym i j hj) bj bi le).symm
  · intro i hi
    exact (hL _ _ (mem_sdiff.mp (spec i hi).1).1).ne


lemma tasks (hL : ∀ i, ∀ x ∈ g.L i, x < C)
    (hc : g.Local t c) (hp : g.Proper c) (ha : g.Local t a)
    (hf : Few (g.left C p₀) a b) (h₀ : g.Local t p₀)
    (h : g.Local t p) (ok : g.OK C p) (e : Ext C p₀ p)
    (f : Bins M A) (l : List (Fin G × ℕ)) :
    ∃ r, g.Local (t+2*l.length) r ∧ g.OK C r ∧ Ext C p r ∧
      ∀ u ∈ l, ∀ i, ¬g.Can C b a c f r u i := by
  induction l generalizing t p with
  | nil => exact ⟨p,by simpa using h,ok,fun _ _ => rfl,by simp⟩
  | cons u l ih =>
    obtain ⟨p',hl,ho,ex,hit⟩ := trial hL hc hp ha hf h₀ h ok e f u
    have trans {p r s : V → ℕ} (e₁ : Ext C p r) (e₂ : Ext C r s) : Ext C p s := by
      intro i h
      exact (e₂ i (by rw [e₁ i h]; exact h)).trans (e₁ i h)
    obtain ⟨r,hr,hr',er,fail⟩ := ih (hc.up (by omega : t ≤ t+2))
      (ha.up (by omega)) (h₀.up (by omega)) hl ho (trans e ex)
    have pr := trans ex er
    refine ⟨r,hr.up (by rw [List.length_cons]; omega),hr',pr,?_⟩
    intro v hv i can
    rcases List.mem_cons.mp hv with rfl|hv
    · have eq : p i = C := by
        by_contra ne
        exact ne ((pr i ne).symm.trans can.1)
      obtain ⟨z,hz⟩ := can.2.2
      have n : p' i ≠ C := by
        apply hit i
        refine ⟨eq,can.2.1,z,?_⟩
        intro U hU hn
        obtain ⟨x,hx,hf⟩ := hz U hU hn
        exact ⟨x,extAvail hL pr i hx,hf⟩
      exact n ((er i n).symm.trans can.1)
    · exact fail v hv i can

lemma stage {T d k H h : ℕ} [NeZero T] [NeZero G]
    (hL : ∀ i, ∀ x ∈ g.L i, x < C)
    (hc : g.Local t c) (hp : g.Proper c)
    (hl : g.Local t p) (ok : g.OK C p)
    (hd : ∀ i, (g.left C p i).length ≤ d)
    (sz : M*(M+G)*T^h < G^h)
    (hb : d*(h+h) < T*(b+1)) (kp : 0 < k) (cv : Covers f H b C k) :
    ∃ r, g.Local (t+T+2*(G*H)) r ∧ g.OK C r ∧ ∀ i, (g.left C r i).length < k := by
  obtain ⟨w,hw,hz⟩ := words M T G h sz
  obtain ⟨a,ha,hf⟩ := partition (g.left C p) c
    (fun {_} u s hs hu => localLeft hl hs u hu) hc
    (by
      intro i j hj
      apply hp
      unfold left at hj
      split at hj
      · exact (List.mem_filter.mp hj).1
      · contradiction) hd w hw hz hb
  let l := (univ : Finset (Fin G × Fin H)).toList.map fun u => (u.1,u.2.val)
  have ll : l.length = G*H := by simp [l]
  have ht := Nat.le_add_right t T
  obtain ⟨r,hr,ho,_,hn⟩ := tasks hL (hc.up ht) hp ha hf (hl.up ht) (hl.up ht)
    ok (fun _ _ => rfl) f l
  rw [ll] at hr
  refine ⟨r,hr,ho,?_⟩
  intro i
  by_cases eq : r i = C
  · by_contra! bad
    have hk := bad.trans (remaining hL i eq).le
    obtain ⟨s,hs,z,hz⟩ := cv (c i) (g.avail r i)
      (fun _ hx => hL _ _ (mem_sdiff.mp hx).1) hk
    exact hn ((a i).1,s) (List.mem_map.mpr
      ⟨((a i).1,⟨s,hs⟩),by simp,rfl⟩) i ⟨eq,rfl,z,hz⟩
  · simp [left,eq,kp]

/-! Integer budget estimates. -/

lemma tableSize {q R d k b : ℕ} (hq : 5 ≤ q) (hr : 1024*q ≤ R)
    (hd : d ≤ R^(4*q-16)) (hk : 0 < k) (he : d = R*k)
    (hb : b * R^(2*q-5) ≤ d*(64*q+64*q)) (hC : C ≤ R^(4*q+1)) :
    R^(16*q) * (C^k * ((R^(16*q)*(R*b))^(64*q*(R*b)*b) * b^(64*q*k))) <
      (R*b)^(64*q*k) ∨ b = 0 := by
  have qpos : 0 < q := by omega
  by_cases bz : b = 0
  · exact Or.inr bz
  left
  have rr : 1 < R := by omega
  have rp : 0 < R := by omega
  have h1 : b ≤ d := by
    refine Nat.le_of_mul_le_mul_right (c := R^(2*q-5)) ?_ (by positivity)
    apply hb.trans
    apply Nat.mul_le_mul_left
    exact le_trans (by omega : 64*q+64*q ≤ R) (Nat.le_self_pow (by omega) _)
  have h2 : R*b ≤ R^(4*q) := by
    calc
      _ ≤ R*R^(4*q-16) := Nat.mul_le_mul_left R (h1.trans hd)
      _ = R^((4*q-16)+1) := by rw [pow_succ,mul_comm]
      _ ≤ _ := by gcongr; omega
  have h3 : 80*q*(128*q)^2 ≤ R^4 := by
    calc
      _ ≤ R*R^2 := by gcongr <;> omega
      _ = R^3 := by ring
      _ ≤ _ := by gcongr; omega
  have h4 : 80*q*(R*b)*b ≤ k := by
    have hbb : b*R^(2*q-5) ≤ d*(128*q) := by rw [show 128*q = 64*q+64*q by omega]; exact hb
    refine Nat.le_of_mul_le_mul_right (c := (R^(2*q-5))^2) ?_ (by positivity)
    calc
      _ = 80*q*R*(b*R^(2*q-5))^2 := by ring
      _ ≤ 80*q*R*(d*(128*q))^2 := by gcongr
      _ = d*(80*q*(128*q)^2)*R*d := by ring
      _ ≤ R^(4*q-16)*R^4*R*d := by gcongr
      _ = k*(R^(2*q-5))^2 := by
        rw [he,← pow_mul,← pow_add,← pow_succ]
        rw [show (2*q-5)*2 = (4*q-16+4+1)+1 by omega,pow_succ]
        ring
  rw [mul_pow R b]
  rw [← mul_assoc (C^k),← mul_assoc,← mul_assoc]
  apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
  calc
    _ ≤ R^(16*q)* (R^(4*q+1))^k * (R^(16*q)*R^(4*q))^(64*q*(R*b)*b) := by gcongr
    _ < _ := by
      rw [← pow_mul,← pow_add,← pow_add,← pow_mul,← pow_add]
      apply pow_lt_pow_right₀ rr
      have h5 := Nat.mul_le_mul_left (16*q) h4
      have h6 : 16*q ≤ 16*q*k := Nat.le_mul_of_pos_right _ hk
      have h7 : k ≤ q*k := Nat.le_mul_of_pos_left _ (by omega)
      have h8 : 0 < q*k := by positivity
      linarith only [h5,h6,h7,h8]

lemma phase {q R e : ℕ} (hq : 5 ≤ q) (hr : 1024*q ≤ R) (he : e+1 ≤ 4*q-16)
    (hC : C ≤ R^(4*q+1)) (cp : 0 < C)
    (hL : ∀ i, ∀ x ∈ g.L i, x < C)
    {c : V → Fin (R^(16*q))} (hc : g.Local t c) (hp : g.Proper c)
    (hl : g.Local t p) (ok : g.OK C p)
    (hd : ∀ i, (g.left C p i).length ≤ R^(e+1)) :
    ∃ r, g.Local (t+R^(2*q-5)+2*(R^(2*q-4)*(64*q))) r ∧ g.OK C r ∧
      ∀ i, (g.left C r i).length < R^e := by
  have qpos : 0 < q := by omega
  let T := R^(2*q-5)
  let G := R^(2*q-4)
  let d := R^(e+1)
  let h := 64*q
  let b := d*(h+h)/T
  have rr : 1 < R := by omega
  have rp : 0 < R := by omega
  have tp : 0 < T := by unfold T; positivity
  have gp : 0 < G := by unfold G; positivity
  have : NeZero T := ⟨tp.ne'⟩
  have : NeZero G := ⟨gp.ne'⟩
  have : NeZero h := ⟨by unfold h; omega⟩
  have : NeZero C := ⟨cp.ne'⟩
  have sz : R^(16*q)*(R^(16*q)+G)*T^h < G^h := by
    have gm : G ≤ R^(16*q) := by unfold G; gcongr; omega
    have eg : G = R*T := by
      unfold G T
      rw [show 2*q-4 = 2*q-5+1 by omega,pow_succ,mul_comm]
    apply lt_of_lt_of_eq _ (congrArg (fun z => z^h) eg.symm)
    rw [mul_pow]
    apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
    calc
      _ ≤ R^(16*q)*(R*R^(16*q)) := by
        apply Nat.mul_le_mul_left
        nlinarith
      _ = R^(16*q+(16*q+1)) := by rw [pow_add,pow_succ]; ring
      _ < _ := by unfold h; gcongr; omega
  have hb : d*(h+h) < T*(b+1) :=
    (Nat.div_lt_iff_lt_mul tp).mp (Nat.lt_succ_self b) |>.trans_eq (mul_comm _ _)
  obtain hs|zero := tableSize (d := d) (k := R^e) (b := b) hq hr
    (by unfold d; gcongr) (by positivity) (by unfold d; rw [pow_succ,mul_comm])
    (Nat.div_mul_le_self _ _) hC
  · have bp : b ≠ 0 := by
      intro heq
      have hh : 64*q*R^e ≠ 0 := by positivity
      rw [heq,mul_zero,zero_pow hh] at hs
      omega
    have : NeZero (R*b) := ⟨by positivity⟩
    obtain ⟨f,cv⟩ := bins _ h _ b C (R^e) hs
    exact stage hL hc hp hl ok hd sz hb (by positivity) cv
  · let f : Bins (R^(16*q)) 1 := fun _ _ _ => 0
    have cv : Covers f h b C (R^e) := by
      intro x L _ hk
      obtain ⟨v,hv⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) hk)
      refine ⟨0,by unfold h; omega,0,?_⟩
      intro U hu _
      have em := card_eq_zero.mp (by omega : U.card = 0)
      exact ⟨v,hv,rfl,by simp [em]⟩
    exact stage hL hc hp hl ok hd sz hb (by positivity) cv


def cost (q R : ℕ) := R^(2*q-5)+2*(R^(2*q-4)*(64*q))

lemma iteratePhase {q R e : ℕ} (hq : 5 ≤ q) (hr : 1024*q ≤ R) (he : e+1 ≤ 4*q-16)
    (hC : C ≤ R^(4*q+1)) (cp : 0 < C)
    (hL : ∀ i, ∀ x ∈ g.L i, x < C)
    {c : V → Fin (R^(16*q))} (hc : g.Local t c) (hp : g.Proper c)
    (hl : g.Local t p) (ok : g.OK C p)
    (hd : ∀ i, (g.left C p i).length ≤ R^(e+1)) :
    ∃ r, g.Local (t+(e+1)*cost q R) r ∧ g.OK C r ∧
      ∀ i, (g.left C r i).length = 0 := by
  induction e generalizing t p with
  | zero =>
    obtain ⟨r,h,ho,hr'⟩ := phase hq hr he hC cp hL hc hp hl ok hd
    exact ⟨r,by simpa [cost,add_assoc] using h,ho,fun i => by simpa using hr' i⟩
  | succ e ih =>
    obtain ⟨r,h,ho,hr'⟩ := phase hq hr he hC cp hL hc hp hl ok hd
    rw [add_assoc] at h
    obtain ⟨v,hv,hh⟩ := ih (by omega) (hc.up (Nat.le_add_right _ _)) h ho (fun i => (hr' i).le)
    refine ⟨v,?_,hh⟩
    rw [Nat.succ_mul (e+1),add_comm (_ * cost q R),← add_assoc]
    exact hv

theorem color {q R n : ℕ} (hq : 5 ≤ q) (hr : 1024*q ≤ R) (hn : 1 ≤ n)
    (hC : C ≤ R^(4*q+1)) (cp : 0 < C)
    (hL : ∀ i, ∀ x ∈ g.L i, x < C) (hid : ∀ i, g.idn i < n^2)
    (hd : ∀ i, (g.N i).length ≤ R^(4*q-16)) :
    ∃ y, g.Local (logStar n+(4*q-16)*cost q R+1) y ∧
      (∀ i, y i ∈ g.L i) ∧ g.Proper y := by
  have rp : 0 < R := by omega
  let u (i : V) : Fin (R^(16*q)*n^2) :=
    ⟨g.idn i,(hid i).trans_le (Nat.le_mul_of_pos_left _ (by positivity))⟩
  have hu : g.Local 0 u := fun _ _ e => Fin.ext (congrArg Prod.fst (g.root _ _ e))
  have pu : g.Proper u := fun i j h eq => g.sep i j h (congrArg Fin.val eq)
  obtain ⟨c,hc,hp⟩ := ids hq hr hd n n hn le_rfl u hu pu
  rw [zero_add] at hc
  let e := 4*q-17
  have he : e+1 = 4*q-16 := by unfold e; omega
  obtain ⟨p,hl,ho,hz⟩ := iteratePhase hq hr he.le hC cp hL hc hp
    (p := fun _ => C) (fun _ _ _ => rfl) (by simp [OK])
    (by intro i; simpa [left,he] using hd i)
  rw [he] at hl
  let y i := if p i = C then pick C (fun x => x ∈ g.avail p i) else p i
  have ex : Ext C p y := fun _ hi => if_neg hi
  have spec i (hi : p i = C) : y i ∈ g.avail p i := by
    unfold y
    rw [if_pos hi]
    exact picked _ (card_pos.mp ((Nat.zero_le _).trans_lt (remaining hL i hi)))
  have hy i : y i ≠ C := by
    by_cases hi : p i = C
    · exact (hL _ _ (mem_sdiff.mp (spec i hi)).1).ne
    · rw [ex i hi]; exact hi
  have oy := extendOK ho ex (fun i hi _ => spec i hi) (by
    intro i j hj hi hj'
    have mem : j ∈ g.left C p i := by simp [left,hi,hj,hj']
    exact ((List.length_pos_of_mem mem).ne' (hz i)).elim)
  refine ⟨y,?_,fun i => oy.1 i (hy i),fun i j hj => oy.2 i j hj (hy i) (hy j)⟩
  intro i j eq
  unfold y
  rw [hl (g.step _ _ _ eq).1,localAvail hl eq]

end Net

/-! Finite enumeration. Rows hold the identifier, the normalized palette,
and the indices of the active neighbors. No ordering of the ports is assumed. -/


open Encodable

abbrev Row := ℕ × List ℕ × List ℕ
abbrev Graph := List Row
def row (g : Graph) (i : ℕ) := g.getD i (0,[],[])
def key (g : Graph) (i : ℕ) := (row g i).1
def pal (g : Graph) (i : ℕ) := (row g i).2.1
def adj (g : Graph) (i : ℕ) := (row g i).2.2

def norm (C : ℕ) (l : List ℕ) := (List.range C).filter fun x => decide (x ∈ l)

lemma norm_mem {x C : ℕ} {l : List ℕ} : x ∈ norm C l ↔ x < C ∧ x ∈ l := by
  simp [norm]

lemma norm_id {C : ℕ} {l : List ℕ} (h : ∀ x ∈ l, x < C) :
    (norm C l).toFinset = l.toFinset := by
  ext x
  simp only [List.mem_toFinset,norm_mem]
  exact ⟨And.right,fun hx => ⟨h x hx,hx⟩⟩

lemma norm_norm (C : ℕ) (l : List ℕ) : norm C (norm C l) = norm C l := by
  unfold norm
  apply List.filter_congr
  intro x hx
  simp [hx]

def Good (q n Δ : ℕ) (g : Graph) :=
  ∀ i ∈ List.range n, key g i < n*n ∧ pal g i = norm (Δ+1) (pal g i) ∧
    (adj g i).length < (pal g i).length ∧ (adj g i).length^q ≤ Δ^(q-4) ∧
    ∀ j ∈ adj g i, j < n ∧ i ∈ adj g j ∧ key g i ≠ key g j

def wordsUp {α : Type} (l : List α) : ℕ → List (List α)
  | 0 => [[]]
  | k+1 => [] :: l.flatMap fun a => (wordsUp l k).map (a :: ·)

lemma word_mem {α : Type} {l w : List α} {n : ℕ}
    (h : w.length ≤ n) (hm : ∀ x ∈ w, x ∈ l) : w ∈ wordsUp l n := by
  induction n generalizing w with
  | zero => simp [wordsUp,show w = [] from List.eq_nil_of_length_eq_zero (by omega)]
  | succ n ih =>
    cases w with
    | nil => simp [wordsUp]
    | cons a w =>
      rw [wordsUp]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨a,hm a (by simp),
        List.mem_map.mpr ⟨w,ih (by simpa using h) (fun x hx => hm x (by simp [hx])),rfl⟩⟩)

def rows (n Δ : ℕ) : List Row :=
  (List.range (n*n)).flatMap fun x =>
    (wordsUp (List.range (Δ+1)) (Δ+1)).flatMap fun l =>
      (wordsUp (List.range n) Δ).map fun j => (x,l,j)

def graphs (q n Δ : ℕ) :=
  (wordsUp (rows n Δ) n).filter fun g => decide (Good q n Δ g)

def tab {α : Type} (n : ℕ) (u : ℕ → α) := (List.range n).map u
lemma tab_get {α : Type} {n i : ℕ} (u : ℕ → α) (d : α) (hi : i < n) :
    (tab n u).getD i d = u i := by
  simp [tab,List.getD_eq_getElem?_getD,List.getElem?_range hi]

def flood (n : ℕ) (g : Graph) : ℕ → List ℕ
  | 0 => tab n (fun i => encode (key g i,pal g i))
  | t+1 =>
    let a := flood n g t
    tab n fun i => encode (a.getD i 0,(adj g i).map fun j => a.getD j 0)

def see (n t : ℕ) (g : Graph) (i : ℕ) := (flood n g t).getD i 0

lemma see_zero {n i : ℕ} (g : Graph) (hi : i < n) :
    see n 0 g i = encode (key g i,pal g i) := by
  unfold see
  rw [flood,tab_get _ _ hi]

lemma see_next {n i : ℕ} (g : Graph) (hi : i < n) (t : ℕ) :
    see n (t+1) g i = encode (see n t g i,(adj g i).map (see n t g)) := by
  unfold see
  rw [flood]
  exact tab_get _ _ hi

def allViews (q n Δ t : ℕ) :=
  (graphs q n Δ).flatMap fun g => tab n (see n t g)

def readOut (l w : List ℕ) (x : ℕ) := w.getD (l.idxOf x) 0

def Works (q n Δ t : ℕ) (w : List ℕ) :=
  ∀ g ∈ graphs q n Δ, ∀ i ∈ List.range n,
    readOut (allViews q n Δ t) w (see n t g i) ∈ pal g i ∧
    ∀ j ∈ adj g i, readOut (allViews q n Δ t) w (see n t g i) ≠
      readOut (allViews q n Δ t) w (see n t g j)

def options (q n Δ t : ℕ) :=
  (wordsUp (List.range (Δ+1)) (allViews q n Δ t).length).filter fun w =>
    decide (Works q n Δ t w)

def answer (q n Δ t : ℕ) (x : ℕ) :=
  readOut (allViews q n Δ t) ((options q n Δ t).getD 0 []) x

abbrev Point (q n Δ : ℕ) := {u : Graph × ℕ // u.1 ∈ graphs q n Δ ∧ u.2 < n}

namespace Point
variable {q n Δ : ℕ}

lemma good (v : Point q n Δ) : Good q n Δ v.val.1 :=
  of_decide_eq_true (List.mem_filter.mp v.property.1).2

def nbr (v : Point q n Δ) (j : ℕ) : Point q n Δ :=
  if hj : j < n then ⟨(v.val.1,j),v.property.1,hj⟩ else v

lemma nbr_val (v : Point q n Δ) {j : ℕ} (hj : j ∈ adj v.val.1 v.val.2) :
    (nbr v j).val = (v.val.1,j) := by
  have h := (good v _ (List.mem_range.mpr v.property.2)).2.2.2.2 j hj
  simp [nbr,h.1]

def ns (v : Point q n Δ) := (adj v.val.1 v.val.2).map (nbr v)
def vs (t : ℕ) (v : Point q n Δ) := see n t v.val.1 v.val.2

lemma vs_step (v : Point q n Δ) (t : ℕ) :
    vs (t+1) v = encode (vs t v,(ns v).map (vs t)) := by
  unfold vs ns
  rw [see_next _ v.property.2,List.map_map]
  congr 2
  apply List.map_congr_left
  intro j hj
  simp only [Function.comp_apply,nbr_val v hj]

lemma edge {v w : Point q n Δ} (hw : w ∈ ns v) :
    w.val.1 = v.val.1 ∧ w.val.2 ∈ adj v.val.1 v.val.2 := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
  rw [nbr_val v hj]
  exact ⟨rfl,hj⟩

def net (q n Δ : ℕ) : Net (Point q n Δ) where
  N := ns
  L v := (pal v.val.1 v.val.2).toFinset
  idn v := key v.val.1 v.val.2
  view := vs
  root := by
    intro v w e
    unfold vs at e
    rw [see_zero _ v.property.2,see_zero _ w.property.2] at e
    obtain ⟨a,b⟩ := Prod.mk.inj (encode_injective e)
    rw [a,b]
  step := by
    intro t i j e
    rw [vs_step,vs_step] at e
    exact Prod.mk.inj (encode_injective e)
  sym := by
    intro v w hw
    obtain ⟨eq,hj⟩ := edge hw
    have h := (good v _ (List.mem_range.mpr v.property.2)).2.2.2.2 _ hj
    have hm : v.val.2 ∈ adj w.val.1 w.val.2 := by rw [eq]; exact h.2.1
    exact List.mem_map.mpr ⟨_,hm,Subtype.ext (by rw [nbr_val w hm,eq])⟩
  sep := by
    intro v w hw
    obtain ⟨eq,hj⟩ := edge hw
    rw [eq]
    exact ((good v _ (List.mem_range.mpr v.property.2)).2.2.2.2 _ hj).2.2
  slack := by
    intro v
    have h := good v _ (List.mem_range.mpr v.property.2)
    have hd : (pal v.val.1 v.val.2).Nodup := by
      rw [h.2.1]
      exact List.nodup_range.filter _
    rw [List.toFinset_card_of_nodup hd,ns,List.length_map]
    exact h.2.2.1

lemma bound (v : Point q n Δ) {x : ℕ} (hx : x ∈ (net q n Δ).L v) : x < Δ+1 := by
  have h := good v _ (List.mem_range.mpr v.property.2)
  change x ∈ (pal v.val.1 v.val.2).toFinset at hx
  rw [h.2.1,List.mem_toFinset] at hx
  exact (norm_mem.mp hx).1

lemma getTable {t : ℕ} {y : Point q n Δ → ℕ} (hl : (net q n Δ).Local t y)
    (hm : ∀ v, y v ∈ (net q n Δ).L v) (hp : (net q n Δ).Proper y) :
    options q n Δ t ≠ [] := by
  let l := allViews q n Δ t
  let F := extend (vs (q := q) (n := n) (Δ := Δ) t) y (fun _ => 0)
  have fe (v : Point q n Δ) : F (vs t v) = y v :=
    Function.FactorsThrough.extend_apply (f := vs t) (g := y) (fun _ _ e => hl e) _ _
  have vm (v : Point q n Δ) : vs t v ∈ l :=
    List.mem_flatMap.mpr ⟨_,v.property.1,List.mem_map.mpr ⟨_,List.mem_range.mpr v.property.2,rfl⟩⟩
  have out (v : Point q n Δ) : readOut l (l.map F) (vs t v) = y v := by
    simp [readOut,List.getD_eq_getElem?_getD,List.getElem?_idxOf (vm v),fe]
  have hw : Works q n Δ t (l.map F) := by
    intro g hg i hi
    let v : Point q n Δ := ⟨(g,i),hg,List.mem_range.mp hi⟩
    change readOut l (l.map F) (vs t v) ∈ pal g i ∧ ∀ j ∈ adj g i,
      readOut l (l.map F) (vs t v) ≠ readOut l (l.map F) (see n t g j)
    rw [out]
    refine ⟨List.mem_toFinset.mp (hm v),?_⟩
    intro j hj
    have hj' := (good v i hi).2.2.2.2 j hj
    let w : Point q n Δ := ⟨(g,j),hg,hj'.1⟩
    rw [show see n t g j = vs t w from rfl,out]
    exact hp v w (List.mem_map.mpr ⟨j,hj,Subtype.ext (nbr_val v hj)⟩)
  have mem : l.map F ∈ options q n Δ t := by
    apply List.mem_filter.mpr
    refine ⟨word_mem (by simp [l]) ?_,decide_eq_true hw⟩
    intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    obtain ⟨g,hg,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    let v : Point q n Δ := ⟨(g,i),hg,List.mem_range.mp hi⟩
    change F (vs t v) ∈ _
    rw [fe]
    exact List.mem_range.mpr (bound v (hm v))
  exact List.ne_nil_of_mem mem

end Point


lemma activePower {q Δ d : ℕ} (hq : 5 ≤ q)
    (hd : (d : ℝ) ≤ (Δ : ℝ)^(1-4/(q : ℝ))) : d^q ≤ Δ^(q-4) := by
  have h := pow_le_pow_left₀ (Nat.cast_nonneg d) hd q
  have qpos : 0 < q := by omega
  have q0 : (q : ℝ) ≠ 0 := by positivity
  have e : (1-4/(q : ℝ))*q = ((q-4 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 4 ≤ q)]
    push_cast
    field_simp
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),e,Real.rpow_natCast] at h
  exact_mod_cast h

def factor (q : ℕ) := (4*q-16)*(1+2*(64*q))*(2*(1024*q))^(2*q-4)+1

lemma budget {q n Δ : ℕ} (hq : 5 ≤ q) (hΔ : 2 ≤ Δ) :
    ∃ R : ℕ, 1024*q ≤ R ∧ Δ ≤ R^(4*q) ∧ logStar n+(4*q-16)*Net.cost q R+1 ≤
      deadline (factor q) n Δ (1/(q : ℝ)) := by
  let x := (Δ : ℝ)^(1/((4*q : ℕ) : ℝ))
  have qpos : 0 < q := by omega
  have q0 : (q : ℝ) ≠ 0 := by positivity
  have hb : (1 : ℝ) ≤ Δ := by exact_mod_cast (show 1 ≤ Δ by omega)
  have x1 : 1 ≤ x := Real.one_le_rpow hb (by positivity)
  have xp : 0 < x := zero_lt_one.trans_le x1
  let R := (1024*q)*⌈x⌉₊
  have hr : 1024*q ≤ R := Nat.le_mul_of_pos_right _ (Nat.ceil_pos.mpr xp)
  have hr1 : 1 ≤ R := by omega
  have hlow : x ≤ (R : ℝ) := (Nat.le_ceil x).trans (by
    exact_mod_cast (show ⌈x⌉₊ ≤ R from Nat.le_mul_of_pos_left _ (by omega)))
  have hhigh : (R : ℝ) ≤ ((2*(1024*q) : ℕ) : ℝ)*x := by
    unfold R
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (show (⌈x⌉₊ : ℝ) ≤ 2*x by
      linarith [Nat.ceil_lt_add_one xp.le]) (Nat.cast_nonneg (α := ℝ) q)]
  refine ⟨R,hr,?_,?_⟩
  · have h := pow_le_pow_left₀ xp.le hlow (4*q)
    unfold x at h
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),one_div,
      inv_mul_cancel₀ (by positivity),Real.rpow_one] at h
    exact_mod_cast h
  let m := 2*q-4
  have em : x^m = (Δ : ℝ)^((1:ℝ)/2-1/(q:ℝ)) := by
    unfold x m
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    congr 1
    rw [Nat.cast_sub (by omega : 4 ≤ 2*q)]
    push_cast
    field_simp
    ring
  have c : Net.cost q R ≤ (1+2*(64*q))*R^m := by
    have lt : R^(2*q-5) ≤ R^m := by unfold m; gcongr; omega
    unfold Net.cost
    change R^(2*q-5)+2*(R^m*(64*q)) ≤ _
    nlinarith
  let u := (4*q-16)*(1+2*(64*q))
  let v := 2*(1024*q)
  have natB : (4*q-16)*Net.cost q R ≤ u*R^m := by
    unfold u
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ c
  have cb : (((4*q-16)*Net.cost q R : ℕ) : ℝ) ≤ (u:ℝ)*v^m*x^m := by
    calc
      _ ≤ ((u*R^m : ℕ) : ℝ) := by exact_mod_cast natB
      _ ≤ _ := by
        rw [Nat.cast_mul,Nat.cast_pow,mul_assoc,← mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hhigh _) (by positivity)
  apply (Nat.cast_le (α := ℝ)).mp
  apply le_trans _ (Nat.le_ceil _)
  rw [← em]
  change ((logStar n+(4*q-16)*Net.cost q R+1 : ℕ) : ℝ) ≤
    ((u*v^m+1 : ℕ) : ℝ)*(x^m+logStar n)
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_add,Nat.cast_one,
    Nat.cast_mul u (v^m),Nat.cast_pow v m]
  nlinarith [one_le_pow₀ (n := m) x1,show 0 ≤ (u:ℝ)*v^m*logStar n by positivity]

lemma enough {q n Δ R : ℕ} (hq : 5 ≤ q) (hn : 1 ≤ n)
    (hr : 1024*q ≤ R) (hd : Δ ≤ R^(4*q)) :
    options q n Δ (logStar n+(4*q-16)*Net.cost q R+1) ≠ [] := by
  have hr2 : 2 ≤ R := by omega
  have hC : Δ+1 ≤ R^(4*q+1) := by
    rw [pow_succ]
    have h : 0 < R^(4*q) := by positivity
    nlinarith
  apply Exists.elim (Net.color (g := Point.net q n Δ) hq hr hn hC (Nat.succ_pos _)
    (fun i _ hx => Point.bound i hx) (by
      intro v
      rw [pow_two]
      exact (Point.good v _ (List.mem_range.mpr v.property.2)).1) (by
      intro v
      change (Point.ns v).length ≤ _
      rw [Point.ns,List.length_map]
      have h := (Point.good v _ (List.mem_range.mpr v.property.2)).2.2.2.1
      apply le_of_not_gt
      intro lt
      have h' := Nat.pow_lt_pow_left lt (show q ≠ 0 by omega)
      have le := h.trans (Nat.pow_le_pow_left hd (q-4))
      rw [← pow_mul] at h' le
      rw [show (4*q-16)*q = 4*q*(q-4) by
        rw [Nat.sub_mul,Nat.mul_sub]; congr 1; ring] at h'
      exact (not_lt.mpr le) h'))
  rintro y ⟨hl,hm,hp⟩
  exact Point.getTable hl hm hp


/-! The uniform rule and its primitive recursiveness. -/

def emit (q n d Δ t x : ℕ) : Reply :=
  if options q n Δ t = [] then
    ([0,n,d,Δ,t,x],tab d (fun _ => x+1),none)
  else ([],[],some (answer q n Δ t x))

def clean (l : List ℕ) :=
  (l.filter fun x => decide (x ≠ 0)).map fun x => x-1

def rule (q : ℕ) : Rule := fun z =>
  let s := z.1
  if s.getD 0 0 = 0 then
    emit q (s.getD 1 0) (s.getD 2 0) (s.getD 3 0) (s.getD 4 0+1)
      (encode (s.getD 5 0,clean z.2))
  else if s.getD 4 0 = 1 then
    emit q (s.getD 0 0) (s.getD 2 0) (s.getD 3 0) 0
      (encode (s.getD 1 0-1,norm (s.getD 3 0+1) (s.drop 5)))
  else ([],[],some 0)

section PR
open Primrec

variable {X Y : Type} [Primcodable X] [Primcodable Y]

lemma pa {l : X → List Y} {P : X → Y → Prop} (hl : Primrec l)
    (hp : PrimrecPred fun z : X × Y => P z.1 z.2) :
    PrimrecPred fun x => ∀ i ∈ l x, P x i := by
  have r : PrimrecRel (fun i x => P x i) := hp.comp (Primrec.pair snd fst)
  exact r.forall_mem_list.comp hl Primrec.id

lemma pm {l : X → List ℕ} {x : X → ℕ} (hx : Primrec x) (hl : Primrec l) :
    PrimrecPred fun a => x a ∈ l a := by
  exact (Primrec.nat_lt.comp ((Primrec.list_idxOf (α := ℕ)).comp hx hl)
    (list_length.comp hl)).of_eq (fun _ => List.idxOf_lt_length_iff)

lemma pf {l : X → List Y} {P : X → Y → Prop} [hP : ∀ x, DecidablePred (P x)]
    (hl : Primrec l) (hp : PrimrecPred fun z : X × Y => P z.1 z.2) :
    Primrec fun x => (l x).filter (fun y => decide (P x y)) := by
  have r : PrimrecRel (fun i x => P x i) := hp.comp (Primrec.pair snd fst)
  let : DecidableRel (fun i x => P x i) := fun i x => hP x i
  exact r.listFilter.comp hl Primrec.id

lemma ppow {x : X → ℕ} (hx : Primrec x) (k : ℕ) : Primrec fun a => x a ^ k := by
  induction k with
  | zero => simpa using (Primrec.const (α := X) (1 : ℕ))
  | succ k ih => simpa only [pow_succ] using nat_mul.comp ih hx

lemma pnorm {C : X → ℕ} {l : X → List ℕ} (hc : Primrec C) (hl : Primrec l) :
    Primrec fun x => norm (C x) (l x) :=
  pf (P := fun x i => i ∈ l x) (list_range.comp hc) (pm snd (hl.comp fst))

lemma mapP {Z : Type} [Primcodable Z] {l : X → List Y} {F : X × Y → Z}
    (hl : Primrec l) (hf : Primrec F) :
    Primrec fun x => (l x).map (fun y => F (x,y)) := Primrec.list_map hl hf.to₂

lemma flatP {Z : Type} [Primcodable Z] {l : X → List Y} {F : X × Y → List Z}
    (hl : Primrec l) (hf : Primrec F) :
    Primrec fun x => (l x).flatMap (fun y => F (x,y)) := Primrec.list_flatMap hl hf.to₂

lemma prows {n : X → ℕ} {l : X → List Y} (hl : Primrec l) (hn : Primrec n) :
    Primrec fun a => wordsUp (l a) (n a) := by
  let step (a : X) (z : ℕ × List (List Y)) :=
    [] :: (l a).flatMap fun y => z.2.map (y :: ·)
  have hs : Primrec₂ step :=
    list_cons.comp (Primrec.const []) (flatP (hl.comp fst)
      (mapP (snd.comp (snd.comp fst)) (list_cons.comp (snd.comp fst) snd)))
  refine (Primrec.nat_rec' hn (Primrec.const [[]]) hs).of_eq ?_
  intro a
  generalize n a = k
  induction k with
  | zero => rfl
  | succ k ih => simp only [step,wordsUp,ih]

lemma prRows {n d : X → ℕ} (hn : Primrec n) (hd : Primrec d) :
    Primrec fun a => rows (n a) (d a) := by
  have c := nat_add.comp hd (Primrec.const 1)
  have h := prows (list_range.comp hn) hd
  exact flatP (list_range.comp (nat_mul.comp hn hn))
    (flatP ((prows (list_range.comp c) c).comp fst)
      (mapP (h.comp (fst.comp fst)) (Primrec.pair (snd.comp (fst.comp fst))
        (Primrec.pair (snd.comp fst) snd))))

lemma prow {g : X → Graph} {i : X → ℕ} (hg : Primrec g) (hi : Primrec i) :
    Primrec fun a => row (g a) (i a) := (list_getD _).comp hg hi

lemma pg (q : ℕ) {n d : X → ℕ} {g : X → Graph} (hn : Primrec n)
    (hd : Primrec d) (hg : Primrec g) : PrimrecPred fun a => Good q (n a) (d a) (g a) := by
  unfold Good
  apply pa (list_range.comp hn)
  have r := prow (hg.comp (fst (β := ℕ))) snd
  have k := fst.comp r
  have l := fst.comp (snd.comp r)
  have j := snd.comp (snd.comp r)
  have a := list_length.comp j
  refine (Primrec.nat_lt.comp k ((nat_mul.comp hn hn).comp fst)).and ?_
  refine (Primrec.eq.comp l (pnorm (nat_add.comp (hd.comp fst) (Primrec.const 1)) l)).and ?_
  refine (Primrec.nat_lt.comp a (list_length.comp l)).and ?_
  refine (Primrec.nat_le.comp (ppow a q) (ppow (hd.comp fst) (q-4))).and ?_
  apply pa j
  have s := prow (hg.comp (fst.comp (fst (β := ℕ) (α := X × ℕ)))) snd
  exact (Primrec.nat_lt.comp snd (hn.comp (fst.comp fst))).and
    ((pm (snd.comp fst) (snd.comp (snd.comp s))).and
      (Primrec.eq.comp (k.comp fst) (fst.comp s)).not)

lemma pgraphs (q : ℕ) {n d : X → ℕ} (hn : Primrec n) (hd : Primrec d) :
    Primrec fun a => graphs q (n a) (d a) :=
  pf (P := fun a g => Good q (n a) (d a) g) (prows (prRows hn hd) hn)
    (pg q (hn.comp fst) (hd.comp fst) snd)

lemma pflood {n t : X → ℕ} {g : X → Graph}
    (hn : Primrec n) (ht : Primrec t) (hg : Primrec g) :
    Primrec fun a => flood (n a) (g a) (t a) := by
  let step (a : X) (z : ℕ × List ℕ) := tab (n a) fun i =>
    Encodable.encode (z.2.getD i 0,(adj (g a) i).map fun j => z.2.getD j 0)
  have h0 : Primrec fun a => flood (n a) (g a) 0 := by
    have r := prow (hg.comp (fst (β := ℕ))) snd
    exact mapP (list_range.comp hn) (Primrec.encode.comp
      (Primrec.pair (fst.comp r) (fst.comp (snd.comp r))))
  have hs : Primrec₂ step := by
    have r := prow (hg.comp (fst.comp (fst (α := X × (ℕ × List ℕ)) (β := ℕ)))) snd
    have l : Primrec (fun a : (X × (ℕ × List ℕ)) × ℕ => a.1.2.2) := snd.comp (snd.comp fst)
    exact mapP (list_range.comp (hn.comp fst)) (Primrec.encode.comp
      (Primrec.pair ((list_getD 0).comp l snd)
        (mapP (snd.comp (snd.comp r)) ((list_getD 0).comp (l.comp fst) snd))))
  refine (nat_rec' ht h0 hs).of_eq ?_
  intro a
  generalize t a = k
  induction k with
  | zero => rfl
  | succ k ih =>
    change step a (k, Nat.rec (flood (n a) (g a) 0)
      (fun n IH => step a (n, IH)) k) = flood (n a) (g a) (k+1)
    rw [ih]
    rfl

lemma psee {n t i : X → ℕ} {g : X → Graph}
    (hn : Primrec n) (ht : Primrec t) (hg : Primrec g) (hi : Primrec i) :
    Primrec fun a => see (n a) (t a) (g a) (i a) :=
  (list_getD 0).comp (pflood hn ht hg) hi

lemma pv (q : ℕ) {n d t : X → ℕ} (hn : Primrec n) (hd : Primrec d) (ht : Primrec t) :
    Primrec fun a => allViews q (n a) (d a) (t a) :=
  flatP (pgraphs q hn hd) (mapP (list_range.comp (hn.comp fst))
    (psee (hn.comp (fst.comp fst)) (ht.comp (fst.comp fst)) (snd.comp fst) snd))

lemma pread {l w : X → List ℕ} {i : X → ℕ} (hl : Primrec l) (hw : Primrec w)
    (hi : Primrec i) : Primrec fun a => readOut (l a) (w a) (i a) :=
  (list_getD 0).comp hw ((Primrec.list_idxOf (α := ℕ)).comp hi hl)

lemma pw (q : ℕ) {n d t : X → ℕ} {w : X → List ℕ}
    (hn : Primrec n) (hd : Primrec d) (ht : Primrec t) (hw : Primrec w) :
    PrimrecPred fun a => Works q (n a) (d a) (t a) (w a) := by
  unfold Works
  apply pa (pgraphs q hn hd)
  apply pa (list_range.comp (hn.comp fst))
  have x : Primrec (fun a : (X × Graph) × ℕ => a.1.1) := fst.comp fst
  have g : Primrec (fun a : (X × Graph) × ℕ => a.1.2) := snd.comp fst
  have r := prow g snd
  have v := (pv q hn hd ht).comp x
  have u := pread v (hw.comp x) (psee (hn.comp x) (ht.comp x) g snd)
  refine (pm u (fst.comp (snd.comp r))).and ?_
  apply pa (snd.comp (snd.comp r))
  exact (Primrec.eq.comp (u.comp fst) (pread (v.comp fst) ((hw.comp x).comp fst)
    (psee ((hn.comp x).comp fst) ((ht.comp x).comp fst) (g.comp fst) snd))).not

lemma popts (q : ℕ) {n d t : X → ℕ} (hn : Primrec n) (hd : Primrec d) (ht : Primrec t) :
    Primrec fun a => options q (n a) (d a) (t a) :=
  pf (P := fun a w => Works q (n a) (d a) (t a) w)
    (prows (list_range.comp (nat_add.comp hd (Primrec.const 1))) (list_length.comp (pv q hn hd ht)))
    (pw q (hn.comp fst) (hd.comp fst) (ht.comp fst) snd)

lemma pemit (q : ℕ) {n d D t v : X → ℕ}
    (hn : Primrec n) (hd : Primrec d) (hD : Primrec D) (ht : Primrec t) (hv : Primrec v) :
    Primrec fun a => emit q (n a) (d a) (D a) (t a) (v a) := by
  have o := popts q hn hD ht
  have b := pread (pv q hn hD ht) ((list_getD []).comp o (Primrec.const 0)) hv
  have s := list_cons.comp (Primrec.const 0) (list_cons.comp hn (list_cons.comp hd
    (list_cons.comp hD (list_cons.comp ht (list_cons.comp hv (Primrec.const []))))))
  exact Primrec.ite (Primrec.eq.comp o (Primrec.const []))
    (Primrec.pair s (Primrec.pair (mapP (list_range.comp hd)
      ((nat_add.comp hv (Primrec.const 1)).comp fst)) (Primrec.const none)))
    (Primrec.pair (Primrec.const []) (Primrec.pair (Primrec.const []) (option_some.comp b)))

lemma prule (q : ℕ) : Computable (rule q) := by
  apply Primrec.to_comp
  have h (i : ℕ) : Primrec fun a : List ℕ × List ℕ => a.1.getD i 0 :=
    (list_getD 0).comp fst (Primrec.const i)
  have ch : Primrec fun a : List ℕ × List ℕ => clean a.2 := by
    exact mapP (pf (P := fun _ x => x ≠ 0) snd (Primrec.eq.comp snd (Primrec.const 0)).not)
      (nat_sub.comp snd (Primrec.const 1))
  exact Primrec.ite (Primrec.eq.comp (h 0) (Primrec.const 0))
    (pemit q (h 1) (h 2) (h 3) (nat_add.comp (h 4) (Primrec.const 1))
      (Primrec.encode.comp (Primrec.pair (h 5) ch)))
    (Primrec.ite (Primrec.eq.comp (h 4) (Primrec.const 1))
      (pemit q (h 0) (h 2) (h 3) (Primrec.const 0)
        (Primrec.encode.comp (Primrec.pair (nat_sub.comp (h 1) (Primrec.const 1))
          (pnorm (nat_add.comp (h 3) (Primrec.const 1)) (list_drop.comp (Primrec.const 5) fst)))))
      (Primrec.const ([],[],some 0)))

end PR


section Execution

variable {n : ℕ} (P : Ports n) (uid : Fin n → ℕ) (b : Fin n → Bool)
    (L : Fin n → List ℕ) (Δ : ℕ)

def live (i : Fin n) := if b i then (P i).filter b else []

def menu (i : Fin n) := if b i then norm (Δ+1) (L i) else [0]

def data (i : Fin n) : Row :=
  (uid i-1,menu b L Δ i,(live P b i).map Fin.val)

def model : Graph := List.ofFn (data P uid b L Δ)

lemma data_eq (i : Fin n) :
    row (model P uid b L Δ) i.val = data P uid b L Δ i := by
  simp [row,model,List.getD_eq_getElem?_getD,i.isLt]

lemma live_mem {i j : Fin n} :
    j ∈ live P b i ↔ b i = true ∧ j ∈ P i ∧ b j = true := by
  cases h : b i <;> simp [live,h]

variable {P uid b L Δ} {q : ℕ}

lemma normalZero (d : ℕ) : norm (d+1) [0] = [0] := by
  induction d with
  | zero => rfl
  | succ d ih =>
    unfold norm at *
    rw [List.range_succ,List.filter_append,ih]
    simp

lemma model_mem (hq : 5 ≤ q) (valid : Valid P uid) (deg : ∀ i, (P i).length ≤ Δ)
    (hd : ∀ i, b i = true → (((P i).filter b).length : ℝ) ≤ (Δ:ℝ)^(1-4/(q:ℝ)))
    (sl : ∀ i, b i = true → ((P i).filter b).length < (L i).toFinset.card)
    (lc : ∀ i, ∀ x ∈ L i, x < Δ+1) :
    model P uid b L Δ ∈ graphs q n Δ := by
  have bound (i : Fin n) : uid i-1 < n*n := by
    have h := (valid.2 i).2.1
    have h' := (valid.2 i).1
    rw [pow_two] at h
    omega
  have nm i : menu b L Δ i = norm (Δ+1) (menu b L Δ i) := by
    by_cases h : b i = true
    · simp [menu,h,norm_norm]
    · simp [menu,h,normalZero]
  have ml i : (menu b L Δ i).length ≤ Δ+1 := by
    rw [nm i]
    exact (List.length_filter_le _ _).trans (by simp)
  have dl i : (live P b i).length ≤ Δ := by
    unfold live
    split
    · exact (List.length_filter_le _ _).trans (deg i)
    · simp
  apply List.mem_filter.mpr
  constructor
  · apply word_mem (by simp [model])
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    apply List.mem_flatMap.mpr
    refine ⟨uid i-1,List.mem_range.mpr (bound i),List.mem_flatMap.mpr ?_⟩
    refine ⟨menu b L Δ i,word_mem (ml i) ?_,List.mem_map.mpr ?_⟩
    · intro y hy
      rw [nm i] at hy
      exact List.mem_range.mpr (norm_mem.mp hy).1
    · refine ⟨(live P b i).map Fin.val,word_mem (by simpa using dl i) ?_,rfl⟩
      intro j hj
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hj
      exact List.mem_range.mpr a.isLt
  · apply decide_eq_true
    intro x hx
    let i : Fin n := ⟨x,List.mem_range.mp hx⟩
    have hi : row (model P uid b L Δ) x = data P uid b L Δ i := data_eq _ _ _ _ _ i
    simp only [key,pal,adj,hi,data,List.length_map]
    refine ⟨bound i,nm i,?_,?_,?_⟩
    · by_cases h : b i = true
      · simp only [live,h,if_true,menu]
        have hs := sl i h
        rw [← norm_id (lc i)] at hs
        exact hs.trans_le (List.toFinset_card_le _)
      · simp [live,menu,h]
    · by_cases h : b i = true
      · simpa [live,h] using activePower hq (hd i h)
      · simp [live,h,zero_pow (by omega : q ≠ 0)]
    · intro j hj
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
      obtain ⟨bi,ki,bk⟩ := (live_mem P b).mp hk
      have ik := ((valid.2 i).2.2.2.2 k).mp ki
      rw [data_eq]
      refine ⟨k.isLt,List.mem_map.mpr ⟨i,(live_mem P b).mpr ⟨bk,ik,bi⟩,rfl⟩,?_⟩
      change uid i-1 ≠ uid k-1
      have ne : uid i ≠ uid k := by
        intro he
        have eik := valid.1 he
        exact (valid.2 i).2.2.2.1 (by simpa only [← eik] using ki)
      have ip := (valid.2 i).1
      have kp := (valid.2 k).1
      omega

def inputs (P : Ports n) (uid : Fin n → ℕ) (b : Fin n → Bool)
    (L : Fin n → List ℕ) (Δ : ℕ) (i : Fin n) :=
  initial P uid Δ i ++ [if b i then 1 else 0] ++ L i

lemma clean_map (l : List (Fin n)) (b : Fin n → Bool) (u : Fin n → ℕ) :
    clean (l.map fun j => if b j then u j+1 else 0) = (l.filter b).map u := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    unfold clean at ih ⊢
    simp only [ne_eq, decide_not] at ih ⊢
    cases h : b j <;> simp [h,ih]

lemma init_active (q : ℕ) (hn : 1 ≤ n) (i : Fin n) (hi : b i = true) :
    run (rule q) P (inputs P uid b L Δ) 0 i =
      emit q n (P i).length Δ 0 (see n 0 (model P uid b L Δ) i.val) := by
  rw [see_zero _ i.isLt]
  simp [run,rule,inputs,initial,hi,show n ≠ 0 by omega,key,pal,data_eq,data,menu]

lemma inactive (q : ℕ) (hn : 1 ≤ n) (i : Fin n) (hi : b i ≠ true) (t : ℕ) :
    run (rule q) P (inputs P uid b L Δ) t i = ([],[],some 0) := by
  induction t with
  | zero => simp [run,rule,inputs,initial,hi,show n ≠ 0 by omega]
  | succ t ih => simp only [run,ih]

lemma sim (hn : 1 ≤ n) (valid : Valid P uid) (t : ℕ)
    (early : ∀ s < t, options q n Δ s = []) (i : Fin n) (hi : b i = true) :
    run (rule q) P (inputs P uid b L Δ) t i =
      emit q n (P i).length Δ t (see n t (model P uid b L Δ) i.val) := by
  induction t generalizing i with
  | zero => exact init_active q hn i hi
  | succ t ih =>
    let u (j : Fin n) := see n t (model P uid b L Δ) j.val
    let prev := run (rule q) P (inputs P uid b L Δ) t
    have act j (hj : b j = true) :
        prev j = ([0,n,(P j).length,Δ,t,u j],tab (P j).length (fun _ => u j+1),none) := by
      unfold prev
      rw [ih (fun s hs => early s (by omega)) j hj,emit,if_pos (early t (by omega))]
    have box : inbox P prev i = (P i).map fun j => if b j then u j+1 else 0 := by
      apply List.map_congr_left
      intro j hj
      by_cases h : b j = true
      · have hidx := List.idxOf_lt_length_of_mem (((valid.2 i).2.2.2.2 j).mp hj)
        rw [act j h,if_pos h]
        exact tab_get _ _ hidx
      · unfold prev
        rw [inactive q hn j h,if_neg h]
        simp
    have he : see n (t+1) (model P uid b L Δ) i.val =
        encode (u i,clean (inbox P prev i)) := by
      rw [see_next _ i.isLt,box,clean_map]
      simp only [adj,data_eq,data,live,hi,if_true,List.map_map,Function.comp_def,u]
    rw [he,run]
    change (match (prev i).2.2 with
      | some x => ([],[],some x)
      | none => rule q ((prev i).1,inbox P prev i)) = _
    rw [act i hi]
    simp [rule]

lemma execute (hn : 1 ≤ n) (valid : Valid P uid) (hg : model P uid b L Δ ∈ graphs q n Δ)
    (T : ℕ) (ready : ∃ t ≤ T, options q n Δ t ≠ []) :
    ∃ y : Fin n → ℕ,
      (∀ i, (run (rule q) P (inputs P uid b L Δ) T i).2.2 = some (y i)) ∧
      (∀ i, b i = true → y i ∈ L i) ∧
      ∀ i, ∀ j ∈ P i, b i = true → b j = true → y i ≠ y j := by
  let t := Nat.find ready
  obtain ⟨le,ok⟩ := Nat.find_spec ready
  have early : ∀ s < t, options q n Δ s = [] := by
    intro s hs
    by_contra h
    exact Nat.find_min ready hs ⟨hs.le.trans le,h⟩
  let g := model P uid b L Δ
  let w := (options q n Δ t).getD 0 []
  have hw : Works q n Δ t w := by
    have hm : w ∈ options q n Δ t := by
      unfold w
      cases he : options q n Δ t with
      | nil => exact (ok he).elim
      | cons => simp
    exact of_decide_eq_true (List.mem_filter.mp hm).2
  let y i := if b i then answer q n Δ t (see n t g i.val) else 0
  refine ⟨y,?_,?_,?_⟩
  · intro i
    by_cases h : b i = true
    · apply OMA.R_e_coloring_sqrt_delta_R1.answer_persists (t := t) _ le
      rw [sim hn valid t early i h,emit,if_neg ok]
      simp [y,h,g]
    · rw [inactive q hn i h]
      simp [y,h]
  · intro i hi
    have hm := (hw g hg i.val (List.mem_range.mpr i.isLt)).1
    have eq : pal g i.val = norm (Δ+1) (L i) := by simp [g,pal,data_eq,data,menu,hi]
    rw [eq] at hm
    rw [show y i = answer q n Δ t (see n t g i.val) from if_pos hi]
    exact (norm_mem.mp hm).2
  · intro i j hj hi hj'
    have hmem : j.val ∈ adj g i.val := by
      unfold g adj
      rw [data_eq]
      exact List.mem_map.mpr ⟨j,(live_mem P b).mpr ⟨hi,hj,hj'⟩,rfl⟩
    simp only [y,hi,hj',if_true]
    exact (hw g hg i.val (List.mem_range.mpr i.isLt)).2 j.val hmem

end Execution

theorem finish : OMA.R_e_coloring_sqrt_delta_R1.H2 := by
  intro q hq
  refine ⟨rule q,factor q,prule q,by unfold factor; omega,?_⟩
  intro n Δ P uid b L hn hΔ valid deg hd sl lc
  obtain ⟨R,hr,hD,ht⟩ := budget (n := n) hq hΔ
  exact execute hn valid (model_mem hq valid deg hd sl lc) _
    ⟨_,ht,enough hq hn hr hD⟩

end LocalLists
end
end

theorem OMA.solution : OMA.R_e_coloring_sqrt_delta_R1.H2 := by
  exact LocalLists.finish

