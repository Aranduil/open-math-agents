import OMAReductions.R_maximum_four_point_circles_in_the_plane_R1
import Mathlib

-- Credit: @bigdegenenergy
namespace OMA.P_maximum_four_point_circles_in_the_plane_R1_H3
noncomputable section
def frc {α : Type} (n : ℕ) (k : ℕ → α) : α := Nat.rec (k 0) (fun m _ => k (Nat.succ m)) n
theorem frc_eq {α : Type} (n : ℕ) (k : ℕ → α) : frc n k = k n := by cases n <;> rfl

structure Ent where
  c : ℕ
  m : ℕ
  a : ℕ
  b : ℕ

inductive Op where
  | S (v kd pu i : ℕ) (ks : List (ℕ × ℕ))
  | D (v kd pu a b : ℕ) (ks : List (ℕ × ℕ))
  | C (a b c : ℕ)

structure Ctx where
  p : ℕ
  M : List ℕ
  iv : List (List ℕ)
  nd : ℕ
  nc : ℕ
  pc : List (List ℕ)
  ys : List ℕ

def upd {α : Type} (f : ℕ → α) (v : ℕ) (x : α) : ℕ → α := fun u => bif Nat.beq u v then x else f u

def cand (X : Ctx) (kd pu : ℕ) (env : ℕ → Ent) (us : List ℕ) : List ℕ :=
  match kd with
  | 0 => (List.range X.nd).filter fun c => !(us.contains c)
  | 1 => (List.range' X.nd (X.nc - X.nd)).filter fun c => !(us.contains c)
  | _ => [(env pu).c]

def lin (p x1 x2 x3 m1 m2 m3 : ℕ) : ℕ :=
  (x1 * m2 + x2 * m3 + x3 * m1 + (p - 1) * (x1 * m3 + x2 * m1 + x3 * m2)) % p

def run (X : Ctx) (lf : (ℕ → Ent) → ℕ → ℕ → Bool) :
    List Op → (ℕ → Ent) → List ℕ → ℕ → ℕ → Bool
  | [], env, _, r1, r2 => lf env r1 r2
  | .C a b c :: ops, env, us, r1, r2 =>
    frc (lin X.p (env a).a (env b).a (env c).a (env a).m (env b).m (env c).m) fun l1 =>
    frc (lin X.p (env a).b (env b).b (env c).b (env a).m (env b).m (env c).m) fun l2 =>
    bif Nat.beq l1 0 && Nat.beq l2 0 then run X lf ops env us r1 r2
    else bif Nat.beq r1 0 && Nat.beq r2 0 then run X lf ops env us l1 l2
    else bif Nat.beq ((l1 * r2) % X.p) ((l2 * r1) % X.p) then run X lf ops env us r1 r2
    else true
  | .S v kd pu i ks :: ops, env, us, r1, r2 =>
    (cand X kd pu env us).all fun c => frc (X.M.getD c 0) fun m =>
      (fun env' => bif ks.all (fun q => Nat.ble (env' q.1).c (env' q.2).c)
        then run X lf ops env' (c :: us) r1 r2 else true)
        (upd env v ⟨c, m, bif Nat.beq i 2 then 1 else 0, bif Nat.beq i 3 then 1 else 0⟩)
  | .D v kd pu a b ks :: ops, env, us, r1, r2 =>
    (cand X kd pu env us).all fun c => frc (X.M.getD c 0) fun m =>
      frc ((X.iv.getD (env a).c []).getD (env b).c 0) fun w =>
      bif Nat.beq ((w * ((env b).m + (X.p - 1) * (env a).m)) % X.p) 1 then
        frc ((w * ((env a).a * (env b).m + (env b).a * m
          + (X.p - 1) * ((env a).a * m + (env b).a * (env a).m))) % X.p) fun x =>
        frc ((w * ((env a).b * (env b).m + (env b).b * m
          + (X.p - 1) * ((env a).b * m + (env b).b * (env a).m))) % X.p) fun y =>
        (fun env' => bif ks.all (fun q => Nat.ble (env' q.1).c (env' q.2).c)
          then run X lf ops env' (c :: us) r1 r2 else true)
          (upd env v ⟨c, m, x, y⟩)
      else Nat.beq (env a).m (env b).m

structure Q4 where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  k : ℕ
  m1 : ℕ
  m2 : ℕ
  m3 : ℕ
  m4 : ℕ

def hget (H u : ℕ) : ℕ := (H >>> (20 * u)) % 1048576

def zq (p H : ℕ) (q : Q4) : Bool :=
  Nat.beq ((hget H q.a * q.m1 + hget H q.c * q.m3
    + (p - 1) * (hget H q.b * q.m2 + hget H q.d * q.m4)) % p) 0

/-- triples of a quad as masks -/
def tms (q : Q4) : List ℕ :=
  [2 ^ q.a + 2 ^ q.b + 2 ^ q.c, 2 ^ q.a + 2 ^ q.b + 2 ^ q.d,
   2 ^ q.a + 2 ^ q.c + 2 ^ q.d, 2 ^ q.b + 2 ^ q.c + 2 ^ q.d]

def sup (t k : ℕ) : Bool := Nat.beq (Nat.land k t) t

def cnt (t : ℕ) (l : List Q4) : ℕ := (l.filter fun q => sup t q.k).length

def bestT (l : List Q4) : List ℕ → ℕ → ℕ → ℕ
  | [], b, _ => b
  | t :: ts, b, n => frc (cnt t l) fun c => bif Nat.ble c n then bestT l ts b n else bestT l ts t c

def gre : ℕ → List Q4 → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, q :: l => frc (bestT (q :: l) (tms q) (2 ^ q.a + 2 ^ q.b + 2 ^ q.c) 0) fun t =>
      gre n ((q :: l).filter fun r => !(sup t r.k))

/-- final test for one placement -/
def fin1 (p n : ℕ) (Q : List Q4) (Lx : List (ℕ × ℕ × ℕ)) (hard : (ℕ → ℕ) → Bool)
    (σ : ℕ → ℕ) (H : ℕ) : Bool :=
  (fun ts : List ℕ => (fun l : List Q4 =>
    Nat.ble l.length n || gre n l || hard σ)
    (Q.filter fun q => zq p H q && !(ts.any fun t => sup t q.k)))
  (Lx.map fun t => 2 ^ (σ t.1) + 2 ^ (σ t.2.1) + 2 ^ (σ t.2.2))

def asgn (X : Ctx) (env : ℕ → Ent) (r1 r2 : ℕ) (fn : (ℕ → ℕ) → ℕ → Bool) :
    List ℕ → (ℕ → ℕ) → ℕ → List ℕ → Bool
  | [], σ, H, _ => fn σ H
  | v :: vs, σ, H, us =>
    (X.pc.getD (env v).c []).all fun u => bif us.contains u then true else
      frc (H + (((env v).a * ((X.p - 1) * r2) + (env v).b * r1) * X.ys.getD u 0 % X.p) * 2 ^ (20 * u))
        fun H' => asgn X env r1 r2 fn vs (upd σ v u) H' (u :: us)

structure Pg where
  x : ℕ
  j : ℕ
  nd : ℕ
  ops : List Op
  lb : List ℕ
  lx : List (ℕ × ℕ × ℕ)
  bd : ℕ

def det3 (p : ℕ) (a b c : ℕ × ℕ × ℕ) : ℕ :=
  (a.1 * (b.2.1 * c.2.2) + a.2.1 * (b.2.2 * c.1) + a.2.2 * (b.1 * c.2.1)
    + (p - 1) * (a.1 * (b.2.2 * c.2.1) + a.2.1 * (b.1 * c.2.2) + a.2.2 * (b.2.1 * c.1))) % p

def mkQ (p : ℕ) (W : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ × ℕ) → List Q4 → (List Q4 → Bool) → Bool
  | [], acc, k => k acc
  | (a, b, c, d) :: l, acc, k =>
    (fun wa wb wc wd =>
      frc (det3 p wb wc wd) fun m1 => frc (det3 p wa wc wd) fun m2 =>
      frc (det3 p wa wb wd) fun m3 => frc (det3 p wa wb wc) fun m4 =>
      frc (2 ^ a + 2 ^ b + 2 ^ c + 2 ^ d) fun k0 =>
      mkQ p W l (⟨a, b, c, d, k0, m1, m2, m3, m4⟩ :: acc) k)
    (W.getD a (0,0,0)) (W.getD b (0,0,0)) (W.getD c (0,0,0)) (W.getD d (0,0,0))

def e0 : ℕ → Ent := fun _ => ⟨0, 0, 0, 0⟩

def chk (X : Ctx) (G : Pg) (Q : List Q4) (n : ℕ) (hard : (ℕ → ℕ) → Bool) : Bool :=
  run X (fun env r1 r2 => bif Nat.beq (r1 % X.p) 0 && Nat.beq (r2 % X.p) 0 then false else
    asgn X env r1 r2 (fin1 X.p n Q G.lx hard) G.lb (upd (fun _ => 0) G.j 12) 0 []) G.ops e0 [] 0 0

section sound
variable {k : Type} [Field k] {p : ℕ} [CharP k p]

theorem cmod (n : ℕ) : ((n % p : ℕ) : k) = n := by
  conv_rhs => rw [← Nat.mod_add_div n p]
  push_cast [CharP.cast_eq_zero]; ring

theorem cpm (hp : 1 ≤ p) : ((p - 1 : ℕ) : k) = -1 := by
  rw [Nat.cast_sub hp, CharP.cast_eq_zero]; simp

def Lin (x1 x2 x3 m1 m2 m3 : k) : Prop :=
  x1 * (m2 - m3) + x2 * (m3 - m1) + x3 * (m1 - m2) = 0

theorem lin_cast (hp : 1 ≤ p) (x1 x2 x3 m1 m2 m3 : ℕ) :
    ((lin p x1 x2 x3 m1 m2 m3 : ℕ) : k) =
      x1 * (m2 - m3) + x2 * (m3 - m1) + x3 * (m1 - m2) := by
  unfold lin; rw [cmod]; push_cast [cpm (k := k) hp]; ring

def Cand (X : Ctx) (kd pu : ℕ) (κ : ℕ → ℕ) (dom : List ℕ) (v : ℕ) : Prop :=
  match kd with
  | 0 => κ v < X.nd ∧ ∀ u ∈ dom, κ u ≠ κ v
  | 1 => X.nd ≤ κ v ∧ κ v < X.nc ∧ ∀ u ∈ dom, κ u ≠ κ v
  | _ => pu ∈ dom ∧ κ v = κ pu

def mu (k : Type) [Field k] (X : Ctx) (c : ℕ) : k := ((X.M.getD c 0 : ℕ) : k)

def Good (X : Ctx) (κ : ℕ → ℕ) (τ : ℕ → k) (η1 η2 : k) : List Op → List ℕ → Prop
  | [], _ => True
  | .C a b c :: ops, dom => (a ∈ dom ∧ b ∈ dom ∧ c ∈ dom ∧
      Lin (τ a) (τ b) (τ c) (mu k X (κ a)) (mu k X (κ b)) (mu k X (κ c))) ∧ Good X κ τ η1 η2 ops dom
  | .S v kd pu i ks :: ops, dom => (Cand X kd pu κ dom v ∧
      τ v = (if i = 2 then 1 else 0) * η1 + (if i = 3 then 1 else 0) * η2 ∧
      (∀ q ∈ ks, q.1 ∈ v :: dom ∧ q.2 ∈ v :: dom ∧ κ q.1 ≤ κ q.2)) ∧ Good X κ τ η1 η2 ops (v :: dom)
  | .D v kd pu a b ks :: ops, dom => (Cand X kd pu κ dom v ∧ a ∈ dom ∧ b ∈ dom ∧
      Lin (τ a) (τ b) (τ v) (mu k X (κ a)) (mu k X (κ b)) (mu k X (κ v)) ∧
      mu k X (κ a) ≠ mu k X (κ b) ∧
      (∀ q ∈ ks, q.1 ∈ v :: dom ∧ q.2 ∈ v :: dom ∧ κ q.1 ≤ κ q.2)) ∧ Good X κ τ η1 η2 ops (v :: dom)

def doms : List Op → List ℕ → List ℕ
  | [], dom => dom
  | .C _ _ _ :: ops, dom => doms ops dom
  | .S v _ _ _ _ :: ops, dom => doms ops (v :: dom)
  | .D v _ _ _ _ _ :: ops, dom => doms ops (v :: dom)

def Inv (X : Ctx) (κ : ℕ → ℕ) (τ : ℕ → k) (η1 η2 : k) (env : ℕ → Ent) (dom : List ℕ) : Prop :=
  ∀ v ∈ dom, (env v).c = κ v ∧ (env v).m = X.M.getD (κ v) 0 ∧
    τ v = ((env v).a : k) * η1 + ((env v).b : k) * η2

theorem cand_mem {X : Ctx} {κ : ℕ → ℕ} {τ : ℕ → k} {η1 η2 : k} {env : ℕ → Ent} {dom : List ℕ}
    {kd pu v : ℕ} (h : Cand X kd pu κ dom v) (hI : Inv X κ τ η1 η2 env dom) :
    κ v ∈ cand X kd pu env (dom.map κ) := by
  unfold Cand at h
  unfold cand
  split at h
  · simp only [List.mem_filter, List.mem_range]
    refine ⟨h.1, ?_⟩
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.mem_map, not_exists, not_and]
    exact h.2
  · simp only [List.mem_filter, List.mem_range']
    refine ⟨⟨κ v - X.nd, by omega, by omega⟩, ?_⟩
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.mem_map, not_exists, not_and]
    exact h.2.2
  · rename_i h0 h1
    simp only [List.mem_singleton]; rw [(hI pu h.1).1]; exact h.2

theorem upd_same {α : Type} (f : ℕ → α) (v : ℕ) (x : α) : upd f v x v = x := by simp [upd]
theorem upd_ne {α : Type} (f : ℕ → α) {u v : ℕ} (x : α) (h : u ≠ v) : upd f v x u = f u := by
  have : Nat.beq u v = false := by
    cases hh : Nat.beq u v with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true hh) h
  simp [upd, this]

theorem inv_upd {X : Ctx} {κ : ℕ → ℕ} {τ : ℕ → k} {η1 η2 : k} {env : ℕ → Ent} {dom : List ℕ}
    (hI : Inv X κ τ η1 η2 env dom) (v : ℕ) (x : Ent)
    (h : x.c = κ v ∧ x.m = X.M.getD (κ v) 0 ∧ τ v = (x.a : k) * η1 + (x.b : k) * η2) :
    Inv X κ τ η1 η2 (upd env v x) (v :: dom) := by
  intro u hu
  by_cases e : u = v
  · subst e; rw [upd_same]; exact h
  · rw [upd_ne _ _ e]; exact hI u ((List.mem_cons.mp hu).resolve_left e)

theorem ks_ok {X : Ctx} {κ : ℕ → ℕ} {τ : ℕ → k} {η1 η2 : k} {env : ℕ → Ent} {dom : List ℕ}
    (hI : Inv X κ τ η1 η2 env dom) (ks : List (ℕ × ℕ))
    (h : ∀ q ∈ ks, q.1 ∈ dom ∧ q.2 ∈ dom ∧ κ q.1 ≤ κ q.2) :
    ks.all (fun q => Nat.ble (env q.1).c (env q.2).c) = true := by
  rw [List.all_eq_true]
  intro q hq
  obtain ⟨h1, h2, h3⟩ := h q hq
  rw [(hI _ h1).1, (hI _ h2).1]
  exact Nat.ble_eq.mpr h3

theorem beq_t {a b : ℕ} (h : Nat.beq a b = true) : a = b := Nat.eq_of_beq_eq_true h

theorem run_sound (X : Ctx) (hXp : X.p = p) (hp : 1 ≤ p) (lf : (ℕ → Ent) → ℕ → ℕ → Bool)
    (κ : ℕ → ℕ) (τ : ℕ → k) (η1 η2 : k) (hη : ¬(η1 = 0 ∧ η2 = 0)) :
    ∀ (ops : List Op) (env : ℕ → Ent) (dom : List ℕ) (r1 r2 : ℕ),
      run X lf ops env (dom.map κ) r1 r2 = true → Good X κ τ η1 η2 ops dom →
      Inv X κ τ η1 η2 env dom → (r1 : k) * η1 + (r2 : k) * η2 = 0 →
      ∃ env' r1' r2', lf env' r1' r2' = true ∧ Inv X κ τ η1 η2 env' (doms ops dom) ∧
        (r1' : k) * η1 + (r2' : k) * η2 = 0 := by
  intro ops
  induction ops with
  | nil => intro env dom r1 r2 h _ hI hr; exact ⟨env, r1, r2, h, hI, hr⟩
  | cons op ops ih =>
    intro env dom r1 r2 h hG hI hr
    cases op with
    | C a b c =>
      obtain ⟨⟨ha, hb, hc, hL⟩, hG⟩ := hG
      simp only [run, frc_eq, hXp] at h
      obtain ⟨-, ma, ta⟩ := hI a ha
      obtain ⟨-, mb, tb⟩ := hI b hb
      obtain ⟨-, mc, tc⟩ := hI c hc
      have hl : ((lin p (env a).a (env b).a (env c).a (env a).m (env b).m (env c).m : ℕ) : k) * η1
          + ((lin p (env a).b (env b).b (env c).b (env a).m (env b).m (env c).m : ℕ) : k) * η2 = 0 := by
        rw [lin_cast hp, lin_cast hp, ma, mb, mc]
        unfold Lin mu at hL
        rw [ta, tb, tc] at hL
        linear_combination hL
      generalize lin p (env a).a (env b).a (env c).a (env a).m (env b).m (env c).m = l1 at *
      generalize lin p (env a).b (env b).b (env c).b (env a).m (env b).m (env c).m = l2 at *
      cases h1 : (Nat.beq l1 0 && Nat.beq l2 0) with
      | true => rw [h1] at h; exact ih _ _ _ _ h hG hI hr
      | false =>
        rw [h1] at h
        cases h2 : (Nat.beq r1 0 && Nat.beq r2 0) with
        | true => rw [h2] at h; exact ih _ _ _ _ h hG hI hl
        | false =>
          rw [h2] at h
          cases h3 : Nat.beq ((l1 * r2) % p) ((l2 * r1) % p) with
          | true => rw [h3] at h; exact ih _ _ _ _ h hG hI hr
          | false =>
            exfalso
            have hd : (l1 : k) * r2 - l2 * r1 ≠ 0 := by
              intro h0
              have : ((l1 * r2 : ℕ) : k) = ((l2 * r1 : ℕ) : k) := by push_cast; linear_combination h0
              rw [CharP.natCast_eq_natCast k p] at this
              have h4 : Nat.beq ((l1 * r2) % p) ((l2 * r1) % p) = true := by
                rw [Nat.beq_eq]; exact this
              rw [h3] at h4; exact absurd h4 (by simp)
            apply hη
            constructor
            · apply (mul_eq_zero.mp (?_ : ((l1 : k) * r2 - l2 * r1) * η1 = 0)).resolve_left hd
              linear_combination (r2 : k) * hl - (l2 : k) * hr
            · apply (mul_eq_zero.mp (?_ : ((l1 : k) * r2 - l2 * r1) * η2 = 0)).resolve_left hd
              linear_combination (l1 : k) * hr - (r1 : k) * hl
    | S v kd pu i ks =>
      obtain ⟨⟨hc, ht, hk⟩, hG⟩ := hG
      simp only [run, frc_eq] at h
      have h := List.all_eq_true.mp h (κ v) (cand_mem hc hI)
      have hI' := inv_upd hI v ⟨κ v, X.M.getD (κ v) 0, bif Nat.beq i 2 then 1 else 0,
        bif Nat.beq i 3 then 1 else 0⟩ ⟨rfl, rfl, by
          rw [ht]
          by_cases h2 : i = 2
          · subst h2; simp [Nat.beq]
          · by_cases h3 : i = 3
            · subst h3; simp [Nat.beq]
            · have e2 : Nat.beq i 2 = false := by
                cases hh : Nat.beq i 2 with
                | false => rfl
                | true => exact absurd (beq_t hh) h2
              have e3 : Nat.beq i 3 = false := by
                cases hh : Nat.beq i 3 with
                | false => rfl
                | true => exact absurd (beq_t hh) h3
              simp [h2, h3, e2, e3]⟩
      rw [ks_ok hI' ks hk] at h
      exact ih _ (v :: dom) _ _ h hG hI' hr
    | D v kd pu a b ks =>
      obtain ⟨⟨hc, ha, hb, hL, hne, hk⟩, hG⟩ := hG
      simp only [run, frc_eq, hXp] at h
      have h := List.all_eq_true.mp h (κ v) (cand_mem hc hI)
      obtain ⟨-, ma, ta⟩ := hI a ha
      obtain ⟨-, mb, tb⟩ := hI b hb
      generalize (X.iv.getD (env a).c []).getD (env b).c 0 = w at *
      cases h1 : Nat.beq ((w * ((env b).m + (p - 1) * (env a).m)) % p) 1 with
      | false =>
        rw [h1] at h
        exfalso; apply hne; unfold mu; rw [← ma, ← mb, beq_t h]
      | true =>
        rw [h1] at h
        have hw : (w : k) * (mu k X (κ b) - mu k X (κ a)) = 1 := by
          have := congrArg (Nat.cast : ℕ → k) (beq_t h1)
          rw [cmod] at this; push_cast [cpm (k := k) hp] at this
          unfold mu; rw [← ma, ← mb]; linear_combination this
        unfold Lin at hL
        have hI' := inv_upd hI v ⟨κ v, X.M.getD (κ v) 0, _, _⟩ ⟨rfl, rfl, (?_ : τ v =
          (((w * ((env a).a * (env b).m + (env b).a * X.M.getD (κ v) 0
          + (p - 1) * ((env a).a * X.M.getD (κ v) 0 + (env b).a * (env a).m))) % p : ℕ) : k) * η1 +
          (((w * ((env a).b * (env b).m + (env b).b * X.M.getD (κ v) 0
          + (p - 1) * ((env a).b * X.M.getD (κ v) 0 + (env b).b * (env a).m))) % p : ℕ) : k) * η2)⟩
        · rw [cond_true, ks_ok hI' ks hk] at h
          exact ih _ (v :: dom) _ _ h hG hI' hr
        · rw [cmod, cmod]; push_cast [cpm (k := k) hp]
          rw [ma, mb]
          change _ = (w : k) * (((env a).a : k) * mu k X (κ b) + ((env b).a : k) * mu k X (κ v) + -1 * (((env a).a : k) * mu k X (κ v) + ((env b).a : k) * mu k X (κ a))) * η1 + (w : k) * (((env a).b : k) * mu k X (κ b) + ((env b).b : k) * mu k X (κ v) + -1 * (((env a).b : k) * mu k X (κ v) + ((env b).b : k) * mu k X (κ a))) * η2
          rw [ta, tb] at hL
          linear_combination (-(w : k)) * hL - τ v * hw
end sound

section sound2
theorem testBit_sum (S : Finset ℕ) (i : ℕ) : (∑ j ∈ S, 2 ^ j).testBit i = true ↔ i ∈ S := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]

def tri (x y z : ℕ) : Finset ℕ := {x, y, z}
def Dis (x y z : ℕ) : Prop := x ≠ y ∧ x ≠ z ∧ y ≠ z

theorem sum_tri {x y z : ℕ} (h : Dis x y z) : ∑ j ∈ tri x y z, 2 ^ j = 2 ^ x + 2 ^ y + 2 ^ z := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold tri
  rw [Finset.sum_insert (by simp [h1, h2]), Finset.sum_insert (by simp [h3]), Finset.sum_singleton]; ring

def qs (q : Q4) : Finset ℕ := {q.a, q.b, q.c, q.d}
def WFq (q : Q4) : Prop := q.a < q.b ∧ q.b < q.c ∧ q.c < q.d ∧ q.k = 2 ^ q.a + 2 ^ q.b + 2 ^ q.c + 2 ^ q.d

theorem sum_qs {q : Q4} (h : WFq q) : ∑ j ∈ qs q, 2 ^ j = q.k := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold qs
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp; omega), Finset.sum_singleton, h4]; ring

theorem sup_sub {q : Q4} (h : WFq q) {x y z : ℕ} (hd : Dis x y z)
    (hs : sup (2 ^ x + 2 ^ y + 2 ^ z) q.k = true) : tri x y z ⊆ qs q := by
  have h1 : Nat.land q.k (2 ^ x + 2 ^ y + 2 ^ z) = 2 ^ x + 2 ^ y + 2 ^ z := beq_t hs
  intro i hi
  rw [← testBit_sum, sum_qs h]
  rw [← testBit_sum, sum_tri hd] at hi
  have h2 : (q.k &&& (2 ^ x + 2 ^ y + 2 ^ z)).testBit i = true := by
    change (Nat.land q.k (2 ^ x + 2 ^ y + 2 ^ z)).testBit i = true
    rw [h1]; exact hi
  rw [Nat.testBit_and, Bool.and_eq_true] at h2
  exact h2.1

theorem sub_sup {q : Q4} (h : WFq q) {x y z : ℕ} (hd : Dis x y z)
    (hs : tri x y z ⊆ qs q) : sup (2 ^ x + 2 ^ y + 2 ^ z) q.k = true := by
  have : (q.k &&& (2 ^ x + 2 ^ y + 2 ^ z)) = 2 ^ x + 2 ^ y + 2 ^ z := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    by_cases hi : (2 ^ x + 2 ^ y + 2 ^ z).testBit i = true
    · have h3 := hi
      rw [← sum_tri hd, testBit_sum] at h3
      have := hs h3
      rw [← testBit_sum, sum_qs h] at this
      rw [this, hi]; rfl
    · simp only [Bool.not_eq_true] at hi; rw [hi]; simp
  unfold sup
  rw [show Nat.land q.k (2 ^ x + 2 ^ y + 2 ^ z) = _ from this, Nat.beq_eq]

theorem bestT_mem (l : List Q4) : ∀ (ts : List ℕ) (b n : ℕ), bestT l ts b n = b ∨ bestT l ts b n ∈ ts := by
  intro ts
  induction ts with
  | nil => intro b n; left; rfl
  | cons t ts ih =>
    intro b n
    simp only [bestT, frc_eq]
    cases Nat.ble (cnt t l) n with
    | true => rcases ih b n with h | h
              · left; exact h
              · right; exact List.mem_cons_of_mem _ h
    | false => rcases ih t (cnt t l) with h | h
               · right; rw [cond_false, h]; exact List.mem_cons_self
               · right; exact List.mem_cons_of_mem _ h

def Sep (R : Finset (Finset ℕ)) : Prop :=
  ∀ S ∈ R, ∀ S' ∈ R, ∀ x y z, Dis x y z → tri x y z ⊆ S → tri x y z ⊆ S' → S = S'

theorem gre_sound : ∀ (n : ℕ) (l : List Q4), gre n l = true → (∀ q ∈ l, WFq q) →
    ∀ R : Finset (Finset ℕ), (∀ S ∈ R, ∃ q ∈ l, S = qs q) → Sep R → R.card ≤ n := by
  intro n
  induction n with
  | zero =>
    intro l h _ R hR _
    cases l with
    | nil =>
      rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro S hS; obtain ⟨q, hq, _⟩ := hR S hS; simp at hq
    | cons q l => simp [gre] at h
  | succ n ih =>
    intro l h hw R hR hs
    cases l with
    | nil =>
      have : R = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro S hS; obtain ⟨q, hq, _⟩ := hR S hS; simp at hq
      rw [this]; simp
    | cons q l =>
      simp only [gre, frc_eq] at h
      have ht : ∃ x y z, Dis x y z ∧ bestT (q :: l) (tms q) (2 ^ q.a + 2 ^ q.b + 2 ^ q.c) 0
          = 2 ^ x + 2 ^ y + 2 ^ z := by
        obtain ⟨h1, h2, h3, _⟩ := hw q List.mem_cons_self
        rcases bestT_mem (q :: l) (tms q) (2 ^ q.a + 2 ^ q.b + 2 ^ q.c) 0 with h | h
        · exact ⟨q.a, q.b, q.c, ⟨by omega, by omega, by omega⟩, h⟩
        · simp only [tms, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h | h | h
          · exact ⟨q.a, q.b, q.c, ⟨by omega, by omega, by omega⟩, h⟩
          · exact ⟨q.a, q.b, q.d, ⟨by omega, by omega, by omega⟩, h⟩
          · exact ⟨q.a, q.c, q.d, ⟨by omega, by omega, by omega⟩, h⟩
          · exact ⟨q.b, q.c, q.d, ⟨by omega, by omega, by omega⟩, h⟩
      obtain ⟨x, y, z, hd, ht⟩ := ht
      rw [ht] at h
      have h2 := ih _ h (fun r hr => hw r (List.mem_filter.mp hr).1) (R.filter fun S => ¬ tri x y z ⊆ S)
        (by
          intro S hS
          rw [Finset.mem_filter] at hS
          obtain ⟨r, hr, e⟩ := hR S hS.1
          refine ⟨r, List.mem_filter.mpr ⟨hr, ?_⟩, e⟩
          rw [Bool.not_eq_true', ← Bool.not_eq_true]
          intro hh; exact hS.2 (e ▸ sup_sub (hw r hr) hd hh))
        (by
          intro S hS S' hS'
          exact hs S (Finset.mem_filter.mp hS).1 S' (Finset.mem_filter.mp hS').1)
      have h1 : (R.filter fun S => tri x y z ⊆ S).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro S hS S' hS'
        rw [Finset.mem_filter] at hS hS'
        exact hs S hS.1 S' hS'.1 x y z hd hS.2 hS'.2
      have := Finset.card_filter_add_card_filter_not (s := R) (fun S => tri x y z ⊆ S)
      omega

theorem fin1_sound (p n : ℕ) (Q : List Q4) (Lx : List (ℕ × ℕ × ℕ)) (hard : (ℕ → ℕ) → Bool)
    (σ : ℕ → ℕ) (H : ℕ) (hw : ∀ q ∈ Q, WFq q)
    (hd : ∀ t ∈ Lx, Dis (σ t.1) (σ t.2.1) (σ t.2.2))
    (h : fin1 p n Q Lx hard σ H = true) (R : Finset (Finset ℕ)) (hs : Sep R)
    (hR : ∀ S ∈ R, (∃ q ∈ Q, zq p H q = true ∧ S = qs q) ∧
      ∀ t ∈ Lx, ¬ tri (σ t.1) (σ t.2.1) (σ t.2.2) ⊆ S) :
    hard σ = true ∨ R.card ≤ n := by
  unfold fin1 at h
  dsimp only at h
  generalize hl : Q.filter (fun q => zq p H q && !((Lx.map fun t =>
    2 ^ (σ t.1) + 2 ^ (σ t.2.1) + 2 ^ (σ t.2.2)).any fun t => sup t q.k)) = l at h
  have hlw : ∀ q ∈ l, WFq q := by
    intro q hq; rw [← hl] at hq; exact hw q (List.mem_filter.mp hq).1
  have hRl : ∀ S ∈ R, ∃ q ∈ l, S = qs q := by
    intro S hS
    obtain ⟨⟨q, hq, hz, e⟩, hn⟩ := hR S hS
    refine ⟨q, ?_, e⟩
    rw [← hl, List.mem_filter]
    refine ⟨hq, ?_⟩
    rw [hz, Bool.true_and, Bool.not_eq_true', ← Bool.not_eq_true, List.any_eq_true]
    rintro ⟨t, ht, hsu⟩
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    exact hn t' ht' (e ▸ sup_sub (hw q hq) (hd t' ht') hsu)
  rw [Bool.or_eq_true, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · right
    refine le_trans ?_ (Nat.ble_eq.mp h)
    have : R ⊆ (l.map qs).toFinset := by
      intro S hS
      obtain ⟨q, hq, e⟩ := hRl S hS
      rw [List.mem_toFinset, List.mem_map]; exact ⟨q, hq, e.symm⟩
    exact (Finset.card_le_card this).trans ((List.toFinset_card_le _).trans (by simp))
  · right; exact gre_sound n l h hlw R hRl hs
  · left; exact h

def enc (d : ℕ → ℕ) : ℕ := ∑ u ∈ Finset.range 12, d u * 2 ^ (20 * u)

theorem hget_enc (d : ℕ → ℕ) (hd : ∀ u, d u < 1048576) (u : ℕ) (hu : u < 12) : hget (enc d) u = d u := by
  unfold hget enc
  rw [Nat.shiftRight_eq_div_pow]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 := hd 0; have h1 := hd 1; have h2 := hd 2; have h3 := hd 3; have h4 := hd 4; have h5 := hd 5
  have h6 := hd 6; have h7 := hd 7; have h8 := hd 8; have h9 := hd 9; have h10 := hd 10; have h11 := hd 11
  interval_cases u <;> norm_num <;> omega

theorem enc_upd (d : ℕ → ℕ) (u x : ℕ) (hu : u < 12) (h0 : d u = 0) :
    enc (Function.update d u x) = enc d + x * 2 ^ (20 * u) := by
  unfold enc
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hu), ← Finset.add_sum_erase (Finset.range 12) (fun u => d u * 2 ^ (20 * u)) (Finset.mem_range.mpr hu)]
  simp only [Function.update_self, h0]
  rw [Finset.sum_congr rfl (g := fun u => d u * 2 ^ (20 * u))]
  · ring
  · intro w hw; rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]

theorem asgn_sound (X : Ctx) (env : ℕ → Ent) (r1 r2 : ℕ) (fn : (ℕ → ℕ) → ℕ → Bool)
    (hp0 : 0 < X.p) (hp : X.p ≤ 1048576) (σ : ℕ → ℕ) :
    ∀ (vs : List ℕ) (σ' : ℕ → ℕ) (us : List ℕ) (d : ℕ → ℕ),
      asgn X env r1 r2 fn vs σ' (enc d) us = true → (∀ u, d u < 1048576) →
      (∀ u, u ∉ us → d u = 0) →
      (∀ v ∈ vs, σ v ∈ X.pc.getD (env v).c [] ∧ σ v < 12 ∧ σ v ∉ us) → (vs.map σ).Nodup →
      ∃ σ'' d', fn σ'' (enc d') = true ∧ (∀ u, d' u < 1048576) ∧
        (∀ v ∈ vs, σ'' v = σ v ∧ d' (σ v) =
          ((env v).a * ((X.p - 1) * r2) + (env v).b * r1) * X.ys.getD (σ v) 0 % X.p) ∧
        (∀ w, w ∉ vs → σ'' w = σ' w) ∧ (∀ u, u ∉ vs.map σ → d' u = d u) := by
  intro vs
  induction vs with
  | nil => intro σ' us d h hd _ _ _; exact ⟨σ', d, h, hd, by simp, by simp, by simp⟩
  | cons v vs ih =>
    intro σ' us d h hd h0 hv hn
    simp only [asgn] at h
    obtain ⟨h1, h2, h3⟩ := hv v List.mem_cons_self
    have h := List.all_eq_true.mp h (σ v) h1
    have hc : us.contains (σ v) = false := by simpa using h3
    rw [hc, cond_false, frc_eq, ← enc_upd d _ _ h2 (h0 _ h3)] at h
    rw [List.map_cons, List.nodup_cons] at hn
    obtain ⟨σ'', d', f1, f2, f3, f4, f5⟩ := ih _ _ _ h
      (by intro u; by_cases e : u = σ v
          · subst e; rw [Function.update_self]; exact lt_of_lt_of_le (Nat.mod_lt _ hp0) hp
          · rw [Function.update_of_ne e]; exact hd u)
      (by intro u hu; rw [List.mem_cons, not_or] at hu; rw [Function.update_of_ne hu.1]; exact h0 u hu.2)
      (by intro w hw; obtain ⟨g1, g2, g3⟩ := hv w (List.mem_cons_of_mem _ hw)
          refine ⟨g1, g2, ?_⟩
          rw [List.mem_cons, not_or]; refine ⟨?_, g3⟩
          intro e; exact hn.1 (e ▸ List.mem_map_of_mem hw)) hn.2
    have hvn : v ∉ vs := fun hh => hn.1 (List.mem_map_of_mem hh)
    refine ⟨σ'', d', f1, f2, ?_, ?_, ?_⟩
    · intro w hw
      by_cases e : w = v
      · subst e
        refine ⟨by rw [f4 _ hvn, upd_same], ?_⟩
        rw [f5 _ hn.1, Function.update_self]
      · exact f3 w ((List.mem_cons.mp hw).resolve_left e)
    · intro w hw; rw [List.mem_cons, not_or] at hw
      rw [f4 _ hw.2, upd_ne _ _ hw.1]
    · intro u hu; rw [List.map_cons, List.mem_cons, not_or] at hu
      rw [f5 _ hu.2, Function.update_of_ne hu.1]

def mq (p : ℕ) (W : List (ℕ × ℕ × ℕ)) (t : ℕ × ℕ × ℕ × ℕ) : Q4 :=
  ⟨t.1, t.2.1, t.2.2.1, t.2.2.2, 2 ^ t.1 + 2 ^ t.2.1 + 2 ^ t.2.2.1 + 2 ^ t.2.2.2,
    det3 p (W.getD t.2.1 (0,0,0)) (W.getD t.2.2.1 (0,0,0)) (W.getD t.2.2.2 (0,0,0)),
    det3 p (W.getD t.1 (0,0,0)) (W.getD t.2.2.1 (0,0,0)) (W.getD t.2.2.2 (0,0,0)),
    det3 p (W.getD t.1 (0,0,0)) (W.getD t.2.1 (0,0,0)) (W.getD t.2.2.2 (0,0,0)),
    det3 p (W.getD t.1 (0,0,0)) (W.getD t.2.1 (0,0,0)) (W.getD t.2.2.1 (0,0,0))⟩

theorem mkQ_eq (p : ℕ) (W : List (ℕ × ℕ × ℕ)) (K : List Q4 → Bool) :
    ∀ (l : List (ℕ × ℕ × ℕ × ℕ)) (acc : List Q4), mkQ p W l acc K = K ((l.map (mq p W)).reverse ++ acc) := by
  intro l
  induction l with
  | nil => intro acc; rfl
  | cons t l ih =>
    intro acc
    obtain ⟨a, b, c, d⟩ := t
    simp only [mkQ, frc_eq]
    rw [ih]; simp [mq]
end sound2

section kth
variable {k : Type} [Field k] {p : ℕ} [CharP k p]

def dt (w : ℕ → k × k × k) (a b c : ℕ) : k :=
  (w a).1 * ((w b).2.1 * (w c).2.2) + (w a).2.1 * ((w b).2.2 * (w c).1) + (w a).2.2 * ((w b).1 * (w c).2.1)
  - ((w a).1 * ((w b).2.2 * (w c).2.1) + (w a).2.1 * ((w b).1 * (w c).2.2) + (w a).2.2 * ((w b).2.1 * (w c).1))

def d4 (w : ℕ → k × k × k) (h : ℕ → k) (a b c d : ℕ) : k :=
  h a * dt w b c d - h b * dt w a c d + h c * dt w a b d - h d * dt w a b c

def dot (l x : k × k × k) : k := l.1 * x.1 + l.2.1 * x.2.1 + l.2.2 * x.2.2

theorem d4_add (w : ℕ → k × k × k) (h h1 : ℕ → k) (l : k × k × k) (a b c d : ℕ)
    (ha : h a = h1 a + dot l (w a)) (hb : h b = h1 b + dot l (w b))
    (hc : h c = h1 c + dot l (w c)) (hd : h d = h1 d + dot l (w d)) :
    d4 w h a b c d = d4 w h1 a b c d := by
  unfold d4; rw [ha, hb, hc, hd]; unfold dt dot; ring

def wk (k : Type) [Field k] (W : List (ℕ × ℕ × ℕ)) (u : ℕ) : k × k × k :=
  (((W.getD u (0,0,0)).1 : ℕ), ((W.getD u (0,0,0)).2.1 : ℕ), ((W.getD u (0,0,0)).2.2 : ℕ))

theorem det3_cast (hp : 1 ≤ p) (W : List (ℕ × ℕ × ℕ)) (a b c : ℕ) :
    ((det3 p (W.getD a (0,0,0)) (W.getD b (0,0,0)) (W.getD c (0,0,0)) : ℕ) : k) = dt (wk k W) a b c := by
  unfold det3 dt wk; rw [cmod]; push_cast [cpm (k := k) hp]; ring

/-- semantic data of one projection from the point `e` -/
structure Pr (k : Type) [Field k] (w : ℕ → k × k × k) (X : Ctx) (cl : ℕ → ℕ) (e : ℕ) : Prop where
  ex : ∃ (A B : k × k × k) (c : k), c ≠ 0 ∧ dot A (w e) = 0 ∧ dot B (w e) = 0 ∧
    A.2.1 * B.2.2 - A.2.2 * B.2.1 = c * (w e).1 ∧ A.2.2 * B.1 - A.1 * B.2.2 = c * (w e).2.1 ∧
    A.1 * B.2.1 - A.2.1 * B.1 = c * (w e).2.2 ∧
    (∀ u, u < 12 → u ≠ e → ((X.ys.getD u 0 : ℕ) : k) = dot A (w u) ∧ ((X.ys.getD u 0 : ℕ) : k) ≠ 0 ∧
      mu k X (cl u) * ((X.ys.getD u 0 : ℕ) : k) = dot B (w u))
  ne : (w e).1 ≠ 0 ∨ (w e).2.1 ≠ 0 ∨ (w e).2.2 ≠ 0

def yk (k : Type) [Field k] (X : Ctx) (u : ℕ) : k := ((X.ys.getD u 0 : ℕ) : k)

theorem dte {w : ℕ → k × k × k} {X : Ctx} {cl : ℕ → ℕ} {e : ℕ} (P : Pr k w X cl e) :
    ∃ c : k, c ≠ 0 ∧ ∀ a b, a < 12 → b < 12 → a ≠ e → b ≠ e →
      c * dt w e a b = yk k X a * yk k X b * (mu k X (cl b) - mu k X (cl a)) := by
  obtain ⟨⟨A, B, c, hc, h1, h2, h3, h4, h5, h6⟩, _⟩ := P
  refine ⟨c, hc, ?_⟩
  intro a b ha hb hae hbe
  obtain ⟨a1, _, a3⟩ := h6 a ha hae
  obtain ⟨b1, _, b3⟩ := h6 b hb hbe
  have e1 : yk k X a * yk k X b * (mu k X (cl b) - mu k X (cl a)) =
      dot A (w a) * dot B (w b) - dot A (w b) * dot B (w a) := by
    unfold yk; rw [← a3, ← b3, ← a1, ← b1]; ring
  rw [e1]; unfold dt dot
  linear_combination (-( (w a).2.1 * (w b).2.2 - (w a).2.2 * (w b).2.1)) * h3
    + (-((w a).2.2 * (w b).1 - (w a).1 * (w b).2.2)) * h4
    + (-((w a).1 * (w b).2.1 - (w a).2.1 * (w b).1)) * h5

theorem lin_of_d4 {w : ℕ → k × k × k} {X : Ctx} {cl : ℕ → ℕ} {e : ℕ} (P : Pr k w X cl e)
    (h H : ℕ → k) (l : k × k × k) (he : h e = dot l (w e))
    (hh : ∀ u, u < 12 → u ≠ e → h u = yk k X u * H u + dot l (w u))
    {a b c : ℕ} (ha : a < 12) (hb : b < 12) (hc : c < 12) (hae : a ≠ e) (hbe : b ≠ e) (hce : c ≠ e)
    (h0 : d4 w h e a b c = 0) :
    Lin (H a) (H b) (H c) (mu k X (cl a)) (mu k X (cl b)) (mu k X (cl c)) := by
  obtain ⟨κ, hκ, hd⟩ := dte P
  have hy : ∀ u, u < 12 → u ≠ e → yk k X u ≠ 0 := by
    obtain ⟨⟨A, B, c, hc, h1, h2, h3, h4, h5, h6⟩, _⟩ := P
    intro u hu hue; exact (h6 u hu hue).2.1
  rw [d4_add w h (fun u => if u = e then 0 else yk k X u * H u) l e a b c
    (by simp [he]) (by simp [hae, hh a ha hae]) (by simp [hbe, hh b hb hbe]) (by simp [hce, hh c hc hce])] at h0
  unfold d4 at h0
  simp only [if_neg hae, if_neg hbe, if_neg hce, if_true] at h0
  have q1 := hd b c hb hc hbe hce
  have q2 := hd a c ha hc hae hce
  have q3 := hd a b ha hb hae hbe
  have : yk k X a * yk k X b * yk k X c * ((H a) * (mu k X (cl b) - mu k X (cl c)) + (H b) * (mu k X (cl c) - mu k X (cl a)) + (H c) * (mu k X (cl a) - mu k X (cl b))) = 0 := by
    linear_combination κ * h0 + (yk k X a * H a) * q1 - (yk k X b * H b) * q2 + (yk k X c * H c) * q3
  unfold Lin
  exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (mul_ne_zero (hy a ha hae) (hy b hb hbe)) (hy c hc hce))

theorem gauge {w : ℕ → k × k × k} {X : Ctx} {cl : ℕ → ℕ} {e : ℕ} (P : Pr k w X cl e)
    (h : ℕ → k) (u1 u2 : ℕ) (hm : mu k X (cl u1) ≠ mu k X (cl u2)) :
    ∃ (H : ℕ → k) (l : k × k × k), h e = dot l (w e) ∧
      (∀ u, u < 12 → u ≠ e → h u = yk k X u * H u + dot l (w u)) ∧ H u1 = 0 ∧ H u2 = 0 := by
  obtain ⟨⟨A, B, c, hc, h1, h2, h3, h4, h5, h6⟩, hne⟩ := P
  have : ∃ l : k × k × k, h e = dot l (w e) := by
    rcases hne with hn | hn | hn
    · exact ⟨(h e / (w e).1, 0, 0), by unfold dot; field_simp; ring⟩
    · exact ⟨(0, h e / (w e).2.1, 0), by unfold dot; field_simp; ring⟩
    · exact ⟨(0, 0, h e / (w e).2.2), by unfold dot; field_simp; ring⟩
  obtain ⟨l, hl⟩ := this
  let H0 : ℕ → k := fun u => (h u - dot l (w u)) / yk k X u
  have hs : mu k X (cl u2) - mu k X (cl u1) ≠ 0 := sub_ne_zero.mpr (Ne.symm hm)
  let β := (H0 u2 - H0 u1) / (mu k X (cl u2) - mu k X (cl u1))
  let α := H0 u1 - β * mu k X (cl u1)
  refine ⟨fun u => H0 u - α - β * mu k X (cl u),
    (l.1 + α * A.1 + β * B.1, l.2.1 + α * A.2.1 + β * B.2.1, l.2.2 + α * A.2.2 + β * B.2.2), ?_, ?_, ?_, ?_⟩
  · unfold dot at hl h1 h2 ⊢; linear_combination hl - α * h1 - β * h2
  · intro u hu hue
    obtain ⟨a1, a2, a3⟩ := h6 u hu hue
    have e0 : yk k X u * H0 u = h u - dot l (w u) := by
      change yk k X u * ((h u - dot l (w u)) / yk k X u) = _
      rw [mul_div_cancel₀]; exact a2
    unfold dot at a1 a3 e0 ⊢
    change yk k X u = _ at a1
    change mu k X (cl u) * yk k X u = _ at a3
    linear_combination -e0 + α * a1 + β * a3
  · change H0 u1 - (H0 u1 - β * mu k X (cl u1)) - β * mu k X (cl u1) = 0; ring
  · change H0 u2 - (H0 u1 - β * mu k X (cl u1)) - β * mu k X (cl u2) = 0
    have : β * (mu k X (cl u2) - mu k X (cl u1)) = H0 u2 - H0 u1 := div_mul_cancel₀ _ hs
    linear_combination -this

/-! ### well-formed programs -/
def isT (T : List (ℕ × ℕ × ℕ)) (a b c : ℕ) : Prop := ∃ t ∈ T, tri t.1 t.2.1 t.2.2 = tri a b c
instance (T : List (ℕ × ℕ × ℕ)) (a b c : ℕ) : Decidable (isT T a b c) := by unfold isT; infer_instance

def wfc (T : List (ℕ × ℕ × ℕ)) (j kd pu v : ℕ) (dom : List ℕ) : Prop :=
  match kd with
  | 0 => (∃ u ∈ List.range 12, isT T j u v) ∧ ∀ u ∈ dom, ¬ isT T j u v
  | 1 => (¬ ∃ u ∈ List.range 12, isT T j u v)
  | _ => pu ∈ dom ∧ isT T j v pu
instance (T : List (ℕ × ℕ × ℕ)) (j kd pu v : ℕ) (dom : List ℕ) : Decidable (wfc T j kd pu v dom) := by
  unfold wfc; split <;> infer_instance

def wf (T : List (ℕ × ℕ × ℕ)) (j : ℕ) (K : List (ℕ × ℕ)) (sd : List ℕ) : List Op → List ℕ → Prop
  | [], _ => True
  | .C a b c :: ops, dom => (a ∈ dom ∧ b ∈ dom ∧ c ∈ dom ∧ isT T a b c) ∧ wf T j K sd ops dom
  | .S v kd pu i ks :: ops, dom => (v < 12 ∧ v ≠ j ∧ v ∉ dom ∧ wfc T j kd pu v dom ∧ i < 4 ∧ sd.getD i 0 = v ∧
      ∀ q ∈ ks, q ∈ K ∧ q.1 ∈ v :: dom ∧ q.2 ∈ v :: dom) ∧ wf T j K sd ops (v :: dom)
  | .D v kd pu a b ks :: ops, dom => (v < 12 ∧ v ≠ j ∧ v ∉ dom ∧ wfc T j kd pu v dom ∧ a ∈ dom ∧ b ∈ dom ∧ isT T a b v ∧
      ∀ q ∈ ks, q ∈ K ∧ q.1 ∈ v :: dom ∧ q.2 ∈ v :: dom) ∧ wf T j K sd ops (v :: dom)

instance wfd (T : List (ℕ × ℕ × ℕ)) (j : ℕ) (K : List (ℕ × ℕ)) (sd : List ℕ) :
    ∀ (ops : List Op) (dom : List ℕ), Decidable (wf T j K sd ops dom)
  | [], _ => isTrue trivial
  | .C a b c :: ops, dom => by
      haveI := wfd T j K sd ops dom; unfold wf; infer_instance
  | .S v kd pu i ks :: ops, dom => by
      haveI := wfd T j K sd ops (v :: dom); unfold wf; infer_instance
  | .D v kd pu a b ks :: ops, dom => by
      haveI := wfd T j K sd ops (v :: dom); unfold wf; infer_instance

structure KF (T : List (ℕ × ℕ × ℕ)) (j : ℕ) (X : Ctx) (κ : ℕ → ℕ) : Prop where
  k1 : ∀ u v, u < 12 → v < 12 → isT T j u v → κ u = κ v
  k2 : ∀ u v, u < 12 → v < 12 → u ≠ j → v ≠ j → u ≠ v → κ u = κ v → isT T j u v
  k3 : ∀ v, v < 12 → v ≠ j → (∃ u ∈ List.range 12, isT T j u v) → κ v < X.nd
  k4 : ∀ v, v < 12 → v ≠ j → (¬ ∃ u ∈ List.range 12, isT T j u v) → X.nd ≤ κ v ∧ κ v < X.nc

theorem cand_of {T : List (ℕ × ℕ × ℕ)} {j : ℕ} {X : Ctx} {κ : ℕ → ℕ} (F : KF T j X κ)
    {kd pu v : ℕ} {dom : List ℕ} (hd : ∀ u ∈ dom, u < 12 ∧ u ≠ j) (hv : v < 12) (hj : v ≠ j) (hn : v ∉ dom)
    (h : wfc T j kd pu v dom) : Cand X kd pu κ dom v := by
  unfold wfc at h; unfold Cand
  split at h
  · refine ⟨F.k3 v hv hj h.1, ?_⟩
    intro u hu he
    exact h.2 u hu (F.k2 u v (hd u hu).1 hv (hd u hu).2 hj (fun e => hn (e ▸ hu)) he)
  · obtain ⟨g1, g2⟩ := F.k4 v hv hj h
    refine ⟨g1, g2, ?_⟩
    intro u hu he
    exact h ⟨u, List.mem_range.mpr (hd u hu).1, F.k2 u v (hd u hu).1 hv (hd u hu).2 hj (fun e => hn (e ▸ hu)) he⟩
  · exact ⟨h.1, F.k1 v pu hv (hd pu h.1).1 h.2⟩

theorem good_of {T : List (ℕ × ℕ × ℕ)} {j : ℕ} {X : Ctx} {κ : ℕ → ℕ} (F : KF T j X κ)
    (K : List (ℕ × ℕ)) (hK : ∀ q ∈ K, κ q.1 ≤ κ q.2) (sd : List ℕ) (τ : ℕ → k)
    (h0 : τ (sd.getD 0 0) = 0) (h1 : τ (sd.getD 1 0) = 0)
    (hL : ∀ a b c, a < 12 → b < 12 → c < 12 → a ≠ j → b ≠ j → c ≠ j → isT T a b c →
      Lin (τ a) (τ b) (τ c) (mu k X (κ a)) (mu k X (κ b)) (mu k X (κ c)) ∧ mu k X (κ a) ≠ mu k X (κ b)) :
    ∀ (ops : List Op) (dom : List ℕ), wf T j K sd ops dom → (∀ u ∈ dom, u < 12 ∧ u ≠ j) →
      Good X κ τ (τ (sd.getD 2 0)) (τ (sd.getD 3 0)) ops dom := by
  intro ops
  induction ops with
  | nil => intro _ _ _; trivial
  | cons op ops ih =>
    intro dom hw hd
    cases op with
    | C a b c =>
      obtain ⟨⟨ha, hb, hc, ht⟩, hw⟩ := hw
      exact ⟨⟨ha, hb, hc, (hL a b c (hd a ha).1 (hd b hb).1 (hd c hc).1 (hd a ha).2 (hd b hb).2 (hd c hc).2 ht).1⟩, ih dom hw hd⟩
    | S v kd pu i ks =>
      obtain ⟨⟨hv, hj, hn, hc, hi, hs, hk⟩, hw⟩ := hw
      refine ⟨⟨cand_of F hd hv hj hn hc, ?_, fun q hq => ⟨(hk q hq).2.1, (hk q hq).2.2, hK q (hk q hq).1⟩⟩,
        ih _ hw (by intro u hu; rcases List.mem_cons.mp hu with e | e
                    · subst e; exact ⟨hv, hj⟩
                    · exact hd u e)⟩
      rw [← hs]
      interval_cases i
      · rw [h0]; simp
      · rw [h1]; simp
      · simp
      · simp
    | D v kd pu a b ks =>
      obtain ⟨⟨hv, hj, hn, hc, ha, hb, ht, hk⟩, hw⟩ := hw
      have := hL a b v (hd a ha).1 (hd b hb).1 hv (hd a ha).2 (hd b hb).2 hj ht
      exact ⟨⟨cand_of F hd hv hj hn hc, ha, hb, this.1, this.2, fun q hq => ⟨(hk q hq).2.1, (hk q hq).2.2, hK q (hk q hq).1⟩⟩,
        ih _ hw (by intro u hu; rcases List.mem_cons.mp hu with e | e
                    · subst e; exact ⟨hv, hj⟩
                    · exact hd u e)⟩

theorem zero_prop (X : Ctx) (κ : ℕ → ℕ) (τ : ℕ → k) : ∀ (ops : List Op) (dom : List ℕ),
    Good X κ τ 0 0 ops dom → (∀ v ∈ dom, τ v = 0) → ∀ v ∈ doms ops dom, τ v = 0 := by
  intro ops
  induction ops with
  | nil => intro dom _ h; exact h
  | cons op ops ih =>
    intro dom hG h
    cases op with
    | C a b c => exact ih dom hG.2 h
    | S v kd pu i ks =>
      apply ih _ hG.2
      intro u hu; rcases List.mem_cons.mp hu with e | e
      · subst e; rw [hG.1.2.1]; simp
      · exact h u e
    | D v kd pu a b ks =>
      apply ih _ hG.2
      intro u hu; rcases List.mem_cons.mp hu with e | e
      · subst e
        obtain ⟨⟨_, ha, hb, hL, hne, _⟩, _⟩ := hG
        unfold Lin at hL
        rw [h a ha, h b hb] at hL
        apply (mul_eq_zero.mp (?_ : τ u * (mu k X (κ a) - mu k X (κ b)) = 0)).resolve_right (sub_ne_zero.mpr hne)
        linear_combination hL
      · exact h u e
end kth

section kth2
variable {k : Type} [Field k] {p : ℕ} [CharP k p]

def PgOK (T : List (ℕ × ℕ × ℕ)) (G : Pg) (K : List (ℕ × ℕ)) (sd : List ℕ) : Prop :=
  wf T G.j K sd G.ops [] ∧ G.lb = doms G.ops [] ∧ G.lb.Nodup ∧ G.j < 12 ∧
  (∀ v ∈ List.range 12, v ≠ G.j → v ∈ G.lb) ∧ (∀ v ∈ G.lb, v < 12 ∧ v ≠ G.j) ∧
  (∀ t ∈ G.lx, t ∈ T ∧ t.1 ∈ G.lb ∧ t.2.1 ∈ G.lb ∧ t.2.2 ∈ G.lb ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) ∧
  sd.getD 0 0 ∈ G.lb ∧ sd.getD 1 0 ∈ G.lb ∧
  ∃ c ∈ G.lb, isT T (sd.getD 0 0) (sd.getD 1 0) c
instance (T : List (ℕ × ℕ × ℕ)) (G : Pg) (K : List (ℕ × ℕ)) (sd : List ℕ) : Decidable (PgOK T G K sd) := by
  unfold PgOK; infer_instance

theorem surj12 (σ : ℕ → ℕ) (j e : ℕ) (hj : j < 12) (he : e < 12)
    (h : ∀ v, v < 12 → v ≠ j → σ v < 12 ∧ σ v ≠ e)
    (hi : ∀ u v, u < 12 → v < 12 → σ u = σ v → u = v) (u : ℕ) (hu : u < 12) (hue : u ≠ e) :
    ∃ v, v < 12 ∧ v ≠ j ∧ σ v = u := by
  have h1 : ((Finset.range 12).erase j).image σ = (Finset.range 12).erase e := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      rw [Finset.mem_erase, Finset.mem_range] at hv ⊢
      exact ⟨(h v hv.2 hv.1).2, (h v hv.2 hv.1).1⟩
    · rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem (Finset.mem_range.mpr hj),
        Finset.card_erase_of_mem (Finset.mem_range.mpr he)]
      intro a ha b hb hab
      simp only [Finset.coe_erase, Finset.coe_range, Set.mem_diff, Set.mem_Iio] at ha hb
      exact hi a b ha.1 hb.1 hab
  have h2 : u ∈ ((Finset.range 12).erase j).image σ := by
    rw [h1, Finset.mem_erase, Finset.mem_range]; exact ⟨hue, hu⟩
  obtain ⟨v, hv, e⟩ := Finset.mem_image.mp h2
  rw [Finset.mem_erase, Finset.mem_range] at hv
  exact ⟨v, hv.2, hv.1, e⟩

theorem kmain (T : List (ℕ × ℕ × ℕ)) (W : List (ℕ × ℕ × ℕ)) (X : Ctx) (hXp : X.p = p) (hp1 : 1 ≤ p)
    (hp2 : p ≤ 1048576) (cl : ℕ → ℕ) (e : ℕ) (he : e < 12) (P : Pr k (wk k W) X cl e)
    (hpc : ∀ u, u < 12 → u ≠ e → u ∈ X.pc.getD (cl u) [])
    (h : ℕ → k) (hnt : ¬ ∃ l, ∀ u, u < 12 → h u = dot l (wk k W u))
    (G : Pg) (K : List (ℕ × ℕ)) (sd : List ℕ) (hG : PgOK T G K sd) (σ : ℕ → ℕ) (hj : σ G.j = 12)
    (hσ : ∀ v, v < 12 → v ≠ G.j → σ v < 12 ∧ σ v ≠ e)
    (hi : ∀ u v, u < 12 → v < 12 → σ u = σ v → u = v)
    (F : KF T G.j X (fun v => cl (σ v))) (hK : ∀ q ∈ K, cl (σ q.1) ≤ cl (σ q.2))
    (hz : ∀ a b c, a < 12 → b < 12 → c < 12 → a ≠ G.j → b ≠ G.j → c ≠ G.j → isT T a b c →
      d4 (wk k W) h e (σ a) (σ b) (σ c) = 0 ∧ dt (wk k W) e (σ a) (σ b) ≠ 0)
    (Q : List Q4) (hQ : ∀ q ∈ Q, WFq q) (n : ℕ) (hard : (ℕ → ℕ) → Bool)
    (hc : chk X G Q n hard = true) :
    ∃ σ'' : ℕ → ℕ, (∀ v, v < 12 → σ'' v = σ v) ∧ (hard σ'' = true ∨
      ∀ R : Finset (Finset ℕ), Sep R → (∀ S ∈ R, (∃ t : ℕ × ℕ × ℕ × ℕ, mq p W t ∈ Q ∧ S = qs (mq p W t) ∧
        (t.1 < 12 ∧ t.1 ≠ e) ∧ (t.2.1 < 12 ∧ t.2.1 ≠ e) ∧ (t.2.2.1 < 12 ∧ t.2.2.1 ≠ e) ∧
        (t.2.2.2 < 12 ∧ t.2.2.2 ≠ e) ∧
        d4 (wk k W) h t.1 t.2.1 t.2.2.1 t.2.2.2 = 0) ∧
        ∀ t ∈ G.lx, ¬ tri (σ t.1) (σ t.2.1) (σ t.2.2) ⊆ S) → R.card ≤ n) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, c0, g10, g11⟩ := hG
  have hdist : ∀ a b, a < 12 → b < 12 → a ≠ G.j → b ≠ G.j → dt (wk k W) e (σ a) (σ b) ≠ 0 →
      mu k X (cl (σ a)) ≠ mu k X (cl (σ b)) := by
    intro a b ha hb haj hbj hd
    obtain ⟨c, hc, hdd⟩ := dte P
    intro hm
    have := hdd (σ a) (σ b) (hσ a ha haj).1 (hσ b hb hbj).1 (hσ a ha haj).2 (hσ b hb hbj).2
    rw [hm, sub_self, mul_zero] at this
    exact (mul_ne_zero hc hd) this
  obtain ⟨s0a, s0b⟩ := g6 _ g8
  obtain ⟨s1a, s1b⟩ := g6 _ g9
  obtain ⟨c0a, c0b⟩ := g6 _ g10
  obtain ⟨H, l, hl1, hl2, hH1, hH2⟩ := gauge P h (σ (sd.getD 0 0)) (σ (sd.getD 1 0))
    (hdist _ _ s0a s1a s0b s1b (hz _ _ _ s0a s1a c0a s0b s1b c0b g11).2)
  have hGood := good_of (k := k) F K hK sd (fun v => H (σ v)) hH1 hH2 (by
    intro a b c ha hb hc haj hbj hcj ht
    obtain ⟨z1, z2⟩ := hz a b c ha hb hc haj hbj hcj ht
    exact ⟨lin_of_d4 P h H l hl1 hl2 (hσ a ha haj).1 (hσ b hb hbj).1 (hσ c hc hcj).1
      (hσ a ha haj).2 (hσ b hb hbj).2 (hσ c hc hcj).2 z1, hdist a b ha hb haj hbj z2⟩) G.ops [] g1 (by simp)
  have hsur := surj12 σ G.j e g4 he hσ hi
  have hη : ¬ (H (σ (sd.getD 2 0)) = 0 ∧ H (σ (sd.getD 3 0)) = 0) := by
    rintro ⟨z1, z2⟩
    try dsimp only at hGood
    rw [z1, z2] at hGood
    have hz0 := zero_prop X _ _ G.ops [] hGood (by simp)
    rw [← g2] at hz0
    apply hnt
    refine ⟨l, ?_⟩
    intro u hu
    by_cases hue : u = e
    · rw [hue]; exact hl1
    · obtain ⟨v, hv, hvj, rfl⟩ := hsur u hu hue
      rw [hl2 _ hu hue, hz0 v (g5 v (List.mem_range.mpr hv) hvj)]; ring
  unfold chk at hc
  obtain ⟨env, r1, r2, hf, hInv, hr⟩ := run_sound X hXp hp1 _ (fun v => cl (σ v)) (fun v => H (σ v)) _ _ hη
    G.ops e0 [] 0 0 hc hGood (by intro v hv; simp at hv) (by simp)
  rw [← g2] at hInv
  try dsimp only at hInv hr hη
  generalize H (σ (sd.getD 2 0)) = η1 at *
  generalize H (σ (sd.getD 3 0)) = η2 at *
  rw [hXp] at hf
  have hr0 : ¬ ((r1 : k) = 0 ∧ (r2 : k) = 0) := by
    rintro ⟨z1, z2⟩
    rw [CharP.cast_eq_zero_iff k p] at z1 z2
    rw [Nat.mod_eq_zero_of_dvd z1, Nat.mod_eq_zero_of_dvd z2] at hf
    simp [Nat.beq] at hf
  have hf2 : asgn X env r1 r2 (fin1 p n Q G.lx hard) G.lb (upd (fun _ => 0) G.j 12) 0 [] = true := by
    cases hb : (Nat.beq (r1 % p) 0 && Nat.beq (r2 % p) 0) with
    | true => rw [hb] at hf; simp at hf
    | false => rw [hb] at hf; exact hf
  obtain ⟨ζ, hζ1, hζ2⟩ : ∃ ζ : k, η1 = -(r2 : k) * ζ ∧ η2 = (r1 : k) * ζ := by
    by_cases h1 : (r1 : k) = 0
    · have h2 : (r2 : k) ≠ 0 := fun h2 => hr0 ⟨h1, h2⟩
      refine ⟨-η1 / r2, by field_simp, ?_⟩
      rw [h1, zero_mul, zero_add] at hr
      rw [h1, zero_mul]; exact (mul_eq_zero.mp hr).resolve_left h2
    · refine ⟨η2 / r1, ?_, by field_simp⟩
      field_simp; linear_combination hr
  have hζ : ζ ≠ 0 := by
    intro h0; apply hη; rw [hζ1, hζ2, h0]; simp
  have he0 : (0 : ℕ) = enc (fun _ => 0) := by unfold enc; simp
  rw [he0] at hf2
  obtain ⟨σ'', d, f1, f2, f3, f4, _⟩ := asgn_sound X env r1 r2 _ (by omega) (by omega) σ G.lb _ [] _ hf2
    (by intro u; norm_num) (by intro u _; rfl)
    (by intro v hv
        obtain ⟨v1, v2⟩ := g6 v hv
        obtain ⟨w1, w2⟩ := hσ v v1 v2
        rw [(hInv v hv).1]
        exact ⟨hpc _ w1 w2, w1, by simp⟩)
    (by rw [List.nodup_map_iff_inj_on g3]
        intro a ha b hb hab
        exact hi a b (g6 a ha).1 (g6 b hb).1 hab)
  have hag : ∀ v, v < 12 → σ'' v = σ v := by
    intro v hv
    by_cases hvj : v = G.j
    · subst hvj
      rw [f4 _ (fun hh => (g6 _ hh).2 rfl), upd_same, hj]
    · exact (f3 v (g5 v (List.mem_range.mpr hv) hvj)).1
  have hd : ∀ u, u < 12 → u ≠ e → yk k X u * H u = ζ * (d u : k) := by
    intro u hu hue
    obtain ⟨v, hv, hvj, rfl⟩ := hsur u hu hue
    have hvb := g5 v (List.mem_range.mpr hv) hvj
    rw [(f3 v hvb).2, hXp, cmod]
    push_cast [cpm (k := k) hp1]
    have hiv := (hInv v hvb).2.2
    try dsimp only at hiv
    rw [hiv, hζ1, hζ2]
    unfold yk; ring
  refine ⟨σ'', hag, ?_⟩
  by_cases hh : hard σ'' = true
  · left; exact hh
  right
  intro R hs hR
  refine (fin1_sound p n Q G.lx hard σ'' (enc d) hQ ?_ f1 R hs ?_).resolve_left hh
  · intro t ht
    obtain ⟨_, a, b, c, n1, n2, n3⟩ := g7 t ht
    rw [hag _ (g6 _ a).1, hag _ (g6 _ b).1, hag _ (g6 _ c).1]
    exact ⟨fun h => n1 (hi _ _ (g6 _ a).1 (g6 _ b).1 h), fun h => n2 (hi _ _ (g6 _ a).1 (g6 _ c).1 h),
      fun h => n3 (hi _ _ (g6 _ b).1 (g6 _ c).1 h)⟩
  · intro S hS
    obtain ⟨⟨t, q1, q2, ⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩, q3⟩, hn⟩ := hR S hS
    refine ⟨⟨mq p W t, q1, ?_, q2⟩, ?_⟩
    · unfold zq
      rw [Nat.beq_eq]
      apply Nat.mod_eq_zero_of_dvd
      rw [← CharP.cast_eq_zero_iff k p]
      simp only [mq]
      rw [hget_enc d f2 _ a1, hget_enc d f2 _ b1, hget_enc d f2 _ c1, hget_enc d f2 _ d1]
      push_cast [cpm (k := k) hp1]
      rw [det3_cast hp1, det3_cast hp1, det3_cast hp1, det3_cast hp1]
      rw [d4_add (wk k W) h (fun u => ζ * (d u : k)) l _ _ _ _
        (by rw [hl2 _ a1 a2, hd _ a1 a2]) (by rw [hl2 _ b1 b2, hd _ b1 b2])
        (by rw [hl2 _ c1 c2, hd _ c1 c2]) (by rw [hl2 _ d1 d2, hd _ d1 d2])] at q3
      unfold d4 at q3
      apply (mul_eq_zero.mp (?_ : ζ * _ = 0)).resolve_left hζ
      linear_combination q3
    · intro t ht
      obtain ⟨_, a, b, c, _⟩ := g7 t ht
      rw [hag _ (g6 _ a).1, hag _ (g6 _ b).1, hag _ (g6 _ c).1]
      exact hn t ht
end kth2

section poly
abbrev Mon := ℕ × ℕ × ℤ
abbrev Poly := List Mon
variable {R : Type} [CommRing R]
def ev (f : Poly) (s t : R) : R := (f.map fun m => (m.2.2 : R) * s ^ m.1 * t ^ m.2.1).sum

theorem ev_nil (s t : R) : ev [] s t = 0 := rfl
theorem ev_cons (m : Mon) (f : Poly) (s t : R) :
    ev (m :: f) s t = (m.2.2 : R) * s ^ m.1 * t ^ m.2.1 + ev f s t := by simp [ev]

def ins (m : Mon) : Poly → Poly
  | [] => [m]
  | n :: f => bif Nat.beq m.1 n.1 && Nat.beq m.2.1 n.2.1 then (n.1, n.2.1, m.2.2 + n.2.2) :: f else n :: ins m f

theorem ev_ins (m : Mon) (f : Poly) (s t : R) : ev (ins m f) s t = (m.2.2 : R) * s ^ m.1 * t ^ m.2.1 + ev f s t := by
  induction f with
  | nil => simp [ins, ev]
  | cons n f ih =>
    unfold ins
    cases h : (Nat.beq m.1 n.1 && Nat.beq m.2.1 n.2.1) with
    | true =>
      rw [Bool.and_eq_true] at h
      rw [cond_true, ev_cons, ev_cons, Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2]
      push_cast; ring
    | false => rw [cond_false, ev_cons, ih, ev_cons]; ring

def padd (f g : Poly) : Poly := f.foldr ins g
theorem ev_add (f g : Poly) (s t : R) : ev (padd f g) s t = ev f s t + ev g s t := by
  induction f with
  | nil => simp [padd, ev]
  | cons m f ih => 
    change ev (ins m (padd f g)) s t = _
    rw [ev_ins, ih, ev_cons]; ring

def smul (m : Mon) (f : Poly) : Poly := f.map fun n => (m.1 + n.1, m.2.1 + n.2.1, m.2.2 * n.2.2)
theorem ev_smul (m : Mon) (f : Poly) (s t : R) : ev (smul m f) s t = (m.2.2 : R) * s ^ m.1 * t ^ m.2.1 * ev f s t := by
  induction f with
  | nil => simp [smul, ev]
  | cons n f ih =>
    change ev ((m.1 + n.1, m.2.1 + n.2.1, m.2.2 * n.2.2) :: smul m f) s t = _
    rw [ev_cons, ih, ev_cons]; push_cast; ring

def pmul (f g : Poly) : Poly := f.foldr (fun m a => padd (smul m g) a) []
theorem ev_mul (f g : Poly) (s t : R) : ev (pmul f g) s t = ev f s t * ev g s t := by
  induction f with
  | nil => simp [pmul, ev]
  | cons m f ih =>
    change ev (padd (smul m g) (pmul f g)) s t = _
    rw [ev_add, ev_smul, ih, ev_cons]; ring

def pneg (f : Poly) : Poly := smul (0, 0, -1) f
theorem ev_neg (f : Poly) (s t : R) : ev (pneg f) s t = - ev f s t := by
  unfold pneg; rw [ev_smul]; simp

/-- equal modulo `p` (`p = 0`: equal) -/
def peq (p : ℕ) (f g : Poly) : Bool := (padd f (pneg g)).all fun m => decide ((p : ℤ) ∣ m.2.2)

theorem ev_zero_of (p : ℕ) (hp : (p : R) = 0) (f : Poly) (h : ∀ m ∈ f, (p : ℤ) ∣ m.2.2) (s t : R) : ev f s t = 0 := by
  induction f with
  | nil => rfl
  | cons m f ih =>
    rw [ev_cons, ih (fun n hn => h n (List.mem_cons_of_mem _ hn))]
    obtain ⟨c, hc⟩ := h m List.mem_cons_self
    rw [hc]; push_cast; rw [hp]; ring

theorem ev_eq (p : ℕ) (hp : (p : R) = 0) (f g : Poly) (h : peq p f g = true) (s t : R) : ev f s t = ev g s t := by
  have := ev_zero_of p hp (padd f (pneg g)) (by
    intro m hm; exact of_decide_eq_true (List.all_eq_true.mp h m hm)) s t
  rw [ev_add, ev_neg] at this
  linear_combination this

theorem ev_map {S : Type} [CommRing S] (φ : R →+* S) (f : Poly) (s t : R) : φ (ev f s t) = ev f (φ s) (φ t) := by
  induction f with
  | nil => simp [ev]
  | cons m f ih => rw [ev_cons, ev_cons, map_add, ih]; simp

abbrev P3 := Poly × Poly × Poly
def ev3 (W : P3) (s t : R) : R × R × R := (ev W.1 s t, ev W.2.1 s t, ev W.2.2 s t)

def dtP (a b c : P3) : Poly :=
  padd (padd (pmul a.1 (pmul b.2.1 c.2.2)) (padd (pmul a.2.1 (pmul b.2.2 c.1)) (pmul a.2.2 (pmul b.1 c.2.1))))
    (pneg (padd (pmul a.1 (pmul b.2.2 c.2.1)) (padd (pmul a.2.1 (pmul b.1 c.2.2)) (pmul a.2.2 (pmul b.2.1 c.1)))))

def dv (a b c : R × R × R) : R :=
  a.1 * (b.2.1 * c.2.2) + a.2.1 * (b.2.2 * c.1) + a.2.2 * (b.1 * c.2.1)
  - (a.1 * (b.2.2 * c.2.1) + a.2.1 * (b.1 * c.2.2) + a.2.2 * (b.2.1 * c.1))

theorem ev_dtP (a b c : P3) (s t : R) : ev (dtP a b c) s t = dv (ev3 a s t) (ev3 b s t) (ev3 c s t) := by
  unfold dtP dv ev3; simp only [ev_add, ev_neg, ev_mul]; ring

def crP (a b : P3) : P3 :=
  (padd (pmul a.2.1 b.2.2) (pneg (pmul a.2.2 b.2.1)), padd (pmul a.2.2 b.1) (pneg (pmul a.1 b.2.2)),
   padd (pmul a.1 b.2.1) (pneg (pmul a.2.1 b.1)))
def cr (a b : R × R × R) : R × R × R :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1)
theorem ev_crP (a b : P3) (s t : R) : ev3 (crP a b) s t = cr (ev3 a s t) (ev3 b s t) := by
  unfold crP cr ev3; simp only [ev_add, ev_neg, ev_mul, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

def sc (c : R) (a : R × R × R) : R × R × R := (c * a.1, c * a.2.1, c * a.2.2)
end poly

section nf
/-- representatives -/
def Rep (w0 : ℕ → ℝ × ℝ × ℝ) (u : ℕ) (v : ℝ × ℝ × ℝ) : Prop := ∃ c : ℝ, c ≠ 0 ∧ w0 u = sc c v

theorem dv_sc (a b c : ℝ × ℝ × ℝ) (x y z : ℝ) : dv (sc x a) (sc y b) (sc z c) = x * y * z * dv a b c := by
  unfold dv sc; ring

theorem rep_dv {w0 : ℕ → ℝ × ℝ × ℝ} {a b c : ℕ} {va vb vc : ℝ × ℝ × ℝ}
    (ha : Rep w0 a va) (hb : Rep w0 b vb) (hc : Rep w0 c vc) :
    dv (w0 a) (w0 b) (w0 c) = 0 ↔ dv va vb vc = 0 := by
  obtain ⟨x, hx, ea⟩ := ha; obtain ⟨y, hy, eb⟩ := hb; obtain ⟨z, hz, ec⟩ := hc
  rw [ea, eb, ec, dv_sc]
  constructor
  · intro h; exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero hx hy) hz)
  · intro h; rw [h, mul_zero]

theorem par_of_cr (u v : ℝ × ℝ × ℝ) (h : cr u v = 0) (hv : v ≠ 0) : ∃ c : ℝ, u = sc c v := by
  obtain ⟨u1, u2, u3⟩ := u; obtain ⟨v1, v2, v3⟩ := v
  simp only [cr, Prod.mk_eq_zero] at h
  obtain ⟨h1, h2, h3⟩ := h
  simp only [ne_eq, Prod.mk_eq_zero, not_and_or] at hv
  unfold sc
  rcases hv with hv | hv | hv
  · refine ⟨u1 / v1, ?_⟩
    simp only [Prod.mk.injEq]
    refine ⟨by field_simp, ?_, ?_⟩
    · field_simp; linear_combination -h3
    · field_simp; linear_combination h2
  · refine ⟨u2 / v2, ?_⟩
    simp only [Prod.mk.injEq]
    refine ⟨?_, by field_simp, ?_⟩
    · field_simp; linear_combination h3
    · field_simp; linear_combination -h1
  · refine ⟨u3 / v3, ?_⟩
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, by field_simp⟩
    · field_simp; linear_combination -h2
    · field_simp; linear_combination h1

/-- intersection of two lines -/
theorem meet {w0 : ℕ → ℝ × ℝ × ℝ} {u a b c d : ℕ} {va vb vc vd vu : ℝ × ℝ × ℝ} {f : ℝ}
    (ha : Rep w0 a va) (hb : Rep w0 b vb) (hc : Rep w0 c vc) (hd : Rep w0 d vd)
    (h1 : dv (w0 u) (w0 a) (w0 b) = 0) (h2 : dv (w0 u) (w0 c) (w0 d) = 0)
    (n1 : dv (w0 a) (w0 b) (w0 c) ≠ 0) (n2 : dv (w0 c) (w0 d) (w0 a) ≠ 0)
    (n3 : dv (w0 u) (w0 a) (w0 c) ≠ 0)
    (hf : cr (cr va vb) (cr vc vd) = sc f vu) : Rep w0 u vu := by
  rw [ne_eq, rep_dv ha hb hc] at n1
  rw [ne_eq, rep_dv hc hd ha] at n2
  have hu : Rep w0 u (w0 u) := ⟨1, one_ne_zero, by unfold sc; simp⟩
  rw [rep_dv hu ha hb] at h1
  rw [rep_dv hu hc hd] at h2
  unfold Rep
  generalize w0 u = U at *
  have hU : U ≠ 0 := by
    intro h; apply n3; rw [h]; unfold dv; simp
  have hc0 : cr U (sc f vu) = 0 := by
    rw [← hf]
    unfold dv at h1 h2
    unfold cr
    simp only [Prod.mk_eq_zero]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (va.2.1 * vb.2.2 - va.2.2 * vb.2.1) * h2 - (vc.2.1 * vd.2.2 - vc.2.2 * vd.2.1) * h1
    · linear_combination (va.2.2 * vb.1 - va.1 * vb.2.2) * h2 - (vc.2.2 * vd.1 - vc.1 * vd.2.2) * h1
    · linear_combination (va.1 * vb.2.1 - va.2.1 * vb.1) * h2 - (vc.1 * vd.2.1 - vc.2.1 * vd.1) * h1
  have hne : sc f vu ≠ 0 := by
    rw [← hf]
    intro h
    unfold cr at h
    simp only [Prod.mk_eq_zero] at h
    obtain ⟨g1, g2, g3⟩ := h
    have : dv va vb vc * dv vc vd va = 0 := by
      unfold dv
      linear_combination (vc.2.1 * va.2.2 - vc.2.2 * va.2.1) * g1 + (vc.2.2 * va.1 - vc.1 * va.2.2) * g2 + (vc.1 * va.2.1 - vc.2.1 * va.1) * g3
    exact (mul_ne_zero n1 n2) this
  obtain ⟨c, hc⟩ := par_of_cr U (sc f vu) hc0 hne
  refine ⟨c * f, ?_, ?_⟩
  · intro h0
    apply hU; rw [hc]
    rcases mul_eq_zero.mp h0 with h | h
    · rw [h]; unfold sc; simp
    · rw [h]; unfold sc; simp
  · rw [hc]; unfold sc; simp only [Prod.mk.injEq]; refine ⟨by ring, by ring, by ring⟩

/-- a free point on a line -/
theorem onl {w0 : ℕ → ℝ × ℝ × ℝ} {u a b c : ℕ} {va vb : ℝ × ℝ × ℝ}
    (ha : Rep w0 a va) (hb : Rep w0 b vb)
    (h1 : dv (w0 u) (w0 a) (w0 b) = 0) (n1 : dv (w0 a) (w0 b) (w0 c) ≠ 0)
    (n2 : dv (w0 u) (w0 b) (w0 c) ≠ 0) :
    ∃ s : ℝ, Rep w0 u (va.1 + s * vb.1, va.2.1 + s * vb.2.1, va.2.2 + s * vb.2.2) := by
  obtain ⟨x, hx, ea⟩ := ha; obtain ⟨y, hy, eb⟩ := hb
  unfold Rep
  generalize w0 u = U at *
  generalize w0 c = C at *
  let D := dv (w0 a) (w0 b) C
  let α := dv U (w0 b) C / D
  let β := dv (w0 a) U C / D
  have hU : U = (α * (w0 a).1 + β * (w0 b).1, α * (w0 a).2.1 + β * (w0 b).2.1, α * (w0 a).2.2 + β * (w0 b).2.2) := by
    have hD : D ≠ 0 := n1
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change U.1 = dv U (w0 b) C / D * _ + dv (w0 a) U C / D * _
      field_simp; change U.1 * dv (w0 a) (w0 b) C = _
      unfold dv at h1 ⊢; linear_combination C.1 * h1
    · change U.2.1 = dv U (w0 b) C / D * _ + dv (w0 a) U C / D * _
      field_simp; change U.2.1 * dv (w0 a) (w0 b) C = _
      unfold dv at h1 ⊢; linear_combination C.2.1 * h1
    · change U.2.2 = dv U (w0 b) C / D * _ + dv (w0 a) U C / D * _
      field_simp; change U.2.2 * dv (w0 a) (w0 b) C = _
      unfold dv at h1 ⊢; linear_combination C.2.2 * h1
  have hα : α ≠ 0 := div_ne_zero n2 n1
  refine ⟨β * y / (α * x), α * x, mul_ne_zero hα hx, ?_⟩
  rw [hU, ea, eb]; unfold sc
  simp only [Prod.mk.injEq]
  refine ⟨by field_simp, by field_simp, by field_simp⟩
end nf

section place
theorem place (p : ℕ) (hp : p.Prime) (s t : ℝ) (lc c4 c3 c2 c1 c0 a : ℤ) (hlc : ¬ (p : ℤ) ∣ lc)
    (ht : (lc : ℝ) * t ^ 5 = c4 * t ^ 4 + c3 * t ^ 3 + c2 * t ^ 2 + c1 * t + c0)
    (ha : ¬ (p : ℤ) ∣ a) (g : Poly) (hs : (a : ℝ) * s = ev g 0 t) (h : ℕ → ℝ) (hh : ∃ u, u < 12 ∧ h u ≠ 0) :
    ∃ (k : Type) (_ : Field k) (_ : CharP k p) (B : Subring ℝ) (φ : B →+* k) (s' t' : B) (h' : ℕ → B) (c : ℝ),
      c ≠ 0 ∧ (s' : ℝ) = s ∧ (t' : ℝ) = t ∧ (∀ u, u < 12 → (h' u : ℝ) = c * h u) ∧ ∃ u, u < 12 ∧ φ (h' u) ≠ 0 := by
  let A : Subring ℝ := (Int.castRingHom ℝ).range
  let P : A := ⟨((p : ℤ) : ℝ), ⟨(p : ℤ), rfl⟩⟩
  have hI : Ideal.span {P} ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_span_singleton']
    rintro ⟨⟨_, ⟨n, rfl⟩⟩, hn⟩
    have h1 : ((n : ℤ) : ℝ) * ((p : ℤ) : ℝ) = 1 := congrArg Subtype.val hn
    have h2 : n * (p : ℤ) = 1 := by exact_mod_cast h1
    have h3 : (p : ℤ) ∣ 1 := ⟨n, by linarith⟩
    have h4 : p ∣ 1 := by exact_mod_cast h3
    exact hp.one_lt.ne' (Nat.dvd_one.mp h4)
  obtain ⟨B, hB1, hB2⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.span {P}) hI
  have hpn : ((p : ℤ) : ℝ) ∈ B.nonunits := hB2 ⟨P, Ideal.subset_span rfl, rfl⟩
  let φ : B →+* IsLocalRing.ResidueField B := IsLocalRing.residue B
  have hφ0 : ∀ x : B, (x : ℝ) ∈ B.nonunits → φ x = 0 := by
    intro x hx
    rw [IsLocalRing.residue_eq_zero_iff]
    exact ValuationSubring.coe_mem_nonunits_iff.mp hx
  have hpk : ((p : ℕ) : IsLocalRing.ResidueField B) = 0 := by
    have := hφ0 ((p : ℤ) : B) (by push_cast; push_cast at hpn; exact hpn)
    rw [map_intCast] at this; exact_mod_cast this
  haveI hc : CharP (IsLocalRing.ResidueField B) p := (CharP.charP_iff_prime_eq_zero hp).mpr hpk
  have hint : ∀ n : ℤ, ((n : ℤ) : IsLocalRing.ResidueField B) = 0 → (p : ℤ) ∣ n := fun n hn =>
    (CharP.intCast_eq_zero_iff (IsLocalRing.ResidueField B) p n).mp hn
  have htB : t ∈ B := by
    by_contra htn
    have hxB : t⁻¹ ∈ B := (B.mem_or_inv_mem t).resolve_left htn
    have ht0 : t ≠ 0 := by rintro rfl; exact htn (zero_mem B)
    have hxn : t⁻¹ ∈ B.nonunits := by
      rw [ValuationSubring.inv_mem_nonunits_iff]; first | exact Or.inr htn | exact Or.inl htn
    have h0 := hφ0 ⟨t⁻¹, hxB⟩ hxn
    have he : ((lc : ℤ) : B) = c4 * ⟨t⁻¹, hxB⟩ + c3 * ⟨t⁻¹, hxB⟩ ^ 2 + c2 * ⟨t⁻¹, hxB⟩ ^ 3
        + c1 * ⟨t⁻¹, hxB⟩ ^ 4 + c0 * ⟨t⁻¹, hxB⟩ ^ 5 := by
      apply Subtype.ext; push_cast
      field_simp
      linear_combination ht
    have := congrArg φ he
    simp only [map_add, map_mul, map_pow, map_intCast, h0] at this
    exact hlc (hint lc (by rw [this]; ring))
  have hau : IsUnit ((a : ℤ) : B) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    intro h0
    have h1 : φ ((a : ℤ) : B) = 0 := h0
    rw [map_intCast] at h1; exact ha (hint a h1)
  obtain ⟨v, hv⟩ := hau
  have ha0 : (a : ℝ) ≠ 0 := by
    intro h0; apply ha
    have : a = 0 := by exact_mod_cast h0
    rw [this]; exact dvd_zero _
  obtain ⟨u0, hu0, hmax⟩ := Finset.exists_max_image (Finset.range 12) (fun u => B.valuation (h u)) ⟨0, by simp⟩
  have hne : h u0 ≠ 0 := by
    intro h0
    obtain ⟨u, hu, hn⟩ := hh
    have := hmax u (Finset.mem_range.mpr hu)
    rw [h0, map_zero, le_zero_iff, map_eq_zero] at this
    exact hn this
  have hmem : ∀ u, u < 12 → (h u0)⁻¹ * h u ∈ B := by
    intro u hu
    rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀]
    have := hmax u (Finset.mem_range.mpr hu)
    have hv0 : B.valuation (h u0) ≠ 0 := by rw [ne_eq, map_eq_zero]; exact hne
    calc (B.valuation (h u0))⁻¹ * B.valuation (h u) ≤ (B.valuation (h u0))⁻¹ * B.valuation (h u0) :=
          mul_le_mul_right this _
      _ = 1 := inv_mul_cancel₀ hv0
  let t' : B := ⟨t, htB⟩
  let s' : B := ((v⁻¹ : Bˣ) : B) * ev g 0 t'
  refine ⟨IsLocalRing.ResidueField B, inferInstance, hc, B.toSubring, φ, s', t',
    fun u => if hu : u < 12 then ⟨(h u0)⁻¹ * h u, hmem u hu⟩ else 0, (h u0)⁻¹, inv_ne_zero hne, ?_, rfl, ?_, ?_⟩
  · have e1 : ((a : ℤ) : B) * s' = ev g 0 t' := by
      change _ * (_ * _) = _
      rw [← hv, ← mul_assoc, Units.mul_inv, one_mul]
    have e2 := congrArg (B.subtype) e1
    rw [map_mul, ev_map, map_intCast, map_zero] at e2
    have e3 : (a : ℝ) * (s' : ℝ) = ev g 0 t := e2
    exact mul_left_cancel₀ ha0 (e3.trans hs.symm)
  · intro u hu; simp only [dif_pos hu]
  · refine ⟨u0, Finset.mem_range.mp hu0, ?_⟩
    have hu0' := Finset.mem_range.mp hu0
    simp only [dif_pos hu0']
    have : (⟨(h u0)⁻¹ * h u0, hmem u0 hu0'⟩ : B) = 1 := Subtype.ext (inv_mul_cancel₀ hne)
    rw [this, map_one]; exact one_ne_zero
end place

section frame
open Matrix
def DzF (q : ℕ → Fin 4 → ℝ) (a b c d : ℕ) : Prop :=
  ∃ n : Fin 4 → ℝ, n ≠ 0 ∧ q a ⬝ᵥ n = 0 ∧ q b ⬝ᵥ n = 0 ∧ q c ⬝ᵥ n = 0 ∧ q d ⬝ᵥ n = 0

def rows (q : ℕ → Fin 4 → ℝ) (a b c d : ℕ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![q a, q b, q c, q d]

theorem dzF_iff (q : ℕ → Fin 4 → ℝ) (a b c d : ℕ) : DzF q a b c d ↔ (rows q a b c d).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  unfold DzF
  constructor
  · rintro ⟨n, hn, h1, h2, h3, h4⟩
    refine ⟨n, hn, ?_⟩
    funext i; fin_cases i
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  · rintro ⟨n, hn, h⟩
    exact ⟨n, hn, congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3⟩

theorem dzF_tr (q : ℕ → Fin 4 → ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : M.det ≠ 0) (a b c d : ℕ) :
    DzF (fun u => M *ᵥ q u) a b c d ↔ DzF q a b c d := by
  rw [dzF_iff, dzF_iff]
  have : rows (fun u => M *ᵥ q u) a b c d = rows q a b c d * Mᵀ := by
    ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> simp [rows, Matrix.mulVec, dotProduct, mul_comm]
  rw [this, Matrix.det_mul, Matrix.det_transpose, mul_eq_zero]
  exact ⟨fun h => h.resolve_right hM, Or.inl⟩

theorem det4e (r : ℕ → Fin 4 → ℝ) (a b c d : ℕ) : (rows r a b c d).det =
    - d4 (fun u => (r u 0, r u 1, r u 2)) (fun u => r u 3) a b c d := by
  unfold d4 dt
  simp [rows, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

theorem frame (q : ℕ → Fin 4 → ℝ) (a b c d j : ℕ) (h1 : ¬ DzF q a b c j) (h2 : ¬ DzF q a b d j)
    (h3 : ¬ DzF q a c d j) (h4 : ¬ DzF q b c d j) :
    ∃ (w : ℕ → ℝ × ℝ × ℝ) (h : ℕ → ℝ), (∀ x y z u, DzF q x y z u ↔ d4 w h x y z u = 0) ∧
      w j = (0, 0, 0) ∧ h j = 1 ∧ (∃ x, x ≠ 0 ∧ w a = (x, 0, 0)) ∧ (∃ x, x ≠ 0 ∧ w b = (0, x, 0)) ∧
      (∃ x, x ≠ 0 ∧ w c = (0, 0, x)) ∧ w d = (1, 1, 1) ∧ h a = 0 ∧ h b = 0 ∧ h c = 0 := by
  let A := (rows q a b c j)ᵀ
  have hA : IsUnit A.det := by
    rw [Matrix.det_transpose, isUnit_iff_ne_zero, ne_eq, ← dzF_iff]; exact h1
  let r : ℕ → Fin 4 → ℝ := fun u => A⁻¹ *ᵥ q u
  have hr : ∀ x y z u, DzF r x y z u ↔ DzF q x y z u := fun x y z u =>
    dzF_tr q A⁻¹ (Matrix.isUnit_nonsing_inv_det A hA).ne_zero x y z u
  have hcol : ∀ i : Fin 4, A⁻¹ *ᵥ ((rows q a b c j) i) = Pi.single i 1 := by
    intro i
    have : (rows q a b c j) i = A *ᵥ (Pi.single i 1) := by
      rw [Matrix.mulVec_single_one]; rfl
    rw [this, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec]
  have ra : r a = Pi.single 0 1 := hcol 0
  have rb : r b = Pi.single 1 1 := hcol 1
  have rc : r c = Pi.single 2 1 := hcol 2
  have rj : r j = Pi.single 3 1 := hcol 3
  rw [← hr, dzF_iff, det4e] at h2 h3 h4
  simp [d4, dt, ra, rb, rc, rj] at h2 h3 h4
  refine ⟨fun u => (r u 0 / r d 0, r u 1 / r d 1, r u 2 / r d 2), fun u => r u 3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z u
    rw [← hr, dzF_iff, det4e]
    have : d4 (fun u => (r u 0, r u 1, r u 2)) (fun u => r u 3) x y z u = r d 0 * r d 1 * r d 2 *
        d4 (fun u => (r u 0 / r d 0, r u 1 / r d 1, r u 2 / r d 2)) (fun u => r u 3) x y z u := by
      unfold d4 dt; field_simp
    rw [this, neg_eq_zero, mul_eq_zero]
    exact ⟨fun h => h.resolve_left (mul_ne_zero (mul_ne_zero h4 h3) h2), Or.inr⟩
  · simp [rj]
  · simp [rj]
  · exact ⟨1 / r d 0, one_div_ne_zero h4, by simp [ra]⟩
  · exact ⟨1 / r d 1, one_div_ne_zero h3, by simp [rb]⟩
  · exact ⟨1 / r d 2, one_div_ne_zero h2, by simp [rc]⟩
  · simp [div_self h4, div_self h3, div_self h2]
  · simp [ra]
  · simp [rb]
  · simp [rc]
end frame

section chain
def cov (T : List (ℕ × ℕ × ℕ)) (a b c : ℕ) : Prop :=
  (a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧ ∃ t ∈ T, 2 ≤ (tri t.1 t.2.1 t.2.2 ∩ tri a b c).card ∧ tri t.1 t.2.1 t.2.2 ≠ tri a b c
instance (T : List (ℕ × ℕ × ℕ)) (a b c : ℕ) : Decidable (cov T a b c) := by unfold cov; infer_instance

/-- u, a, b, c, d, f -/
abbrev XS := ℕ × ℕ × ℕ × ℕ × ℕ × Poly
abbrev WL := List P3
def gW (W : WL) (u : ℕ) : P3 := W.getD u ([], [], [])

def okX (T : List (ℕ × ℕ × ℕ)) (W : WL) (L : List ℕ) (x : XS) : Prop :=
  match x with
  | (u, a, b, c, d, f) => (a ∈ L ∧ b ∈ L ∧ c ∈ L ∧ d ∈ L) ∧ isT T u a b ∧ isT T u c d ∧ cov T a b c ∧ cov T c d a ∧
    cov T u a c ∧ (peq 0 (crP (crP (gW W a) (gW W b)) (crP (gW W c) (gW W d))).1 (pmul f (gW W u).1) = true ∧
    peq 0 (crP (crP (gW W a) (gW W b)) (crP (gW W c) (gW W d))).2.1 (pmul f (gW W u).2.1) = true ∧
    peq 0 (crP (crP (gW W a) (gW W b)) (crP (gW W c) (gW W d))).2.2 (pmul f (gW W u).2.2) = true)
instance (T : List (ℕ × ℕ × ℕ)) (W : WL) (L : List ℕ) (x : XS) : Decidable (okX T W L x) := by
  unfold okX; infer_instance

def okS (T : List (ℕ × ℕ × ℕ)) (W : WL) : List XS → List ℕ → Prop
  | [], _ => True
  | x :: xs, L => okX T W L x ∧ okS T W xs (x.1 :: L)
instance okSd (T : List (ℕ × ℕ × ℕ)) (W : WL) : ∀ (xs : List XS) (L : List ℕ), Decidable (okS T W xs L)
  | [], _ => isTrue trivial
  | x :: xs, L => by haveI := okSd T W xs (x.1 :: L); unfold okS; infer_instance

def ext (xs : List XS) (L : List ℕ) : List ℕ := xs.foldl (fun L x => x.1 :: L) L

def Known (w0 : ℕ → ℝ × ℝ × ℝ) (W : WL) (L : List ℕ) (s t : ℝ) : Prop :=
  ∀ u ∈ L, Rep w0 u (ev3 (gW W u) s t)

structure Rl (T : List (ℕ × ℕ × ℕ)) (w0 : ℕ → ℝ × ℝ × ℝ) : Prop where
  z : ∀ a b c, isT T a b c → dv (w0 a) (w0 b) (w0 c) = 0
  n : ∀ a b c, a < 12 → b < 12 → c < 12 → cov T a b c → dv (w0 a) (w0 b) (w0 c) ≠ 0

theorem chain {T : List (ℕ × ℕ × ℕ)} {w0 : ℕ → ℝ × ℝ × ℝ} (F : Rl T w0) (W : WL) (s t : ℝ) :
    ∀ (xs : List XS) (L : List ℕ), okS T W xs L → (∀ u ∈ ext xs L, u < 12) → Known w0 W L s t →
      Known w0 W (ext xs L) s t := by
  intro xs
  induction xs with
  | nil => intro L _ _ h; exact h
  | cons x xs ih =>
    intro L hx hl h
    obtain ⟨u, a, b, c, d, f⟩ := x
    obtain ⟨⟨⟨ha, hb, hc, hd⟩, h1, h2, h3, h4, h5, e1, e2, e3⟩, hx⟩ := hx
    have hmem : ∀ (ys : List XS) (M : List ℕ), ∀ v ∈ M, v ∈ ext ys M := by
      intro ys
      induction ys with
      | nil => intro M v hv; exact hv
      | cons y ys ih2 => intro M v hv; exact ih2 _ v (List.mem_cons_of_mem _ hv)
    have hlt : ∀ v ∈ u :: L, v < 12 := fun v hv => hl v (hmem xs (u :: L) v hv)
    have la := hlt a (List.mem_cons_of_mem _ ha)
    have lb := hlt b (List.mem_cons_of_mem _ hb)
    have lc := hlt c (List.mem_cons_of_mem _ hc)
    have ld := hlt d (List.mem_cons_of_mem _ hd)
    have lu := hlt u List.mem_cons_self
    apply ih (u :: L) hx hl
    intro v hv
    rcases List.mem_cons.mp hv with e | e
    · subst e
      refine meet (f := ev f s t) (h a ha) (h b hb) (h c hc) (h d hd) (F.z _ _ _ h1) (F.z _ _ _ h2)
        (F.n _ _ _ la lb lc h3) (F.n _ _ _ lc ld la h4) (F.n _ _ _ lu la lc h5) ?_
      rw [← ev_crP, ← ev_crP, ← ev_crP]
      unfold ev3 sc
      dsimp only
      rw [← ev_mul, ← ev_mul, ← ev_mul]
      have h0 : ((0 : ℕ) : ℝ) = 0 := Nat.cast_zero
      rw [ev_eq 0 h0 _ _ e1, ev_eq 0 h0 _ _ e2, ev_eq 0 h0 _ _ e3]
    · exact h v e

def noS (f : Poly) : Prop := ∀ m ∈ f, m.1 = 0
def noT (f : Poly) : Prop := ∀ m ∈ f, m.2.1 = 0
instance (f : Poly) : Decidable (noS f) := by unfold noS; infer_instance
instance (f : Poly) : Decidable (noT f) := by unfold noT; infer_instance

theorem ev_noS {R : Type} [CommRing R] (f : Poly) (h : noS f) (s s' t : R) : ev f s t = ev f s' t := by
  induction f with
  | nil => rfl
  | cons m f ih =>
    rw [ev_cons, ev_cons, ih (fun n hn => h n (List.mem_cons_of_mem _ hn)), h m List.mem_cons_self]; simp
theorem ev_noT {R : Type} [CommRing R] (f : Poly) (h : noT f) (s t t' : R) : ev f s t = ev f s t' := by
  induction f with
  | nil => rfl
  | cons m f ih =>
    rw [ev_cons, ev_cons, ih (fun n hn => h n (List.mem_cons_of_mem _ hn)), h m List.mem_cons_self]; simp

def noS3 (W : WL) (L : List ℕ) : Prop := ∀ u ∈ L, noS (gW W u).1 ∧ noS (gW W u).2.1 ∧ noS (gW W u).2.2
def noT3 (W : WL) (L : List ℕ) : Prop := ∀ u ∈ L, noT (gW W u).1 ∧ noT (gW W u).2.1 ∧ noT (gW W u).2.2
instance (W : WL) (L : List ℕ) : Decidable (noS3 W L) := by unfold noS3; infer_instance
instance (W : WL) (L : List ℕ) : Decidable (noT3 W L) := by unfold noT3; infer_instance

/-- the point u = a + v b, with a witness c -/
def okP (T : List (ℕ × ℕ × ℕ)) (W : WL) (L : List ℕ) (v : Poly) (x : ℕ × ℕ × ℕ × ℕ) : Prop :=
  match x with
  | (u, a, b, c) => (u < 12 ∧ a < 12 ∧ b < 12 ∧ c < 12) ∧ a ∈ L ∧ b ∈ L ∧ isT T u a b ∧ cov T a b c ∧ cov T u b c ∧
    peq 0 (padd (gW W a).1 (pmul v (gW W b).1)) (gW W u).1 = true ∧
    peq 0 (padd (gW W a).2.1 (pmul v (gW W b).2.1)) (gW W u).2.1 = true ∧
    peq 0 (padd (gW W a).2.2 (pmul v (gW W b).2.2)) (gW W u).2.2 = true
instance (T : List (ℕ × ℕ × ℕ)) (W : WL) (L : List ℕ) (v : Poly) (x : ℕ × ℕ × ℕ × ℕ) : Decidable (okP T W L v x) := by
  unfold okP; infer_instance

theorem stepP {T : List (ℕ × ℕ × ℕ)} {w0 : ℕ → ℝ × ℝ × ℝ} (F : Rl T w0) (W : WL) (L : List ℕ) (v : Poly)
    (x : ℕ × ℕ × ℕ × ℕ) (hx : okP T W L v x) (s t : ℝ) (h : Known w0 W L s t) :
    ∃ z : ℝ, ∀ s' t', Known w0 W L s' t' → (∀ u ∈ L, ev3 (gW W u) s' t' = ev3 (gW W u) s t) →
      ev v s' t' = z → Known w0 W (x.1 :: L) s' t' := by
  obtain ⟨u, a, b, c⟩ := x
  obtain ⟨⟨lu, la, lb, lc⟩, ha, hb, h1, h2, h3, e1, e2, e3⟩ := hx
  obtain ⟨z, hz⟩ := onl (h a ha) (h b hb) (F.z _ _ _ h1) (F.n _ _ _ la lb lc h2) (F.n _ _ _ lu lb lc h3)
  refine ⟨z, ?_⟩
  intro s' t' hk he hv w hw
  rcases List.mem_cons.mp hw with e | e
  · subst e
    rw [← he a ha, ← he b hb, ← hv] at hz
    have h0 : ((0 : ℕ) : ℝ) = 0 := Nat.cast_zero
    have g1 := ev_eq 0 h0 _ _ e1 s' t'
    have g2 := ev_eq 0 h0 _ _ e2 s' t'
    have g3 := ev_eq 0 h0 _ _ e3 s' t'
    rw [ev_add, ev_mul] at g1 g2 g3
    change Rep w0 w (ev (gW W w).1 s' t', ev (gW W w).2.1 s' t', ev (gW W w).2.2 s' t')
    rw [← g1, ← g2, ← g3]; exact hz
  · exact hk w e

/-- polynomial certificate: sum a_k * det_k = r * prod f_l -/
structure Cert where
  A : List (Poly × (ℕ × ℕ × ℕ))
  r : Poly
  fs : List ((ℕ × ℕ × ℕ) × Poly × Poly)

def dW (W : WL) (t : ℕ × ℕ × ℕ) : Poly := dtP (gW W t.1) (gW W t.2.1) (gW W t.2.2)
def comb (W : WL) (A : List (Poly × (ℕ × ℕ × ℕ))) : Poly := A.foldr (fun x a => padd (pmul x.1 (dW W x.2)) a) []
def prodF (fs : List ((ℕ × ℕ × ℕ) × Poly × Poly)) : Poly := fs.foldr (fun x a => pmul x.2.1 a) [(0, 0, 1)]

def okC (T : List (ℕ × ℕ × ℕ)) (W : WL) (c : Cert) : Prop :=
  (∀ x ∈ c.A, isT T x.2.1 x.2.2.1 x.2.2.2 ∧ x.2.1 < 12 ∧ x.2.2.1 < 12 ∧ x.2.2.2 < 12) ∧
  (∀ x ∈ c.fs, (x.1.1 < 12 ∧ x.1.2.1 < 12 ∧ x.1.2.2 < 12) ∧ cov T x.1.1 x.1.2.1 x.1.2.2 ∧
    peq 0 (pmul x.2.1 x.2.2) (dW W x.1) = true) ∧
  peq 0 (comb W c.A) (pmul c.r (prodF c.fs)) = true
instance (T : List (ℕ × ℕ × ℕ)) (W : WL) (c : Cert) : Decidable (okC T W c) := by unfold okC; infer_instance

theorem cert_ok {T : List (ℕ × ℕ × ℕ)} {w0 : ℕ → ℝ × ℝ × ℝ} (F : Rl T w0) (W : WL) (s t : ℝ)
    (hk : ∀ u, u < 12 → Rep w0 u (ev3 (gW W u) s t)) (c : Cert) (h : okC T W c) : ev c.r s t = 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  have h0 : ((0 : ℕ) : ℝ) = 0 := Nat.cast_zero
  have k1 : ∀ A : List (Poly × (ℕ × ℕ × ℕ)), (∀ x ∈ A, isT T x.2.1 x.2.2.1 x.2.2.2 ∧ x.2.1 < 12 ∧ x.2.2.1 < 12 ∧ x.2.2.2 < 12) →
      ev (comb W A) s t = 0 := by
    intro A
    induction A with
    | nil => intro _; rfl
    | cons x A ih =>
      intro h
      change ev (padd (pmul x.1 (dW W x.2)) (comb W A)) s t = 0
      rw [ev_add, ev_mul, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
      obtain ⟨a, b, c, d⟩ := h x List.mem_cons_self
      unfold dW
      rw [ev_dtP, (rep_dv (hk _ b) (hk _ c) (hk _ d)).mp (F.z _ _ _ a)]; ring
  have k2 : ∀ fs : List ((ℕ × ℕ × ℕ) × Poly × Poly), (∀ x ∈ fs, (x.1.1 < 12 ∧ x.1.2.1 < 12 ∧ x.1.2.2 < 12) ∧ cov T x.1.1 x.1.2.1 x.1.2.2 ∧
      peq 0 (pmul x.2.1 x.2.2) (dW W x.1) = true) → ev (prodF fs) s t ≠ 0 := by
    intro fs
    induction fs with
    | nil => intro _; simp [prodF, ev]
    | cons x fs ih =>
      intro h
      change ev (pmul x.2.1 (prodF fs)) s t ≠ 0
      rw [ev_mul]
      refine mul_ne_zero ?_ (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))
      obtain ⟨⟨a, b, c⟩, d, e⟩ := h x List.mem_cons_self
      intro hz
      have g := ev_eq 0 h0 _ _ e s t
      unfold dW at g
      rw [ev_mul, hz, zero_mul, ev_dtP] at g
      exact F.n _ _ _ a b c d ((rep_dv (hk _ a) (hk _ b) (hk _ c)).mpr g.symm)
  have g := ev_eq 0 h0 _ _ h3 s t
  rw [k1 _ h1, ev_mul] at g
  exact (mul_eq_zero.mp g.symm).resolve_right (k2 _ h2)
end chain

section yred
structure YC where
  p : ℕ
  T : List (ℕ × ℕ × ℕ)
  fr : ℕ × ℕ × ℕ × ℕ
  W : WL
  S0 : List XS
  ps : Option (ℕ × ℕ × ℕ × ℕ)
  S1 : List XS
  pt : ℕ × ℕ × ℕ × ℕ
  S2 : List XS
  main : Cert
  dg : ℕ
  lc : ℤ
  c4 : ℤ
  c3 : ℤ
  c2 : ℤ
  c1 : ℤ
  c0 : ℤ
  a : ℤ
  g : Poly
  rel : Cert
  exs : List ((ℕ × ℕ × ℕ) × ℤ × Cert)
  sols : List ((ℤ × ℤ) × List (ℕ × ℕ × ℕ))

def YC.L0 (Y : YC) : List ℕ := [Y.fr.2.2.2, Y.fr.2.2.1, Y.fr.2.1, Y.fr.1]
def YC.L1 (Y : YC) : List ℕ := ext Y.S0 Y.L0
def YC.L2 (Y : YC) : List ℕ := match Y.ps with | none => Y.L1 | some x => x.1 :: Y.L1
def YC.L3 (Y : YC) : List ℕ := ext Y.S1 Y.L2
def YC.L4 (Y : YC) : List ℕ := Y.pt.1 :: Y.L3
def YC.L5 (Y : YC) : List ℕ := ext Y.S2 Y.L4

def okPs (Y : YC) : Prop := match Y.ps with | none => True | some x => okP Y.T Y.W Y.L1 [(1,0,1)] x
instance (Y : YC) : Decidable (okPs Y) := by unfold okPs; split <;> infer_instance

def okW (W : WL) (f : ℕ × ℕ × ℕ × ℕ) : Prop :=
  gW W f.1 = ([(0,0,1)],[],[]) ∧ gW W f.2.1 = ([],[(0,0,1)],[]) ∧
  gW W f.2.2.1 = ([],[],[(0,0,1)]) ∧ gW W f.2.2.2 = ([(0,0,1)],[(0,0,1)],[(0,0,1)])
instance dP3 : DecidableEq P3 := instDecidableEqProd
instance (W : WL) (f : ℕ × ℕ × ℕ × ℕ) : Decidable (okW W f) := by unfold okW; infer_instance

def okF (Y : YC) : Prop :=
  cov Y.T Y.fr.1 Y.fr.2.1 Y.fr.2.2.1 ∧ cov Y.T Y.fr.1 Y.fr.2.1 Y.fr.2.2.2 ∧
  cov Y.T Y.fr.1 Y.fr.2.2.1 Y.fr.2.2.2 ∧ cov Y.T Y.fr.2.1 Y.fr.2.2.1 Y.fr.2.2.2 ∧
  okW Y.W Y.fr ∧ (Y.fr.1 < 12 ∧ Y.fr.2.1 < 12 ∧ Y.fr.2.2.1 < 12 ∧ Y.fr.2.2.2 < 12)
instance (Y : YC) : Decidable (okF Y) := by unfold okF; infer_instance

def okN (Y : YC) : Prop :=
  okS Y.T Y.W Y.S0 Y.L0 ∧ noS3 Y.W Y.L1 ∧ noT3 Y.W Y.L1 ∧ okPs Y ∧
  okS Y.T Y.W Y.S1 Y.L2 ∧ noT3 Y.W Y.L3 ∧ okP Y.T Y.W Y.L3 [(0,1,1)] Y.pt ∧ okS Y.T Y.W Y.S2 Y.L4 ∧
  (∀ u ∈ List.range 12, u ∈ Y.L5) ∧ (∀ u ∈ Y.L1, u < 12) ∧ (∀ u ∈ Y.L3, u < 12) ∧ (∀ u ∈ Y.L5, u < 12)
instance (Y : YC) : Decidable (okN Y) := by unfold okN; infer_instance

theorem norm (Y : YC) (w0 : ℕ → ℝ × ℝ × ℝ) (F : Rl Y.T w0) (hF : okF Y) (hN : okN Y)
    (r1 : Rep w0 Y.fr.1 (1,0,0)) (r2 : Rep w0 Y.fr.2.1 (0,1,0)) (r3 : Rep w0 Y.fr.2.2.1 (0,0,1))
    (r4 : Rep w0 Y.fr.2.2.2 (1,1,1)) :
    ∃ s t : ℝ, (∀ u, u < 12 → Rep w0 u (ev3 (gW Y.W u) s t)) ∧ (Y.ps = none → s = 0) := by
  obtain ⟨-, -, -, -, ⟨f1, f2, f3, f4⟩, -⟩ := hF
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := hN
  have k0 : ∀ s t, Known w0 Y.W Y.L0 s t := by
    intro s t u hu
    simp only [YC.L0, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with e | e | e | e
    · rw [e, f4]; simpa [ev3, ev] using r4
    · rw [e, f3]; simpa [ev3, ev] using r3
    · rw [e, f2]; simpa [ev3, ev] using r2
    · rw [e, f1]; simpa [ev3, ev] using r1
  have k1 : ∀ s t, Known w0 Y.W Y.L1 s t := fun s t => chain F Y.W s t Y.S0 Y.L0 n1 n10 (k0 s t)
  have hc1 : ∀ s t s' t' : ℝ, ∀ u ∈ Y.L1, ev3 (gW Y.W u) s' t' = ev3 (gW Y.W u) s t := by
    intro s t s' t' u hu
    obtain ⟨a1, a2, a3⟩ := n2 u hu
    obtain ⟨b1, b2, b3⟩ := n3 u hu
    unfold ev3
    rw [ev_noS _ a1 s' s t', ev_noS _ a2 s' s t', ev_noS _ a3 s' s t', ev_noT _ b1 s t' t, ev_noT _ b2 s t' t,
      ev_noT _ b3 s t' t]
  have k2 : ∃ s, (Y.ps = none → s = 0) ∧ Known w0 Y.W Y.L2 s 0 := by
    unfold YC.L2; unfold okPs at n4
    cases hps : Y.ps with
    | none => exact ⟨0, fun _ => rfl, k1 0 0⟩
    | some x =>
      rw [hps] at n4
      obtain ⟨z, hz⟩ := stepP F Y.W Y.L1 [(1,0,1)] x n4 0 0 (k1 0 0)
      exact ⟨z, by simp, hz z 0 (k1 z 0) (hc1 0 0 z 0) (by simp [ev])⟩
  obtain ⟨s, hs0, k2⟩ := k2
  have k3 := chain F Y.W s 0 Y.S1 Y.L2 n5 n11 k2
  obtain ⟨t, ht⟩ := stepP F Y.W Y.L3 [(0,1,1)] Y.pt n7 s 0 k3
  have hc3 : ∀ u ∈ Y.L3, ev3 (gW Y.W u) s t = ev3 (gW Y.W u) s 0 := by
    intro u hu
    obtain ⟨b1, b2, b3⟩ := n6 u hu
    unfold ev3; rw [ev_noT _ b1 s t 0, ev_noT _ b2 s t 0, ev_noT _ b3 s t 0]
  have k4 := ht s t (fun u hu => by rw [hc3 u hu]; exact k3 u hu) hc3 (by simp [ev])
  have k5 := chain F Y.W s t Y.S2 Y.L4 n8 n12 k4
  exact ⟨s, t, fun u hu => k5 u (n9 u (List.mem_range.mpr hu)), hs0⟩

def evZ (f : Poly) (s t : ℤ) : ℤ := f.foldr (fun m a => m.2.2 * Int.pow s m.1 * Int.pow t m.2.1 + a) 0
theorem evZ_cast {R : Type} [CommRing R] (f : Poly) (s t : ℤ) : ((evZ f s t : ℤ) : R) = ev f (s : R) (t : R) := by
  induction f with
  | nil => simp [evZ, ev]
  | cons m f ih =>
    change ((m.2.2 * s ^ m.1 * t ^ m.2.1 + evZ f s t : ℤ) : R) = _
    rw [ev_cons, ← ih]; push_cast; ring

def prodR (sols : List ((ℤ × ℤ) × List (ℕ × ℕ × ℕ))) (l : ℤ) : Poly :=
  sols.foldr (fun x a => pmul [(0, 1, 1), (0, 0, -x.1.2)] a) [(0, 0, l)]

def okR (Y : YC) : Prop := match Y.ps with
  | none => Y.a = 1 ∧ Y.g = []
  | some _ => okC Y.T Y.W Y.rel ∧ peq 0 Y.rel.r (padd [(1, 0, Y.a)] (pneg Y.g)) = true
instance (Y : YC) : Decidable (okR Y) := by unfold okR; split <;> infer_instance

def g3 (l : List (ℕ × ℕ × ℕ)) (u : ℕ) : ℕ × ℕ × ℕ := l.getD u (0,0,0)

def okA (Y : YC) : Prop :=
  okC Y.T Y.W Y.main ∧
  peq 0 (pmul Y.main.r [(0, Y.dg, 1)]) [(0,5,Y.lc),(0,4,-Y.c4),(0,3,-Y.c3),(0,2,-Y.c2),(0,1,-Y.c1),(0,0,-Y.c0)] = true ∧
  ¬ (Y.p : ℤ) ∣ Y.lc ∧ ¬ (Y.p : ℤ) ∣ Y.a ∧ noS Y.g ∧ okR Y ∧
  peq Y.p Y.main.r (prodR Y.sols Y.lc) = true ∧
  (∀ x ∈ Y.sols, (Y.p : ℤ) ∣ Y.a * x.1.1 - evZ Y.g 0 x.1.2 ∧
    ∀ u ∈ List.range 12, (Y.p : ℤ) ∣ evZ (gW Y.W u).1 x.1.1 x.1.2 - ((g3 x.2 u).1 : ℤ) ∧
      (Y.p : ℤ) ∣ evZ (gW Y.W u).2.1 x.1.1 x.1.2 - ((g3 x.2 u).2.1 : ℤ) ∧
      (Y.p : ℤ) ∣ evZ (gW Y.W u).2.2 x.1.1 x.1.2 - ((g3 x.2 u).2.2 : ℤ)) ∧
  (∀ x ∈ Y.exs, okC Y.T Y.W x.2.2 ∧ (x.1.1 < 12 ∧ x.1.2.1 < 12 ∧ x.1.2.2 < 12) ∧ x.2.1 ≠ 0 ∧
    peq 0 x.2.2.r (smul (0,0,x.2.1) (dW Y.W x.1)) = true)
instance (Y : YC) : Decidable (okA Y) := by unfold okA; infer_instance

def okD (Y : YC) : Prop :=
  ∀ x ∈ Y.sols, ∀ a ∈ List.range 12, ∀ b ∈ List.range 12, ∀ c ∈ List.range 12, a ≠ b → a ≠ c → b ≠ c →
    det3 Y.p (g3 x.2 a) (g3 x.2 b) (g3 x.2 c) = 0 →
      isT Y.T a b c ∨ ∃ y ∈ Y.exs, tri y.1.1 y.1.2.1 y.1.2.2 = tri a b c
instance (Y : YC) : Decidable (okD Y) := by unfold okD; infer_instance

theorem dv_perm {w : ℕ → ℝ × ℝ × ℝ} {x y z a b c : ℕ} (h : tri x y z = tri a b c)
    (h0 : dv (w x) (w y) (w z) = 0) : dv (w a) (w b) (w c) = 0 := by
  have ha : a ∈ tri x y z := by rw [h]; simp [tri]
  have hb : b ∈ tri x y z := by rw [h]; simp [tri]
  have hc : c ∈ tri x y z := by rw [h]; simp [tri]
  simp only [tri, Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  unfold dv at h0 ⊢
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
    first | ring1 | linear_combination (exp := 1) h0 | linear_combination (exp := 1) -h0

theorem yred (Y : YC) (hp : Y.p.Prime) (w0 : ℕ → ℝ × ℝ × ℝ) (h0 : ℕ → ℝ) (F : Rl Y.T w0) (hF : okF Y) (hN : okN Y)
    (hA : okA Y) (hD : okD Y)
    (r1 : Rep w0 Y.fr.1 (1,0,0)) (r2 : Rep w0 Y.fr.2.1 (0,1,0)) (r3 : Rep w0 Y.fr.2.2.1 (0,0,1))
    (r4 : Rep w0 Y.fr.2.2.2 (1,1,1)) (z1 : h0 Y.fr.1 = 0) (z2 : h0 Y.fr.2.1 = 0) (z3 : h0 Y.fr.2.2.1 = 0)
    (hh : ∃ u, u < 12 ∧ h0 u ≠ 0) :
    ∃ (s t : ℝ), (∀ u, u < 12 → Rep w0 u (ev3 (gW Y.W u) s t)) ∧ ev Y.main.r s t = 0 ∧ (Y.a : ℝ) * s = ev Y.g 0 t ∧
    ∃ (k : Type) (_ : Field k) (_ : CharP k Y.p) (x : (ℤ × ℤ) × List (ℕ × ℕ × ℕ)) (h : ℕ → k), x ∈ Y.sols ∧
      (¬ ∃ l, ∀ u, u < 12 → h u = dot l (wk k x.2 u)) ∧
      (∀ a b c d, a < 12 → b < 12 → c < 12 → d < 12 → d4 w0 h0 a b c d = 0 → d4 (wk k x.2) h a b c d = 0) ∧
      (∀ a b c, a < 12 → b < 12 → c < 12 → a ≠ b → a ≠ c → b ≠ c → dt w0 a b c ≠ 0 → dt (wk k x.2) a b c ≠ 0) := by
  obtain ⟨s, t, hR, hs0⟩ := norm Y w0 F hF hN r1 r2 r3 r4
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := hA
  have e0 : ((0 : ℕ) : ℝ) = 0 := Nat.cast_zero
  have hm := cert_ok F Y.W s t hR Y.main m1
  suffices hsuf : (Y.a : ℝ) * s = ev Y.g 0 t ∧ _ from ⟨s, t, hR, hm, hsuf⟩
  have ht5 : (Y.lc : ℝ) * t ^ 5 = Y.c4 * t ^ 4 + Y.c3 * t ^ 3 + Y.c2 * t ^ 2 + Y.c1 * t + Y.c0 := by
    have := ev_eq 0 e0 _ _ m2 s t
    rw [ev_mul, hm, zero_mul] at this
    simp only [ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
    push_cast at this
    linear_combination -this
  have has : (Y.a : ℝ) * s = ev Y.g 0 t := by
    unfold okR at m6
    cases hps : Y.ps with
    | none => rw [hps] at m6; rw [hs0 hps, m6.2]; simp [ev]
    | some x =>
      rw [hps] at m6
      have h1 := cert_ok F Y.W s t hR Y.rel m6.1
      rw [ev_eq 0 e0 _ _ m6.2 s t, ev_add, ev_neg, ev_noS _ m5 s 0 t] at h1
      simp only [ev_cons, ev_nil] at h1
      linear_combination h1
  refine ⟨has, ?_⟩
  have hR' : ∀ u, ∃ l : ℝ, u < 12 → l ≠ 0 ∧ w0 u = sc l (ev3 (gW Y.W u) s t) := by
    intro u; by_cases hu : u < 12
    · obtain ⟨l, h1, h2⟩ := hR u hu; exact ⟨l, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose l hl using hR'
  obtain ⟨u1, hu1, hu1n⟩ := hh
  obtain ⟨k, _, _, B, φ, s', t', h', c, hc, es, et, eh, u2, hu2, hu2n⟩ := place Y.p hp s t Y.lc Y.c4 Y.c3 Y.c2 Y.c1 Y.c0 Y.a
    m3 ht5 m4 Y.g has (fun u => h0 u / l u) ⟨u1, hu1, div_ne_zero hu1n (hl u1 hu1).1⟩
  have hB : ∀ f : Poly, ((ev f s' t' : B) : ℝ) = ev f s t := by
    intro f
    have := ev_map B.subtype f s' t'
    rw [← es, ← et]; exact this
  have hpk : ((Y.p : ℕ) : k) = 0 := CharP.cast_eq_zero k Y.p
  have ht0 : ∃ x ∈ Y.sols, φ t' = ((x.1.2 : ℤ) : k) := by
    have h1 : ev Y.main.r s' t' = 0 := Subtype.ext ((hB _).trans hm)
    have h2 := congrArg φ h1
    rw [ev_map, map_zero, ev_eq Y.p hpk _ _ m7] at h2
    have : ∀ L : List ((ℤ × ℤ) × List (ℕ × ℕ × ℕ)), ev (prodR L Y.lc) (φ s') (φ t') = 0 →
        ∃ x ∈ L, φ t' = ((x.1.2 : ℤ) : k) := by
      intro L
      induction L with
      | nil =>
        intro h; exfalso
        apply m3; rw [← CharP.intCast_eq_zero_iff k Y.p]
        simpa [prodR, ev] using h
      | cons x L ih =>
        intro h
        change ev (pmul [(0, 1, 1), (0, 0, -x.1.2)] (prodR L Y.lc)) _ _ = 0 at h
        rw [ev_mul] at h
        rcases mul_eq_zero.mp h with h | h
        · refine ⟨x, List.mem_cons_self, ?_⟩
          simp only [ev_cons, ev_nil] at h; push_cast at h
          linear_combination h
        · obtain ⟨y, hy, e⟩ := ih h; exact ⟨y, List.mem_cons_of_mem _ hy, e⟩
    exact this _ h2
  obtain ⟨x, hx, htx⟩ := ht0
  obtain ⟨q1, q2⟩ := m8 x hx
  have hdv : ∀ m n : ℤ, (Y.p : ℤ) ∣ m - n → (m : k) = n := by
    intro m n h
    rw [← CharP.intCast_eq_zero_iff k Y.p] at h; push_cast at h; linear_combination h
  have hsx : φ s' = ((x.1.1 : ℤ) : k) := by
    have h1 : ((Y.a : ℤ) : B) * s' = ev Y.g 0 t' := by
      apply Subtype.ext
      have h2 := ev_map B.subtype Y.g 0 t'
      rw [map_zero] at h2
      have h3 : ((Y.a : ℤ) : ℝ) * (s' : ℝ) = ev Y.g 0 (t' : ℝ) := by rw [es, et]; exact has
      push_cast; rw [h3]; exact h2.symm
    have h2 := congrArg φ h1
    rw [map_mul, map_intCast, ev_map, map_zero, htx] at h2
    have h3 := hdv _ _ q1
    rw [evZ_cast] at h3; push_cast at h3
    have ha0 : (Y.a : k) ≠ 0 := by
      intro h; exact m4 ((CharP.intCast_eq_zero_iff k Y.p _).mp h)
    exact mul_left_cancel₀ ha0 (h2.trans h3.symm)
  have hw : ∀ u, u < 12 → (φ (ev (gW Y.W u).1 s' t'), φ (ev (gW Y.W u).2.1 s' t'), φ (ev (gW Y.W u).2.2 s' t')) = wk k x.2 u := by
    intro u hu
    obtain ⟨a1, a2, a3⟩ := q2 u (List.mem_range.mpr hu)
    have b1 := hdv _ _ a1; have b2 := hdv _ _ a2; have b3 := hdv _ _ a3
    rw [evZ_cast] at b1 b2 b3
    rw [ev_map, ev_map, ev_map, hsx, htx, b1, b2, b3]
    unfold wk g3; push_cast; rfl
  have w1 : ∀ u, u < 12 → (wk k x.2 u).1 = φ (ev (gW Y.W u).1 s' t') := fun u hu => by rw [← hw u hu]
  have w2 : ∀ u, u < 12 → (wk k x.2 u).2.1 = φ (ev (gW Y.W u).2.1 s' t') := fun u hu => by rw [← hw u hu]
  have w3 : ∀ u, u < 12 → (wk k x.2 u).2.2 = φ (ev (gW Y.W u).2.2 s' t') := fun u hu => by rw [← hw u hu]
  refine ⟨k, inferInstance, inferInstance, x, fun u => φ (h' u), hx, ?_, ?_, ?_⟩
  · rintro ⟨L, hL⟩
    obtain ⟨-, -, -, -, ⟨f1, f2, f3, -⟩, o1, o2, o3, -⟩ := hF
    have hz : ∀ u, u < 12 → h0 u = 0 → φ (h' u) = 0 := by
      intro u hu h
      have : h' u = 0 := Subtype.ext (by rw [eh u hu, h]; simp)
      rw [this, map_zero]
    have g1 := (hL _ o1).symm.trans (hz _ o1 z1)
    have g2 := (hL _ o2).symm.trans (hz _ o2 z2)
    have g3 := (hL _ o3).symm.trans (hz _ o3 z3)
    unfold dot at g1 g2 g3
    rw [w1 _ o1, w2 _ o1, w3 _ o1, f1] at g1
    rw [w1 _ o2, w2 _ o2, w3 _ o2, f2] at g2
    rw [w1 _ o3, w2 _ o3, w3 _ o3, f3] at g3
    simp [ev] at g1 g2 g3
    apply hu2n
    refine (hL u2 hu2).trans ?_; unfold dot; rw [g1, g2, g3]; ring
  · intro a b c' d ha hb hc' hd h
    have hB0 : h' a * dv (ev3 (gW Y.W b) s' t') (ev3 (gW Y.W c') s' t') (ev3 (gW Y.W d) s' t')
        - h' b * dv (ev3 (gW Y.W a) s' t') (ev3 (gW Y.W c') s' t') (ev3 (gW Y.W d) s' t')
        + h' c' * dv (ev3 (gW Y.W a) s' t') (ev3 (gW Y.W b) s' t') (ev3 (gW Y.W d) s' t')
        - h' d * dv (ev3 (gW Y.W a) s' t') (ev3 (gW Y.W b) s' t') (ev3 (gW Y.W c') s' t') = 0 := by
      apply Subtype.ext
      unfold dv ev3
      push_cast
      simp only [hB, eh a ha, eh b hb, eh c' hc', eh d hd]
      obtain ⟨la, ea⟩ := hl a ha; obtain ⟨lb, eb⟩ := hl b hb
      obtain ⟨lc, ec⟩ := hl c' hc'; obtain ⟨ld, ed⟩ := hl d hd
      unfold d4 dt at h
      rw [ea, eb, ec, ed] at h
      unfold sc ev3 at h
      dsimp only at h
      apply (mul_eq_zero.mp (?_ : (l a * l b * l c' * l d) * _ = 0)).resolve_left
        (mul_ne_zero (mul_ne_zero (mul_ne_zero la lb) lc) ld)
      field_simp
      linear_combination c * h
    have h1 := congrArg φ hB0
    unfold dv ev3 at h1
    simp only [map_sub, map_add, map_mul, map_zero] at h1
    unfold d4 dt
    rw [w1 _ ha, w2 _ ha, w3 _ ha, w1 _ hb, w2 _ hb, w3 _ hb, w1 _ hc', w2 _ hc', w3 _ hc', w1 _ hd, w2 _ hd, w3 _ hd]
    exact h1
  · intro a b c' ha hb hc' n1 n2 n3 hn h
    rw [← det3_cast hp.one_lt.le, CharP.cast_eq_zero_iff k Y.p] at h
    have h2 : det3 Y.p (g3 x.2 a) (g3 x.2 b) (g3 x.2 c') = 0 := by
      apply Nat.eq_zero_of_dvd_of_lt h
      unfold det3; exact Nat.mod_lt _ hp.pos
    rcases hD x hx a (List.mem_range.mpr ha) b (List.mem_range.mpr hb) c' (List.mem_range.mpr hc') n1 n2 n3 h2 with h3 | ⟨y, hy, h3⟩
    · exact hn (F.z _ _ _ h3)
    · obtain ⟨y1, ⟨y2, y3, y4⟩, y5, y6⟩ := m9 y hy
      have g1 := cert_ok F Y.W s t hR y.2.2 y1
      rw [ev_eq 0 e0 _ _ y6 s t, ev_smul] at g1
      unfold dW at g1
      rw [ev_dtP] at g1
      have g2 : dv (ev3 (gW Y.W y.1.1) s t) (ev3 (gW Y.W y.1.2.1) s t) (ev3 (gW Y.W y.1.2.2) s t) = 0 := by
        simpa [y5] using g1
      exact hn (dv_perm h3 ((rep_dv (hR _ y2) (hR _ y3) (hR _ y4)).mpr g2))
end yred

section lab
def Lab (T : List (ℕ × ℕ × ℕ)) (z : ℕ) (FF : Finset (Finset ℕ)) (σ : ℕ → ℕ) : Prop :=
  (∀ v, v < 12 → σ v < 13 ∧ σ v ≠ z) ∧ (∀ u v, u < 12 → v < 12 → σ u = σ v → u = v) ∧
  (∀ t ∈ T, insert z (tri (σ t.1) (σ t.2.1) (σ t.2.2)) ∈ FF) ∧
  (∀ S ∈ FF, z ∈ S → ∃ t ∈ T, S = insert z (tri (σ t.1) (σ t.2.1) (σ t.2.2)))

theorem tri_im (σ : ℕ → ℕ) (a b c : ℕ) : tri (σ a) (σ b) (σ c) = (tri a b c).image σ := by
  simp [tri, Finset.image_insert]

def gl (L : List ℕ) (v : ℕ) : ℕ := L.getD v 0
def okG (T : List (ℕ × ℕ × ℕ)) (L : List ℕ) : Prop :=
  (∀ v ∈ List.range 12, gl L v < 12) ∧ (∀ u ∈ List.range 12, ∀ v ∈ List.range 12, gl L u = gl L v → u = v) ∧
  (∀ t ∈ T, isT T (gl L t.1) (gl L t.2.1) (gl L t.2.2)) ∧
  (∀ t ∈ T, ∃ t' ∈ T, tri (gl L t'.1) (gl L t'.2.1) (gl L t'.2.2) = tri t.1 t.2.1 t.2.2)
instance (T : List (ℕ × ℕ × ℕ)) (L : List ℕ) : Decidable (okG T L) := by unfold okG; infer_instance

theorem lab_comp {T : List (ℕ × ℕ × ℕ)} {z : ℕ} {FF : Finset (Finset ℕ)} {σ : ℕ → ℕ} (h : Lab T z FF σ)
    (L : List ℕ) (hL : okG T L) : Lab T z FF (fun v => σ (gl L v)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨g1, g2, g3, g4⟩ := hL
  have g1' : ∀ v, v < 12 → gl L v < 12 := fun v hv => g1 v (List.mem_range.mpr hv)
  refine ⟨fun v hv => h1 _ (g1' v hv), fun u v hu hv e => g2 u (List.mem_range.mpr hu) v (List.mem_range.mpr hv)
    (h2 _ _ (g1' u hu) (g1' v hv) e), ?_, ?_⟩
  · intro t ht
    obtain ⟨t', ht', e⟩ := g3 t ht
    have := h3 t' ht'
    rw [tri_im, e, ← tri_im] at this; exact this
  · intro S hS hz
    obtain ⟨t, ht, e⟩ := h4 S hS hz
    obtain ⟨t', ht', e'⟩ := g4 t ht
    refine ⟨t', ht', ?_⟩
    rw [e, tri_im, ← e', ← tri_im]

/-- certificates for the order conditions -/
def okK (T : List (ℕ × ℕ × ℕ)) (j : ℕ) (sd : List ℕ) (K : List (ℕ × ℕ)) (Kc : List (ℕ × ℕ × List ℕ)) : Prop :=
  (∀ i ∈ List.range 4, sd.getD i 0 < 12) ∧ j < 12 ∧
  (∀ x ∈ Kc, okG T x.2.2 ∧ gl x.2.2 j = j ∧ x.1 < 4 ∧ (∀ i ∈ List.range x.1, gl x.2.2 (sd.getD i 0) = sd.getD i 0) ∧
    gl x.2.2 (sd.getD x.1 0) = x.2.1) ∧
  ∀ q ∈ K, ∃ x ∈ Kc, q = (sd.getD x.1 0, x.2.1)
instance (T : List (ℕ × ℕ × ℕ)) (j : ℕ) (sd : List ℕ) (K : List (ℕ × ℕ)) (Kc : List (ℕ × ℕ × List ℕ)) :
    Decidable (okK T j sd K Kc) := by unfold okK; infer_instance

theorem xmin {T : List (ℕ × ℕ × ℕ)} {z : ℕ} {FF : Finset (Finset ℕ)} {σ : ℕ → ℕ} (h : Lab T z FF σ)
    {j : ℕ} {sd : List ℕ} {K : List (ℕ × ℕ)} {Kc : List (ℕ × ℕ × List ℕ)} (hK : okK T j sd K Kc)
    (hj : σ j = 12) (cl : ℕ → ℕ) (hc : ∀ u, u < 12 → u ≠ z → cl u < 16) :
    ∃ σ', Lab T z FF σ' ∧ σ' j = 12 ∧ ∀ q ∈ K, cl (σ' q.1) ≤ cl (σ' q.2) := by
  classical
  obtain ⟨k1, kj, k2, k3⟩ := hK
  let cl' : ℕ → ℕ := fun u => if u < 12 then cl u else 0
  let N : (ℕ → ℕ) → ℕ := fun σ => cl' (σ (sd.getD 0 0)) * 4096 + cl' (σ (sd.getD 1 0)) * 256
    + cl' (σ (sd.getD 2 0)) * 16 + cl' (σ (sd.getD 3 0))
  have hex : ∃ n, ∃ σ', Lab T z FF σ' ∧ σ' j = 12 ∧ N σ' = n := ⟨N σ, σ, h, hj, rfl⟩
  obtain ⟨σ', l1, l2, l3⟩ := Nat.find_spec hex
  have hmin : ∀ τ, Lab T z FF τ → τ j = 12 → N σ' ≤ N τ := by
    intro τ t1 t2; rw [l3]; exact Nat.find_min' hex ⟨τ, t1, t2, rfl⟩
  refine ⟨σ', l1, l2, ?_⟩
  have hb : ∀ v, v < 12 → cl' (σ' v) < 16 := by
    intro v hv
    change (if σ' v < 12 then cl (σ' v) else 0) < 16
    split
    · exact hc _ (by assumption) (l1.1 v hv).2
    · norm_num
  intro q hq
  obtain ⟨x, hx, rfl⟩ := k3 q hq
  obtain ⟨a1, a2, a3, a4, a5⟩ := k2 x hx
  have hm := hmin _ (lab_comp l1 _ a1) (by rw [a2]; exact l2)
  have hs : ∀ i, i < 4 → sd.getD i 0 < 12 := fun i hi => k1 i (List.mem_range.mpr hi)
  have hgl : ∀ v, v < 12 → gl x.2.2 v < 12 := fun v hv => a1.1 v (List.mem_range.mpr hv)
  have h12 : ∀ v, v < 12 → v ≠ j → σ' v < 12 := by
    intro v hv hvj
    have h13 := (l1.1 v hv).1
    have : σ' v ≠ 12 := fun e => hvj (l1.2.1 v j hv kj (e.trans l2.symm))
    omega
  have key : cl' (σ' (sd.getD x.1 0)) ≤ cl' (σ' x.2.1) := by
    have b : ∀ i, i < 4 → cl' (σ' (gl x.2.2 (sd.getD i 0))) < 16 := fun i hi => hb _ (hgl _ (hs i hi))
    have b0 : ∀ i, i < 4 → cl' (σ' (sd.getD i 0)) < 16 := fun i hi => hb _ (hs i hi)
    have p0 := b 0 (by norm_num); have p1 := b 1 (by norm_num); have p2 := b 2 (by norm_num); have p3 := b 3 (by norm_num)
    have q0 := b0 0 (by norm_num); have q1 := b0 1 (by norm_num); have q2 := b0 2 (by norm_num); have q3 := b0 3 (by norm_num)
    change cl' (σ' (sd.getD 0 0)) * 4096 + cl' (σ' (sd.getD 1 0)) * 256 + cl' (σ' (sd.getD 2 0)) * 16 + cl' (σ' (sd.getD 3 0)) ≤
      cl' (σ' (gl x.2.2 (sd.getD 0 0))) * 4096 + cl' (σ' (gl x.2.2 (sd.getD 1 0))) * 256
        + cl' (σ' (gl x.2.2 (sd.getD 2 0))) * 16 + cl' (σ' (gl x.2.2 (sd.getD 3 0))) at hm
    rw [← a5]
    have a4' : ∀ i, i < x.1 → gl x.2.2 (sd.getD i 0) = sd.getD i 0 := fun i hi => a4 i (List.mem_range.mpr hi)
    generalize x.1 = m at *
    interval_cases m
    · omega
    · rw [a4' 0 (by norm_num)] at *; omega
    · rw [a4' 0 (by norm_num), a4' 1 (by norm_num)] at *; omega
    · rw [a4' 0 (by norm_num), a4' 1 (by norm_num), a4' 2 (by norm_num)] at *; omega
  by_cases e1 : sd.getD x.1 0 = j
  · have : x.2.1 = j := by rw [← a5, e1, a2]
    dsimp only; rw [e1, this]
  · have e2 : x.2.1 ≠ j := by
      intro e; apply e1
      apply a1.2.1 _ (List.mem_range.mpr (hs _ a3)) _ (List.mem_range.mpr kj)
      rw [a5, a2, e]
    have e3 : x.2.1 < 12 := by rw [← a5]; exact hgl _ (hs _ a3)
    have g1 := h12 _ (hs _ a3) e1
    have g2 := h12 _ e3 e2
    change (if σ' (sd.getD x.1 0) < 12 then cl (σ' (sd.getD x.1 0)) else 0) ≤ (if σ' x.2.1 < 12 then cl (σ' x.2.1) else 0) at key
    rw [if_pos g1, if_pos g2] at key; exact key
end lab

section ctx
structure XC where
  X : Ctx
  A : ℕ × ℕ × ℕ
  B : ℕ × ℕ × ℕ
  c : ℕ
  cl : List ℕ
  e : ℕ

def dotN (a b : ℕ × ℕ × ℕ) : ℕ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

def okXc (p : ℕ) (W T : List (ℕ × ℕ × ℕ)) (C : XC) : Prop :=
  C.X.p = p ∧ C.e < 12 ∧ C.c % p ≠ 0 ∧ dotN C.A (g3 W C.e) % p = 0 ∧ dotN C.B (g3 W C.e) % p = 0 ∧
  (C.A.2.1 * C.B.2.2 + (p - 1) * (C.A.2.2 * C.B.2.1)) % p = (C.c * (g3 W C.e).1) % p ∧
  (C.A.2.2 * C.B.1 + (p - 1) * (C.A.1 * C.B.2.2)) % p = (C.c * (g3 W C.e).2.1) % p ∧
  (C.A.1 * C.B.2.1 + (p - 1) * (C.A.2.1 * C.B.1)) % p = (C.c * (g3 W C.e).2.2) % p ∧
  ((g3 W C.e).1 % p ≠ 0 ∨ (g3 W C.e).2.1 % p ≠ 0 ∨ (g3 W C.e).2.2 % p ≠ 0) ∧
  (∀ u ∈ List.range 12, u ≠ C.e → C.X.ys.getD u 0 % p = dotN C.A (g3 W u) % p ∧ C.X.ys.getD u 0 % p ≠ 0 ∧
    (C.X.M.getD (gl C.cl u) 0 * C.X.ys.getD u 0) % p = dotN C.B (g3 W u) % p ∧
    u ∈ C.X.pc.getD (gl C.cl u) [] ∧ (gl C.cl u < C.X.nc ∧ C.X.nc ≤ 16) ∧
    (gl C.cl u < C.X.nd ↔ ∃ v ∈ List.range 12, isT T C.e u v) ∧
    ∀ v ∈ List.range 12, v ≠ C.e → u ≠ v → (gl C.cl u = gl C.cl v ↔ isT T C.e u v))
instance (p : ℕ) (W T : List (ℕ × ℕ × ℕ)) (C : XC) : Decidable (okXc p W T C) := by unfold okXc; infer_instance

theorem ccast {k : Type} [Field k] {p : ℕ} [CharP k p] {a b : ℕ} (h : a % p = b % p) : (a : k) = b := by
  rw [← cmod (k := k) (p := p) a, h, cmod]

theorem okXc_pr {k : Type} [Field k] {p : ℕ} [CharP k p] (hp : 1 ≤ p) {W T : List (ℕ × ℕ × ℕ)} {C : XC}
    (h : okXc p W T C) : Pr k (wk k W) C.X (gl C.cl) C.e := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have cn : ∀ n : ℕ, n % p ≠ 0 → (n : k) ≠ 0 := by
    intro n hn h; exact hn (Nat.mod_eq_zero_of_dvd ((CharP.cast_eq_zero_iff k p n).mp h))
  have z : ∀ n : ℕ, n % p = 0 → (n : k) = 0 := fun n hn =>
    (CharP.cast_eq_zero_iff k p n).mpr (Nat.dvd_of_mod_eq_zero hn)
  have h3 := z _ h3; have h4 := z _ h4
  have h5 := ccast (k := k) h5; have h6 := ccast (k := k) h6; have h7 := ccast (k := k) h7
  unfold dotN g3 at h3 h4
  unfold g3 at h5 h6 h7
  push_cast [cpm (k := k) hp] at h3 h4 h5 h6 h7
  refine ⟨⟨((C.A.1 : k), (C.A.2.1 : k), (C.A.2.2 : k)), ((C.B.1 : k), (C.B.2.1 : k), (C.B.2.2 : k)), (C.c : k),
    cn _ h2, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · unfold dot wk; exact h3
  · unfold dot wk; exact h4
  · unfold wk; linear_combination h5
  · unfold wk; linear_combination h6
  · unfold wk; linear_combination h7
  · intro u hu hue
    obtain ⟨a1, a2, a3, _⟩ := h9 u (List.mem_range.mpr hu) hue
    have a1 := ccast (k := k) a1; have a3 := ccast (k := k) a3
    unfold dotN g3 at a1 a3
    push_cast at a1 a3
    refine ⟨?_, cn _ a2, ?_⟩
    · unfold dot wk; exact a1
    · unfold dot wk mu; exact a3
  · rcases h8 with h | h | h
    · exact Or.inl (cn _ h)
    · exact Or.inr (Or.inl (cn _ h))
    · exact Or.inr (Or.inr (cn _ h))
end ctx

section quads
def allQ : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range 12).flatMap fun d => (List.range d).flatMap fun c => (List.range c).flatMap fun b =>
    (List.range b).map fun a => (a, b, c, d)
def QLe (T : List (ℕ × ℕ × ℕ)) (e : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  allQ.filter fun q => !(Nat.beq q.1 e || Nat.beq q.2.1 e || Nat.beq q.2.2.1 e || Nat.beq q.2.2.2 e) &&
    !(T.any fun t => sup (2 ^ t.1 + 2 ^ t.2.1 + 2 ^ t.2.2) (2 ^ q.1 + 2 ^ q.2.1 + 2 ^ q.2.2.1 + 2 ^ q.2.2.2))

theorem mem_allQ (a b c d : ℕ) : (a, b, c, d) ∈ allQ ↔ a < b ∧ b < c ∧ c < d ∧ d < 12 := by
  simp only [allQ, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨d', h1, c', h2, b', h3, a', h4, rfl, rfl, rfl, rfl⟩; exact ⟨h4, h3, h2, h1⟩
  · rintro ⟨h4, h3, h2, h1⟩; exact ⟨d, h1, c, h2, b, h3, a, h4, rfl, rfl, rfl, rfl⟩

theorem sort4 (S : Finset ℕ) (h : S.card = 4) : ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ S = {a, b, c, d} := by
  let f := S.orderEmbOfFin h
  refine ⟨f 0, f 1, f 2, f 3, f.strictMono (by decide), f.strictMono (by decide), f.strictMono (by decide), ?_⟩
  have h1 : Finset.image f Finset.univ = S := Finset.image_orderEmbOfFin_univ S h
  rw [← h1]
  ext x; simp [Fin.exists_fin_succ, eq_comm]

def big (Y : YC) (W : List (ℕ × ℕ × ℕ)) (C : XC) (Gs : List Pg) (hard : ℕ → (ℕ → ℕ) → Bool) : Bool :=
  mkQ Y.p W (QLe Y.T C.e) [] fun Q => Gs.all fun G => chk C.X G Q (53 - (Y.T.length + G.bd)) (hard G.x)
end quads

section hardc
structure HD where
  x : ℕ
  e : ℕ
  j : ℕ
  f : List ℕ
  A : List (Poly × (ℕ × ℕ × ℕ))
  q : ℕ × ℕ × ℕ × ℕ
  D : ℤ
  nu : List Poly
  rho : List Poly

def sel (b : Bool) (f : Poly) : Poly := bif b then f else []
def cfL (W : WL) (a b c d u : ℕ) : Poly :=
  padd (sel (Nat.beq u a) (dW W (b, c, d))) (padd (sel (Nat.beq u b) (pneg (dW W (a, c, d))))
    (padd (sel (Nat.beq u c) (dW W (a, b, d))) (sel (Nat.beq u d) (pneg (dW W (a, b, c))))))
def cb4 (W : WL) (e : ℕ) (f : List ℕ) (A : List (Poly × (ℕ × ℕ × ℕ))) (u : ℕ) : Poly :=
  A.foldr (fun x a => padd (pmul x.1 (cfL W e (gl f x.2.1) (gl f x.2.2.1) (gl f x.2.2.2) u)) a) []

theorem ev_sel (u a : ℕ) (f : Poly) (s t : ℝ) : ev (sel (Nat.beq u a) f) s t = if u = a then ev f s t else 0 := by
  by_cases h : u = a
  · subst h; simp [sel]
  · have : Nat.beq u a = false := by
      cases hh : Nat.beq u a with
      | false => rfl
      | true => exact absurd (beq_t hh) h
    rw [this, if_neg h]; rfl

theorem sum_cfL (W : WL) (h : ℕ → ℝ) (s t : ℝ) {a b c d : ℕ} (ha : a < 12) (hb : b < 12) (hc : c < 12) (hd : d < 12) :
    ∑ u ∈ Finset.range 12, h u * ev (cfL W a b c d u) s t = d4 (fun u => ev3 (gW W u) s t) h a b c d := by
  have : ∀ u, h u * ev (cfL W a b c d u) s t = (if u = a then h u * ev (dW W (b, c, d)) s t else 0) +
      ((if u = b then h u * -ev (dW W (a, c, d)) s t else 0) + ((if u = c then h u * ev (dW W (a, b, d)) s t else 0) +
      (if u = d then h u * -ev (dW W (a, b, c)) s t else 0))) := by
    intro u
    unfold cfL
    rw [ev_add, ev_add, ev_add, ev_sel, ev_sel, ev_sel, ev_sel, ev_neg, ev_neg, mul_add, mul_add, mul_add,
      mul_ite, mul_ite, mul_ite, mul_ite, mul_zero]
  rw [Finset.sum_congr rfl (fun u _ => this u), Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq',
    if_pos (Finset.mem_range.mpr ha), if_pos (Finset.mem_range.mpr hb), if_pos (Finset.mem_range.mpr hc),
    if_pos (Finset.mem_range.mpr hd)]
  unfold dW; rw [ev_dtP, ev_dtP, ev_dtP, ev_dtP]
  unfold d4 dt dv; ring

def okH (Y : YC) (Tx : List (ℕ × ℕ × ℕ)) (z : HD) : Prop :=
  z.e < 12 ∧ (∀ x ∈ z.A, x.2 ∈ Tx ∧ gl z.f x.2.1 < 12 ∧ gl z.f x.2.2.1 < 12 ∧ gl z.f x.2.2.2 < 12 ∧
    x.2.1 < 12 ∧ x.2.2.1 < 12 ∧ x.2.2.2 < 12) ∧
  (z.q.1 < 12 ∧ z.q.2.1 < 12 ∧ z.q.2.2.1 < 12 ∧ z.q.2.2.2 < 12) ∧
  (∃ t ∈ Y.T, t = (z.q.1, z.q.2.1, z.q.2.2.1)) ∧ z.q.2.2.2 ≠ z.q.1 ∧ z.q.2.2.2 ≠ z.q.2.1 ∧ z.q.2.2.2 ≠ z.q.2.2.1 ∧
  z.D ≠ 0 ∧ ∀ u ∈ List.range 12, peq 0 (cb4 Y.W z.e z.f z.A u)
    (padd (smul (0, 0, z.D) (cfL Y.W z.q.1 z.q.2.1 z.q.2.2.1 z.q.2.2.2 u))
      (padd (pmul (z.nu.getD u []) Y.main.r) (pmul (z.rho.getD u []) (padd [(1, 0, Y.a)] (pneg Y.g))))) = true
instance (Y : YC) (Tx : List (ℕ × ℕ × ℕ)) (z : HD) : Decidable (okH Y Tx z) := by unfold okH; infer_instance

theorem hard_z (Y : YC) (hS : noS Y.g) (Tx : List (ℕ × ℕ × ℕ)) (z : HD) (hz : okH Y Tx z) (s t : ℝ) (h : ℕ → ℝ)
    (hm : ev Y.main.r s t = 0) (ha : (Y.a : ℝ) * s = ev Y.g 0 t)
    (h0 : ∀ x ∈ z.A, d4 (fun u => ev3 (gW Y.W u) s t) h z.e (gl z.f x.2.1) (gl z.f x.2.2.1) (gl z.f x.2.2.2) = 0) :
    d4 (fun u => ev3 (gW Y.W u) s t) h z.q.1 z.q.2.1 z.q.2.2.1 z.q.2.2.2 = 0 := by
  obtain ⟨e1, e2, ⟨q1, q2, q3, q4⟩, -, -, -, -, e4, e5⟩ := hz
  have k1 : ∀ A : List (Poly × (ℕ × ℕ × ℕ)), (∀ x ∈ A, gl z.f x.2.1 < 12 ∧ gl z.f x.2.2.1 < 12 ∧ gl z.f x.2.2.2 < 12) →
      (∀ x ∈ A, d4 (fun u => ev3 (gW Y.W u) s t) h z.e (gl z.f x.2.1) (gl z.f x.2.2.1) (gl z.f x.2.2.2) = 0) →
      ∑ u ∈ Finset.range 12, h u * ev (cb4 Y.W z.e z.f A u) s t = 0 := by
    intro A
    induction A with
    | nil => intro _ _; apply Finset.sum_eq_zero; intro u _; simp [cb4, ev]
    | cons x A ih =>
      intro g1 g2
      obtain ⟨b1, b2, b3⟩ := g1 x List.mem_cons_self
      have := sum_cfL Y.W h s t e1 b1 b2 b3
      rw [g2 x List.mem_cons_self] at this
      have i := ih (fun y hy => g1 y (List.mem_cons_of_mem _ hy)) (fun y hy => g2 y (List.mem_cons_of_mem _ hy))
      have e : ∀ u, h u * ev (cb4 Y.W z.e z.f (x :: A) u) s t = ev x.1 s t * (h u * ev (cfL Y.W z.e (gl z.f x.2.1) (gl z.f x.2.2.1) (gl z.f x.2.2.2) u) s t)
          + h u * ev (cb4 Y.W z.e z.f A u) s t := by
        intro u
        change h u * ev (padd (pmul x.1 _) (cb4 Y.W z.e z.f A u)) s t = _
        rw [ev_add, ev_mul]; ring
      rw [Finset.sum_congr rfl (fun u _ => e u), Finset.sum_add_distrib, ← Finset.mul_sum, this, i]; ring
  have k2 := k1 z.A (fun x hx => ⟨(e2 x hx).2.1, (e2 x hx).2.2.1, (e2 x hx).2.2.2.1⟩) h0
  have k3 : ∀ u ∈ Finset.range 12, h u * ev (cb4 Y.W z.e z.f z.A u) s t =
      (z.D : ℝ) * (h u * ev (cfL Y.W z.q.1 z.q.2.1 z.q.2.2.1 z.q.2.2.2 u) s t) := by
    intro u hu
    rw [ev_eq 0 Nat.cast_zero _ _ (e5 u (List.mem_range.mpr (Finset.mem_range.mp hu))) s t, ev_add, ev_add, ev_mul, ev_mul,
      hm, ev_add, ev_neg, ev_noS _ hS s 0 t, ev_smul]
    simp only [ev_cons, ev_nil]
    linear_combination (h u * ev (z.rho.getD u []) s t) * ha
  rw [Finset.sum_congr rfl k3, ← Finset.mul_sum, sum_cfL Y.W h s t q1 q2 q3 q4] at k2
  exact (mul_eq_zero.mp k2).resolve_left (by exact_mod_cast e4)

def hardB (HL : List HD) (e x : ℕ) (σ : ℕ → ℕ) : Bool :=
  HL.any fun z => Nat.beq z.x x && Nat.beq z.e e && (List.range 12).all fun v => Nat.beq (σ v) (gl z.f v)
end hardc

section core
deriving instance DecidableEq for Op, Pg
structure PD where
  G : Pg
  K : List (ℕ × ℕ)
  sd : List ℕ
  Kc : List (ℕ × ℕ × List ℕ)
  rg : List (List ℕ)

def okPD (Tx : List (ℕ × ℕ × ℕ)) (x : ℕ) (D : PD) : Prop :=
  D.G.x = x ∧ PgOK Tx D.G D.K D.sd ∧ okK Tx D.G.j D.sd D.K D.Kc ∧
  (∀ t ∈ Tx, t.1 ≠ D.G.j → t.2.1 ≠ D.G.j → t.2.2 ≠ D.G.j → t ∈ D.G.lx) ∧ D.G.bd = D.G.lx.length ∧
  (∀ g ∈ D.rg, okG Tx g)
instance (Tx : List (ℕ × ℕ × ℕ)) (x : ℕ) (D : PD) : Decidable (okPD Tx x D) := by unfold okPD; infer_instance

def okT (T : List (ℕ × ℕ × ℕ)) : Prop := ∀ t ∈ T, (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) ∧ t.1 < 12 ∧ t.2.1 < 12 ∧ t.2.2 < 12
instance (T : List (ℕ × ℕ × ℕ)) : Decidable (okT T) := by unfold okT; infer_instance

/-- all placements of `j` are covered -/
def okXs (Tx : List (ℕ × ℕ × ℕ)) (x : ℕ) (Ds : List PD) : Prop :=
  okT Tx ∧ (∀ D ∈ Ds, okPD Tx x D) ∧ ∀ v ∈ List.range 12, ∃ D ∈ Ds, ∃ g ∈ D.rg, gl g D.G.j = v
instance (Tx : List (ℕ × ℕ × ℕ)) (x : ℕ) (Ds : List PD) : Decidable (okXs Tx x Ds) := by unfold okXs; infer_instance

def pc (T : List (ℕ × ℕ × ℕ)) (j : ℕ) : ℕ :=
  ((Finset.range 12).filter fun v => v ≠ j ∧ ∃ u ∈ List.range 12, isT T j v u).card

structure Hyp (q : ℕ → Fin 4 → ℝ) (FF : Finset (Finset ℕ)) : Prop where
  a : ∀ S ∈ FF, S ⊆ Finset.range 13 ∧ S.card = 4
  b : ∀ S ∈ FF, ∀ a b c, a ∈ S → b ∈ S → c ∈ S → Dis a b c → ∀ u, u < 13 → (DzF q a b c u ↔ u ∈ S)

theorem tri_sub_eq {S S' : Finset ℕ} (h : S ⊆ S') (hc : S'.card ≤ S.card) : S = S' := Finset.eq_of_subset_of_card_le h hc

theorem card_tri {a b c : ℕ} (h : Dis a b c) : (tri a b c).card = 3 := by
  obtain ⟨h1, h2, h3⟩ := h; unfold tri; rw [Finset.card_eq_three]; exact ⟨a, b, c, h1, h2, h3, rfl⟩
theorem dis_of_card {a b c : ℕ} (h : (tri a b c).card = 3) : Dis a b c := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp [tri] at h <;>
    exact absurd h (ne_of_lt (lt_of_le_of_lt (Finset.card_insert_le _ _) (by simp)))
theorem mem_tri {a b c x : ℕ} : x ∈ tri a b c ↔ x = a ∨ x = b ∨ x = c := by simp [tri]
theorem isT_dis {T : List (ℕ × ℕ × ℕ)} (hT : okT T) {a b c : ℕ} (h : isT T a b c) : Dis a b c ∧ a < 12 ∧ b < 12 ∧ c < 12 := by
  obtain ⟨t, ht, e⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := hT t ht
  have hl : ∀ x ∈ tri a b c, x < 12 := by
    intro x hx; rw [← e, mem_tri] at hx; rcases hx with rfl | rfl | rfl <;> assumption
  exact ⟨dis_of_card (by rw [← e]; exact card_tri h1), hl a (by simp [tri]), hl b (by simp [tri]), hl c (by simp [tri])⟩
theorem isT_sw {T : List (ℕ × ℕ × ℕ)} {a b c : ℕ} (h : isT T a b c) : isT T a c b := by
  obtain ⟨t, ht, e⟩ := h; exact ⟨t, ht, by rw [e]; unfold tri; rw [Finset.pair_comm]⟩

/-- lines through both centres correspond -/
theorem link2 {T T' : List (ℕ × ℕ × ℕ)} {FF : Finset (Finset ℕ)} {σ τ : ℕ → ℕ} {z z' : ℕ}
    (h : Lab T z FF σ) (h' : Lab T' z' FF τ) (hT' : okT T') (hzz : z ≠ z')
    {j e u v u' v' : ℕ} (hj : σ j = z') (he : τ e = z) (hu : σ u = τ u') (hv : σ v = τ v')
    (le : e < 12) (lu' : u' < 12) (lv' : v' < 12)
    (hi : isT T j u v) : isT T' e u' v' := by
  obtain ⟨t, ht, e1⟩ := hi
  have hS := h.2.2.1 t ht
  rw [tri_im, e1, ← tri_im, hj, hu, hv] at hS
  obtain ⟨t', ht', e2⟩ := h'.2.2.2 _ hS (by simp [tri])
  refine ⟨t', ht', ?_⟩
  obtain ⟨g1, g2, g3, g4⟩ := hT' t' ht'
  have n : z' ∉ tri (τ t'.1) (τ t'.2.1) (τ t'.2.2) := by
    rw [mem_tri]; rintro (h | h | h)
    · exact (h'.1 _ g2).2 h.symm
    · exact (h'.1 _ g3).2 h.symm
    · exact (h'.1 _ g4).2 h.symm
  have hsub : tri t'.1 t'.2.1 t'.2.2 ⊆ tri e u' v' := by
    have key : ∀ x, x < 12 → τ x ∈ tri (τ t'.1) (τ t'.2.1) (τ t'.2.2) → x ∈ tri e u' v' := by
      intro x hx hm
      have h1 : τ x ∈ insert z (tri z' (τ u') (τ v')) := by rw [e2]; exact Finset.mem_insert_of_mem hm
      have h2 : τ x ≠ z' := fun h => n (h ▸ hm)
      simp only [Finset.mem_insert, mem_tri] at h1
      rw [mem_tri]
      rcases h1 with h1 | h1 | h1 | h1
      · left; exact h'.2.1 _ _ hx le (h1.trans he.symm)
      · exact absurd h1 h2
      · right; left; exact h'.2.1 _ _ hx lu' h1
      · right; right; exact h'.2.1 _ _ hx lv' h1
    intro x hx
    rw [mem_tri] at hx
    rcases hx with rfl | rfl | rfl
    · exact key _ g2 (by simp [tri])
    · exact key _ g3 (by simp [tri])
    · exact key _ g4 (by simp [tri])
  apply tri_sub_eq hsub
  rw [card_tri g1]
  exact Finset.card_le_three
end core

section final
theorem surj13 {T : List (ℕ × ℕ × ℕ)} {z : ℕ} {FF : Finset (Finset ℕ)} {σ : ℕ → ℕ} (h : Lab T z FF σ) (hz : z < 13)
    (u : ℕ) (hu : u < 13) (huz : u ≠ z) : ∃ v, v < 12 ∧ σ v = u := by
  have h1 : (Finset.range 12).image σ = (Finset.range 13).erase z := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      rw [Finset.mem_range] at hv
      rw [Finset.mem_erase, Finset.mem_range]; exact ⟨(h.1 v hv).2, (h.1 v hv).1⟩
    · rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem (Finset.mem_range.mpr hz)]
      · simp
      · intro a ha b hb hab
        simp only [Finset.coe_range, Set.mem_Iio] at ha hb
        exact h.2.1 a b ha hb hab
  have h2 : u ∈ (Finset.range 12).image σ := by
    rw [h1, Finset.mem_erase, Finset.mem_range]; exact ⟨huz, hu⟩
  obtain ⟨v, hv, e⟩ := Finset.mem_image.mp h2
  exact ⟨v, Finset.mem_range.mp hv, e⟩

theorem isT_ins {T : List (ℕ × ℕ × ℕ)} {z : ℕ} {FF : Finset (Finset ℕ)} {σ : ℕ → ℕ} (h : Lab T z FF σ) {a b c : ℕ}
    (hi : isT T a b c) : insert z (tri (σ a) (σ b) (σ c)) ∈ FF := by
  obtain ⟨t, ht, e⟩ := hi
  have := h.2.2.1 t ht
  rw [tri_im, e, ← tri_im] at this; exact this

theorem pc_eq {T T' : List (ℕ × ℕ × ℕ)} {FF : Finset (Finset ℕ)} {σ : ℕ → ℕ} {e j : ℕ}
    (hx : Lab T e FF σ) (hy : Lab T' 12 FF id) (hT : okT T) (hT' : okT T') (he : e < 12) (hj : j < 12) (hσ : σ j = 12) :
    pc T j = pc T' e := by
  unfold pc
  rw [← Finset.card_image_of_injOn (f := σ)]
  · congr 1
    ext w
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, List.mem_range]
    constructor
    · rintro ⟨v, ⟨hv, hvj, u, hu, hi⟩, rfl⟩
      obtain ⟨d1, _, _, _⟩ := isT_dis hT hi
      have hv13 := hx.1 v hv; have hu13 := hx.1 u hu
      have nv : σ v ≠ 12 := fun h => hvj (hx.2.1 _ _ hv hj (h.trans hσ.symm))
      have nu : σ u ≠ 12 := fun h => d1.2.1 (hx.2.1 _ _ hu hj (h.trans hσ.symm)).symm
      refine ⟨by omega, hv13.2, σ u, by omega, ?_⟩
      exact link2 hx hy hT' (by omega) hσ rfl rfl rfl he (by omega) (by omega) hi
    · rintro ⟨hw, hwe, u, hu, hi⟩
      obtain ⟨d1, _, _, _⟩ := isT_dis hT' hi
      obtain ⟨v, hv, ev⟩ := surj13 hx (by omega) w (by omega) hwe
      obtain ⟨u', hu', eu⟩ := surj13 hx (by omega) u (by omega) (fun h => d1.2.1 h.symm)
      refine ⟨v, ⟨hv, ?_, u', hu', ?_⟩, ev⟩
      · rintro rfl; omega
      · exact link2 hy hx hT (by omega) rfl hσ ev.symm eu.symm hj hv hu' hi
  · intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at ha hb
    exact hx.2.1 a b ha.1 hb.1 hab

theorem dz_mono {q : ℕ → Fin 4 → ℝ} {a b c d a' b' c' d' : ℕ} (h : DzF q a b c d)
    (ha : a' = a ∨ a' = b ∨ a' = c ∨ a' = d) (hb : b' = a ∨ b' = b ∨ b' = c ∨ b' = d)
    (hc : c' = a ∨ c' = b ∨ c' = c ∨ c' = d) (hd : d' = a ∨ d' = b ∨ d' = c ∨ d' = d) : DzF q a' b' c' d' := by
  obtain ⟨n, h0, h1, h2, h3, h4⟩ := h
  have : ∀ x, (x = a ∨ x = b ∨ x = c ∨ x = d) → dotProduct (q x) n = 0 := by
    rintro x (rfl | rfl | rfl | rfl) <;> assumption
  exact ⟨n, h0, this _ ha, this _ hb, this _ hc, this _ hd⟩

theorem dz_tri {q : ℕ → Fin 4 → ℝ} {a b c z u v w : ℕ} (h : DzF q a b c z) (hu : u ∈ tri a b c) (hv : v ∈ tri a b c)
    (hw : w ∈ tri a b c) : DzF q u v z w := by
  have k : ∀ x, x ∈ tri a b c → (x = a ∨ x = b ∨ x = c ∨ x = z) := by
    intro x hx; rw [mem_tri] at hx; rcases hx with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  exact dz_mono h (k u hu) (k v hv) (Or.inr (Or.inr (Or.inr rfl))) (k w hw)

set_option maxHeartbeats 4000000 in
theorem core (Y : YC) (hp : Y.p.Prime) (hp2 : Y.p ≤ 1048576) (hF : okF Y) (hN : okN Y) (hA : okA Y) (hD : okD Y)
    (hT : okT Y.T) (HL : List HD) (Tx : List (ℕ × ℕ × ℕ)) (x : ℕ) (Ds : List PD) (hX : okXs Tx x Ds)
    (e : ℕ) (he : e < 12) (hHL : ∀ z ∈ HL, z.x = x → okH Y Tx z)
    (hbd : ∀ D ∈ Ds, Y.T.length + D.G.bd ≤ 53) (Gs : List Pg)
    (hrun : ∀ w ∈ Y.sols, ∃ C : XC, C.e = e ∧ okXc Y.p w.2 Y.T C ∧ big Y w.2 C Gs (hardB HL e) = true)
    (hGs : ∀ D ∈ Ds, D.G ∈ Gs ∨ pc Tx D.G.j ≠ pc Y.T e)
    (q : ℕ → Fin 4 → ℝ) (FF : Finset (Finset ℕ)) (H : Hyp q FF) (hy : Lab Y.T 12 FF id)
    (σ0 : ℕ → ℕ) (hx0 : Lab Tx e FF σ0) : FF.card ≤ 53 := by
  classical
  obtain ⟨hTx, hDs, hrep⟩ := hX
  obtain ⟨v1, hv1, ev1⟩ := surj13 hx0 (by omega) 12 (by norm_num) (by omega)
  obtain ⟨D, hDm, g, hg, eg⟩ := hrep v1 (List.mem_range.mpr hv1)
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := hDs D hDm
  have hx1 := lab_comp hx0 g (p5 g hg)
  have hj1 : (fun v => σ0 (gl g v)) D.G.j = 12 := by dsimp only; rw [eg]; exact ev1
  generalize (fun v => σ0 (gl g v)) = σ1 at hx1 hj1
  have hjl : D.G.j < 12 := p1.2.2.2.1
  have hGm : D.G ∈ Gs := (hGs D hDm).resolve_right (fun h => h (pc_eq hx1 hy hTx hT he hjl hj1))
  -- coplanarity with the point 12
  have hz12 : ∀ a b c, isT Y.T a b c → DzF q a b c 12 := by
    intro a b c hi
    obtain ⟨d1, _, _, _⟩ := isT_dis hT hi
    exact (H.b _ (isT_ins hy hi) a b c (by simp [tri]) (by simp [tri]) (by simp [tri]) d1 12 (by norm_num)).mpr (by simp)
  have hn12 : ∀ a b c, a < 12 → b < 12 → c < 12 → cov Y.T a b c → ¬ DzF q a b c 12 := by
    rintro a b c ha hb hc ⟨hdis, t, ht, h2, hne⟩ hz
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h2
    rw [Finset.mem_inter] at hu hv
    have hS := hy.2.2.1 t ht
    have hw : ∃ w ∈ tri a b c, w ∉ tri t.1 t.2.1 t.2.2 := by
      by_contra hcon
      push Not at hcon
      exact hne (tri_sub_eq hcon (by rw [card_tri hdis]; exact Finset.card_le_three)).symm
    obtain ⟨w, hw1, hw2⟩ := hw
    have lt12 : ∀ y ∈ tri a b c, y < 12 := by
      intro y hy; rw [mem_tri] at hy; rcases hy with rfl | rfl | rfl <;> assumption
    have lu := lt12 u hu.2; have lv := lt12 v hv.2; have lw := lt12 w hw1
    have := (H.b _ hS u v 12 (Finset.mem_insert_of_mem hu.1) (Finset.mem_insert_of_mem hv.1) (by simp)
      ⟨huv, by omega, by omega⟩ w (by omega)).mp (by
        exact dz_tri hz hu.2 hv.2 hw1)
    rw [Finset.mem_insert] at this
    rcases this with h | h
    · omega
    · exact hw2 h
  obtain ⟨c1, c2, c3, c4, -, l1, l2, l3, l4⟩ := id hF
  obtain ⟨w, h, hdz, hw12, hh12, ⟨y1, hy1, ey1⟩, ⟨y2, hy2, ey2⟩, ⟨y3, hy3, ey3⟩, ey4, ha0, hb0, hc0⟩ :=
    frame q Y.fr.1 Y.fr.2.1 Y.fr.2.2.1 Y.fr.2.2.2 12 (hn12 _ _ _ l1 l2 l3 c1) (hn12 _ _ _ l1 l2 l4 c2)
      (hn12 _ _ _ l1 l3 l4 c3) (hn12 _ _ _ l2 l3 l4 c4)
  have d12 : ∀ a b c, d4 w h a b c 12 = - dv (w a) (w b) (w c) := by
    intro a b c; unfold d4 dt; rw [hw12, hh12]; unfold dv; ring
  have hRl : Rl Y.T w := by
    constructor
    · intro a b c hi
      have := (hdz _ _ _ _).mp (hz12 a b c hi)
      rw [d12, neg_eq_zero] at this; exact this
    · intro a b c ha hb hc hco h0
      exact hn12 a b c ha hb hc hco ((hdz _ _ _ _).mpr (by rw [d12, h0, neg_zero]))
  have s12 : ∀ v, v < 12 → v ≠ D.G.j → ∀ σ, Lab Tx e FF σ → σ D.G.j = 12 → σ v < 12 ∧ σ v ≠ e := by
    intro v hv hvj σ hσ hσj
    have h1 := hσ.1 v hv
    have h2 : σ v ≠ 12 := fun h => hvj (hσ.2.1 _ _ hv hjl (h.trans hσj.symm))
    exact ⟨by omega, h1.2⟩
  have hh : ∃ u, u < 12 ∧ h u ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨_, _, _, _, _, g6, _, g8, g9, c0, g10, g11⟩ := p1
    have hS := isT_ins hx1 g11
    obtain ⟨dd, _, _, _⟩ := isT_dis hTx g11
    obtain ⟨a1, a2⟩ := s12 _ (g6 _ g8).1 (g6 _ g8).2 σ1 hx1 hj1
    obtain ⟨b1, b2⟩ := s12 _ (g6 _ g9).1 (g6 _ g9).2 σ1 hx1 hj1
    obtain ⟨e1, e2⟩ := s12 _ (g6 _ g10).1 (g6 _ g10).2 σ1 hx1 hj1
    have : ∃ u ∈ Finset.range 12, u ∉ insert e (tri (σ1 (D.sd.getD 0 0)) (σ1 (D.sd.getD 1 0)) (σ1 c0)) := by
      by_contra hc2
      push Not at hc2
      have := Finset.card_le_card (show Finset.range 12 ⊆ _ from hc2)
      rw [(H.a _ hS).2] at this; simp at this
    obtain ⟨u, hu, hun⟩ := this
    rw [Finset.mem_range] at hu
    apply hun
    apply (H.b _ hS (σ1 (D.sd.getD 0 0)) (σ1 (D.sd.getD 1 0)) (σ1 c0) (by simp [tri]) (by simp [tri]) (by simp [tri])
      ⟨fun h => dd.1 (hx1.2.1 _ _ (g6 _ g8).1 (g6 _ g9).1 h), fun h => dd.2.1 (hx1.2.1 _ _ (g6 _ g8).1 (g6 _ g10).1 h),
        fun h => dd.2.2 (hx1.2.1 _ _ (g6 _ g9).1 (g6 _ g10).1 h)⟩ u (by omega)).mp
    rw [hdz]; unfold d4; rw [hcon _ a1, hcon _ b1, hcon _ e1, hcon _ hu]; ring
  obtain ⟨s, t, hR, hm, has, k, _, _, W, hk, hW, hnt, hd4, hdt⟩ := yred Y hp w h hRl hF hN hA hD
    ⟨y1, hy1, by rw [ey1]; simp [sc]⟩ ⟨y2, hy2, by rw [ey2]; simp [sc]⟩ ⟨y3, hy3, by rw [ey3]; simp [sc]⟩
    ⟨1, one_ne_zero, by rw [ey4]; simp [sc]⟩ ha0 hb0 hc0 hh
  obtain ⟨C, hCe, hC, hbig⟩ := hrun W hW
  subst hCe
  have hP := okXc_pr (k := k) hp.one_lt.le hC
  obtain ⟨q1, -, -, -, -, -, -, -, -, q2⟩ := id hC
  have q2' := fun u (hu : u < 12) (hue : u ≠ C.e) => q2 u (List.mem_range.mpr hu) hue
  obtain ⟨σ, hx, hj, hK⟩ := xmin hx1 p2 hj1 (gl C.cl) (fun u hu hue => by
    obtain ⟨_, _, _, _, ⟨a, b⟩, _⟩ := q2' u hu hue; omega)
  have hs := fun v hv hvj => s12 v hv hvj σ hx hj
  have hne12 : C.e ≠ 12 := by omega
  have hKF : KF Tx D.G.j C.X (fun v => gl C.cl (σ v)) := by
    constructor
    · intro u v hu hv hi
      obtain ⟨d1, _, _, _⟩ := isT_dis hTx hi
      obtain ⟨a1, a2⟩ := hs u hu d1.1.symm
      obtain ⟨b1, b2⟩ := hs v hv d1.2.1.symm
      exact ((q2' _ a1 a2).2.2.2.2.2.2 _ (List.mem_range.mpr b1) b2 (fun h => d1.2.2 (hx.2.1 _ _ hu hv h))).mpr
        (link2 hx hy hT hne12 hj rfl rfl rfl he a1 b1 hi)
    · intro u v hu hv huj hvj huv hcl
      obtain ⟨a1, a2⟩ := hs u hu huj
      obtain ⟨b1, b2⟩ := hs v hv hvj
      have := ((q2' _ a1 a2).2.2.2.2.2.2 _ (List.mem_range.mpr b1) b2 (fun h => huv (hx.2.1 _ _ hu hv h))).mp hcl
      exact link2 hy hx hTx (Ne.symm hne12) rfl hj rfl rfl hjl hu hv this
    · rintro v hv hvj ⟨u, hu, hi⟩
      obtain ⟨d1, _, _, _⟩ := isT_dis hTx hi
      rw [List.mem_range] at hu
      obtain ⟨a1, a2⟩ := hs u hu d1.1.symm
      obtain ⟨b1, b2⟩ := hs v hv hvj
      exact (q2' _ b1 b2).2.2.2.2.2.1.mpr ⟨σ u, List.mem_range.mpr a1,
        isT_sw (link2 hx hy hT hne12 hj rfl rfl rfl he a1 b1 hi)⟩
    · intro v hv hvj hno
      obtain ⟨b1, b2⟩ := hs v hv hvj
      refine ⟨?_, (q2' _ b1 b2).2.2.2.2.1.1⟩
      by_contra hlt
      obtain ⟨u, hu, hi⟩ := (q2' _ b1 b2).2.2.2.2.2.1.mp (not_le.mp hlt)
      rw [List.mem_range] at hu
      obtain ⟨d1, _, _, _⟩ := isT_dis hT hi
      obtain ⟨u', hu', eu⟩ := surj13 hx (by omega) u (by omega) d1.2.1.symm
      apply hno
      exact ⟨u', List.mem_range.mpr hu', isT_sw (link2 hy hx hTx (Ne.symm hne12) rfl hj rfl eu.symm hjl hv hu' hi)⟩
  have hinj3 : ∀ a b c, a < 12 → b < 12 → c < 12 → Dis a b c → Dis (σ a) (σ b) (σ c) := by
    intro a b c ha hb hc hd
    exact ⟨fun h => hd.1 (hx.2.1 _ _ ha hb h), fun h => hd.2.1 (hx.2.1 _ _ ha hc h), fun h => hd.2.2 (hx.2.1 _ _ hb hc h)⟩
  -- planes through e
  have hze : ∀ a b c, a < 12 → b < 12 → c < 12 → a ≠ D.G.j → b ≠ D.G.j → c ≠ D.G.j → isT Tx a b c →
      d4 w h C.e (σ a) (σ b) (σ c) = 0 ∧ dt w C.e (σ a) (σ b) ≠ 0 := by
    intro a b c ha hb hc haj hbj hcj hi
    obtain ⟨d1, _, _, _⟩ := isT_dis hTx hi
    have hS := isT_ins hx hi
    obtain ⟨a1, a2⟩ := hs a ha haj; obtain ⟨b1, b2⟩ := hs b hb hbj; obtain ⟨e1, e2⟩ := hs c hc hcj
    have hd := hinj3 a b c ha hb hc d1
    have key := H.b _ hS C.e (σ a) (σ b) (by simp) (by simp [tri]) (by simp [tri]) ⟨a2.symm, b2.symm, hd.1⟩
    refine ⟨(hdz _ _ _ _).mp ((key (σ c) (by omega)).mpr (by simp [tri])), ?_⟩
    intro h0
    have h1 := (key 12 (by norm_num)).mp ((hdz _ _ _ _).mpr (by
      rw [d12]; have : dv (w C.e) (w (σ a)) (w (σ b)) = 0 := h0
      rw [this, neg_zero]))
    simp only [Finset.mem_insert, mem_tri] at h1
    omega
  unfold big at hbig
  rw [mkQ_eq, List.append_nil] at hbig
  have hchk := List.all_eq_true.mp hbig D.G hGm
  obtain ⟨σ'', hag, hres⟩ := kmain (k := k) Tx W.2 C.X q1 hp.one_lt.le hp2 (gl C.cl) C.e he hP
    (fun u hu hue => (q2' u hu hue).2.2.2.1) hk hnt D.G D.K D.sd p1 σ hj hs hx.2.1 hKF hK
    (by
      intro a b c ha hb hc haj hbj hcj hi
      obtain ⟨z1, z2⟩ := hze a b c ha hb hc haj hbj hcj hi
      obtain ⟨d1, _, _, _⟩ := isT_dis hTx hi
      obtain ⟨a1, a2⟩ := hs a ha haj; obtain ⟨b1, b2⟩ := hs b hb hbj; obtain ⟨e1, e2⟩ := hs c hc hcj
      exact ⟨hd4 _ _ _ _ he a1 b1 e1 z1, hdt _ _ _ he a1 b1 a2.symm b2.symm (hinj3 a b c ha hb hc d1).1 z2⟩)
    _ (by
      intro r hr
      rw [List.mem_reverse, List.mem_map] at hr
      obtain ⟨⟨a, b, c, d⟩, hm, rfl⟩ := hr
      have := (mem_allQ a b c d).mp (List.mem_filter.mp hm).1
      exact ⟨this.1, this.2.1, this.2.2.1, rfl⟩) _ _ hchk
  rcases hres with hhard | hres
  · exfalso
    unfold hardB at hhard
    obtain ⟨z, hz, hzz⟩ := List.any_eq_true.mp hhard
    rw [Bool.and_eq_true, Bool.and_eq_true] at hzz
    obtain ⟨⟨z1, z2⟩, z3⟩ := hzz
    have hzH := hHL z hz ((beq_t z1).trans p0)
    have z2 := beq_t z2
    have z3 : ∀ v, v < 12 → gl z.f v = σ v := by
      intro v hv
      rw [← hag v hv]; exact (beq_t (List.all_eq_true.mp z3 v (List.mem_range.mpr hv))).symm
    have hR' : ∀ u, ∃ l : ℝ, u < 12 → l ≠ 0 ∧ w u = sc l (ev3 (gW Y.W u) s t) := by
      intro u; by_cases hu : u < 12
      · obtain ⟨l, h1, h2⟩ := hR u hu; exact ⟨l, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨0, fun h => absurd h hu⟩
    choose l hl using hR'
    have hsc : ∀ a b c d, a < 12 → b < 12 → c < 12 → d < 12 → (d4 w h a b c d = 0 ↔
        d4 (fun u => ev3 (gW Y.W u) s t) (fun u => h u / l u) a b c d = 0) := by
      intro a b c d ha hb hc hd
      obtain ⟨la, ea⟩ := hl a ha; obtain ⟨lb, eb⟩ := hl b hb
      obtain ⟨lc, ec⟩ := hl c hc; obtain ⟨ld, ed⟩ := hl d hd
      have : d4 w h a b c d = (l a * l b * l c * l d) * d4 (fun u => ev3 (gW Y.W u) s t) (fun u => h u / l u) a b c d := by
        unfold d4 dt; rw [ea, eb, ec, ed]; unfold sc; field_simp
      rw [this, mul_eq_zero]
      exact ⟨fun h => h.resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero la lb) lc) ld), Or.inr⟩
    have hq := hard_z Y hA.2.2.2.2.1 Tx z hzH s t (fun u => h u / l u) hm has (by
      intro r hr
      obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := hzH.2.1 r hr
      rw [← hsc _ _ _ _ (by omega) r2 r3 r4, z3 _ r5, z3 _ r6, z3 _ r7, z2]
      have := isT_ins hx (⟨r.2, r1, rfl⟩ : isT Tx r.2.1 r.2.2.1 r.2.2.2)
      obtain ⟨d1, _, _, _⟩ := isT_dis hTx (⟨r.2, r1, rfl⟩ : isT Tx r.2.1 r.2.2.1 r.2.2.2)
      have hd := hinj3 _ _ _ r5 r6 r7 d1
      exact (hdz _ _ _ _).mp ((H.b _ this C.e _ _ (by simp) (by simp [tri]) (by simp [tri])
        ⟨(hx.1 _ r5).2.symm, (hx.1 _ r6).2.symm, hd.1⟩ _ (by have := (hx.1 _ r7).1; omega)).mpr (by simp [tri])))
    obtain ⟨_, _, ⟨m1, m2, m3, m4⟩, ⟨t0, ht0, et0⟩, n1, n2, n3, _, _⟩ := hzH
    rw [← hsc _ _ _ _ m1 m2 m3 m4] at hq
    have hi : isT Y.T z.q.1 z.q.2.1 z.q.2.2.1 := ⟨t0, ht0, by rw [et0]⟩
    obtain ⟨d1, _, _, _⟩ := isT_dis hT hi
    have := (H.b _ (isT_ins hy hi) _ _ _ (by simp [tri]) (by simp [tri]) (by simp [tri]) d1 _ (by omega)).mp ((hdz _ _ _ _).mpr hq)
    simp only [id, Finset.mem_insert, mem_tri] at this
    omega
  · have hSepF : Sep FF := by
      intro S hS S' hS' a b c hd h1 h2
      have m1 : ∀ y, y ∈ tri a b c → y ∈ S := fun y hy => h1 hy
      have m2 : ∀ y, y ∈ tri a b c → y ∈ S' := fun y hy => h2 hy
      ext u
      constructor
      · intro hu
        have hu13 := Finset.mem_range.mp ((H.a S hS).1 hu)
        exact (H.b S' hS' a b c (m2 _ (by simp [tri])) (m2 _ (by simp [tri])) (m2 _ (by simp [tri])) hd u hu13).mp
          ((H.b S hS a b c (m1 _ (by simp [tri])) (m1 _ (by simp [tri])) (m1 _ (by simp [tri])) hd u hu13).mpr hu)
      · intro hu
        have hu13 := Finset.mem_range.mp ((H.a S' hS').1 hu)
        exact (H.b S hS a b c (m1 _ (by simp [tri])) (m1 _ (by simp [tri])) (m1 _ (by simp [tri])) hd u hu13).mp
          ((H.b S' hS' a b c (m2 _ (by simp [tri])) (m2 _ (by simp [tri])) (m2 _ (by simp [tri])) hd u hu13).mpr hu)
    have hlx : ∀ t ∈ D.G.lx, t ∈ Tx := fun t ht => (p1.2.2.2.2.2.2.1 t ht).1
    have hR0 := hres (FF.filter fun S => 12 ∉ S ∧ C.e ∉ S)
      (fun S hS S' hS' => hSepF S (Finset.mem_filter.mp hS).1 S' (Finset.mem_filter.mp hS').1) (by
        intro S hS
        obtain ⟨hS, hS12, hSe⟩ := Finset.mem_filter.mp hS
        obtain ⟨s13, s4⟩ := H.a S hS
        obtain ⟨a, b, c, d, hab, hbc, hcd, eS⟩ := sort4 S s4
        have ma : a ∈ S := by rw [eS]; simp
        have mb : b ∈ S := by rw [eS]; simp
        have mc : c ∈ S := by rw [eS]; simp
        have md : d ∈ S := by rw [eS]; simp
        have lt : ∀ y ∈ S, y < 12 ∧ y ≠ C.e := by
          intro y hy
          have := Finset.mem_range.mp (s13 hy)
          have h1 : y ≠ 12 := fun h => hS12 (h ▸ hy)
          exact ⟨by omega, fun h => hSe (h ▸ hy)⟩
        have la := lt a ma; have lb := lt b mb; have lc := lt c mc; have ld := lt d md
        refine ⟨⟨(a, b, c, d), ?_, eS, la, lb, lc, ld, ?_⟩, ?_⟩
        · rw [List.mem_reverse]
          apply List.mem_map_of_mem
          unfold QLe
          rw [List.mem_filter]
          refine ⟨(mem_allQ a b c d).mpr ⟨hab, hbc, hcd, ld.1⟩, ?_⟩
          have nb : ∀ y, y ≠ C.e → Nat.beq y C.e = false := by
            intro y hy
            cases hh : Nat.beq y C.e with
            | false => rfl
            | true => exact absurd (beq_t hh) hy
          simp only [nb a la.2, nb b lb.2, nb c lc.2, nb d ld.2, Bool.or_false, Bool.not_false, Bool.true_and]
          rw [Bool.not_eq_true', ← Bool.not_eq_true, List.any_eq_true]
          rintro ⟨t, ht, hsu⟩
          have hsub := sup_sub (q := ⟨a, b, c, d, 2 ^ a + 2 ^ b + 2 ^ c + 2 ^ d, 0, 0, 0, 0⟩) ⟨hab, hbc, hcd, rfl⟩ (hT t ht).1 hsu
          have hsub2 : tri t.1 t.2.1 t.2.2 ⊆ S := by rw [eS]; exact hsub
          have := hSepF S hS _ (hy.2.2.1 t ht) _ _ _ (hT t ht).1 hsub2 (Finset.subset_insert _ _)
          exact hS12 (by rw [this]; simp)
        · exact hd4 _ _ _ _ la.1 lb.1 lc.1 ld.1 ((hdz _ _ _ _).mp ((H.b S hS a b c ma mb mc
            ⟨by omega, by omega, by omega⟩ d (by have := ld.1; omega)).mpr md))
        · intro t ht hsub
          obtain ⟨u1, u2, u3, u4⟩ := hTx t (hlx t ht)
          have := hSepF S hS _ (hx.2.2.1 t (hlx t ht)) _ _ _ (hinj3 _ _ _ u2 u3 u4 u1) hsub (Finset.subset_insert _ _)
          exact hSe (by rw [this]; simp))
    have h1 : (FF.filter fun S => 12 ∈ S).card ≤ Y.T.length := by
      have : (FF.filter fun S => 12 ∈ S) ⊆ (Y.T.map fun t => insert 12 (tri t.1 t.2.1 t.2.2)).toFinset := by
        intro S hS
        obtain ⟨hS, h12⟩ := Finset.mem_filter.mp hS
        obtain ⟨t, ht, e⟩ := hy.2.2.2 S hS h12
        rw [List.mem_toFinset, List.mem_map]; exact ⟨t, ht, e.symm⟩
      exact (Finset.card_le_card this).trans ((List.toFinset_card_le _).trans (by simp))
    have h2 : (FF.filter fun S => 12 ∉ S ∧ C.e ∈ S).card ≤ D.G.lx.length := by
      have : (FF.filter fun S => 12 ∉ S ∧ C.e ∈ S) ⊆
          (D.G.lx.map fun t => insert C.e (tri (σ t.1) (σ t.2.1) (σ t.2.2))).toFinset := by
        intro S hS
        obtain ⟨hS, h12, hSe⟩ := Finset.mem_filter.mp hS
        obtain ⟨t, ht, e⟩ := hx.2.2.2 S hS hSe
        rw [List.mem_toFinset, List.mem_map]
        refine ⟨t, p3 t ht ?_ ?_ ?_, e.symm⟩
        · intro h; apply h12; rw [e, h, hj]; simp [tri]
        · intro h; apply h12; rw [e, h, hj]; simp [tri]
        · intro h; apply h12; rw [e, h, hj]; simp [tri]
      exact (Finset.card_le_card this).trans ((List.toFinset_card_le _).trans (by simp))
    have h3 := Finset.card_filter_add_card_filter_not (s := FF) (fun S => 12 ∈ S)
    have h4 := Finset.card_filter_add_card_filter_not (s := FF.filter fun S => ¬ 12 ∈ S) (fun S => C.e ∈ S)
    rw [Finset.filter_filter, Finset.filter_filter] at h4
    have h5 := hbd D hDm
    omega
end final

section glue
abbrev V4 := ℝ × ℝ × ℝ × ℝ
def Cn {n : ℕ} (p : Fin n → Prop) : ℕ := (@Finset.filter _ p (fun i => Classical.propDecidable (p i)) Finset.univ).card
def Mv (P : Fin 13 → V4) (n : V4) (u : Fin 13) : Prop :=
  n.1*(P u).1+n.2.1*(P u).2.1+n.2.2.1*(P u).2.2.1+n.2.2.2*(P u).2.2.2 = 0
def Ee (P : Fin 13 → V4) (S : Fin 13 → Prop) : Prop := Cn S = 4 ∧ ∃ n : V4, n ≠ (0,0,0,0) ∧ ∀ u, Mv P n u ↔ S u
def AP (P : Fin 13 → V4) {m : ℕ} (s : Fin 13 → Fin m → Prop) (i : Fin 13) (r : ℕ) : Prop :=
  let n : ℕ := if r < 2^216 then 18 else 19
  Cn (s i) = n ∧ ∃ f : Fin 12 → Fin 13, Function.Injective f ∧ (∀ u, f u ≠ i) ∧ ∀ a : ℕ, a < n →
    let d := fun b : ℕ => f (Fin.ofNat 12 ((r >>> (12*a+b))%16))
    Ee P (fun u => u = i ∨ u = d 8 ∨ u = d 4 ∨ u = d 0)
def okU (r : ℕ) (T : List (ℕ × ℕ × ℕ)) : Prop :=
  okT T ∧ (if r < 2^216 then 18 else 19) = T.length ∧ (T.map fun t => tri t.1 t.2.1 t.2.2).Nodup ∧
  ∀ t ∈ T, ∃ a ∈ List.range T.length, tri ((r >>> (12*a+8))%16) ((r >>> (12*a+4))%16) ((r >>> (12*a+0))%16) = tri t.1 t.2.1 t.2.2
instance (r : ℕ) (T : List (ℕ × ℕ × ℕ)) : Decidable (okU r T) := by unfold okU; infer_instance

theorem ap_iff {P : Fin 13 → V4} {m : ℕ} {s : Fin 13 → Fin m → Prop} {i : Fin 13} {r : ℕ} {T : List (ℕ × ℕ × ℕ)}
    (hU : okU r T) (h : AP P s i r) : Cn (s i) = T.length ∧ ∃ f : ℕ → Fin 13, (∀ u v, u < 12 → v < 12 → f u = f v → u = v) ∧
      (∀ u, f u ≠ i) ∧ ∀ t ∈ T, Ee P (fun u => u = i ∨ u = f t.1 ∨ u = f t.2.1 ∨ u = f t.2.2) := by
  obtain ⟨_, u1, _, u2⟩ := hU
  obtain ⟨h1, f, h2, h3, h4⟩ := h
  refine ⟨h1.trans u1, fun u => f (Fin.ofNat 12 u), ?_, fun u => h3 _, ?_⟩
  · intro u v hu hv e
    have := congrArg Fin.val (h2 e)
    simpa [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] using this
  · intro t ht
    obtain ⟨a, ha, e⟩ := u2 t ht
    have h5 := h4 a (by rw [u1]; exact List.mem_range.mp ha)
    have key : ∀ (x y z : ℕ) (u : Fin 13), (u = f (Fin.ofNat 12 x) ∨ u = f (Fin.ofNat 12 y) ∨ u = f (Fin.ofNat 12 z)) ↔
        ∃ w ∈ tri x y z, u = f (Fin.ofNat 12 w) := by
      intro x y z u; simp [tri]
    have e2 : (fun u => u = i ∨ u = f (Fin.ofNat 12 t.1) ∨ u = f (Fin.ofNat 12 t.2.1) ∨ u = f (Fin.ofNat 12 t.2.2)) =
        (fun u => u = i ∨ u = f (Fin.ofNat 12 ((r >>> (12*a+8))%16)) ∨ u = f (Fin.ofNat 12 ((r >>> (12*a+4))%16)) ∨
          u = f (Fin.ofNat 12 ((r >>> (12*a+0))%16))) := by
      funext u; rw [key, key, e]
    rw [e2]; exact h5

theorem lab_mk {T : List (ℕ × ℕ × ℕ)} {z : ℕ} {FF : Finset (Finset ℕ)} {σ : ℕ → ℕ} (hT : okT T)
    (hn : (T.map fun t => tri t.1 t.2.1 t.2.2).Nodup)
    (h1 : ∀ v, v < 12 → σ v < 13 ∧ σ v ≠ z) (h2 : ∀ u v, u < 12 → v < 12 → σ u = σ v → u = v)
    (h3 : ∀ t ∈ T, insert z (tri (σ t.1) (σ t.2.1) (σ t.2.2)) ∈ FF)
    (hc : (FF.filter fun S => z ∈ S).card = T.length) : Lab T z FF σ := by
  classical
  refine ⟨h1, h2, h3, ?_⟩
  have hsub : ((T.map fun t => tri t.1 t.2.1 t.2.2).toFinset).image (fun S => insert z (S.image σ)) ⊆ FF.filter fun S => z ∈ S := by
    intro S hS
    obtain ⟨S', hS', rfl⟩ := Finset.mem_image.mp hS
    rw [List.mem_toFinset, List.mem_map] at hS'
    obtain ⟨t, ht, rfl⟩ := hS'
    rw [← tri_im, Finset.mem_filter]
    exact ⟨h3 t ht, Finset.mem_insert_self _ _⟩
  have hlt : ∀ S ∈ (T.map fun t => tri t.1 t.2.1 t.2.2).toFinset, ∀ v ∈ S, v < 12 := by
    intro S hS v hv
    rw [List.mem_toFinset, List.mem_map] at hS
    obtain ⟨t, ht, rfl⟩ := hS
    obtain ⟨_, a, b, c⟩ := hT t ht
    rw [mem_tri] at hv; rcases hv with rfl | rfl | rfl <;> assumption
  have hinj : Set.InjOn (fun S : Finset ℕ => insert z (S.image σ)) ((T.map fun t => tri t.1 t.2.1 t.2.2).toFinset : Set (Finset ℕ)) := by
    have one : ∀ S ∈ (T.map fun t => tri t.1 t.2.1 t.2.2).toFinset, ∀ S' ∈ (T.map fun t => tri t.1 t.2.1 t.2.2).toFinset,
        insert z (S.image σ) = insert z (S'.image σ) → S ⊆ S' := by
      intro S hS S' hS' e v hv
      have hv12 := hlt S hS v hv
      have : σ v ∈ insert z (S'.image σ) := by rw [← e]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hv)
      rw [Finset.mem_insert, Finset.mem_image] at this
      rcases this with h | ⟨w, hw, ew⟩
      · exact absurd h (h1 v hv12).2
      · rw [← h2 w v (hlt S' hS' w hw) hv12 ew]; exact hw
    intro S hS S' hS' e
    exact Finset.Subset.antisymm (one S hS S' hS' e) (one S' hS' S hS e.symm)
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [hc, Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hn, List.length_map])
  intro S hS hz
  have : S ∈ FF.filter fun S => z ∈ S := Finset.mem_filter.mpr ⟨hS, hz⟩
  rw [← heq] at this
  obtain ⟨S', hS', rfl⟩ := Finset.mem_image.mp this
  rw [List.mem_toFinset, List.mem_map] at hS'
  obtain ⟨t, ht, rfl⟩ := hS'
  exact ⟨t, ht, by rw [tri_im]⟩

def qv (P : Fin 13 → V4) (g : ℕ → Fin 13) (u : ℕ) : Fin 4 → ℝ := ![(P (g u)).1, (P (g u)).2.1, (P (g u)).2.2.1, (P (g u)).2.2.2]
theorem qv_dot (P : Fin 13 → V4) (g : ℕ → Fin 13) (u : ℕ) (n : V4) :
    dotProduct (qv P g u) ![n.1, n.2.1, n.2.2.1, n.2.2.2] = 0 ↔ Mv P n (g u) := by
  unfold Mv qv
  simp only [dotProduct, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor <;> intro h <;> linarith

theorem dz_mv (P : Fin 13 → V4) (g : ℕ → Fin 13) (a b c u : ℕ) :
    DzF (qv P g) a b c u ↔ ∃ n : V4, n ≠ (0,0,0,0) ∧ Mv P n (g a) ∧ Mv P n (g b) ∧ Mv P n (g c) ∧ Mv P n (g u) := by
  constructor
  · rintro ⟨n, h0, h1, h2, h3, h4⟩
    have hn : n = ![n 0, n 1, n 2, n 3] := by ext k; fin_cases k <;> rfl
    rw [hn] at h1 h2 h3 h4
    refine ⟨(n 0, n 1, n 2, n 3), ?_, (qv_dot P g a (n 0, n 1, n 2, n 3)).mp h1, (qv_dot P g b (n 0, n 1, n 2, n 3)).mp h2,
      (qv_dot P g c (n 0, n 1, n 2, n 3)).mp h3, (qv_dot P g u (n 0, n 1, n 2, n 3)).mp h4⟩
    intro e
    simp only [Prod.mk.injEq] at e
    apply h0; rw [hn, e.1, e.2.1, e.2.2.1, e.2.2.2]; ext k; fin_cases k <;> rfl
  · rintro ⟨n, h0, h1, h2, h3, h4⟩
    refine ⟨![n.1, n.2.1, n.2.2.1, n.2.2.2], ?_, (qv_dot P g a n).mpr h1, (qv_dot P g b n).mpr h2, (qv_dot P g c n).mpr h3, (qv_dot P g u n).mpr h4⟩
    intro e
    apply h0
    have k := fun i => congrFun e i
    have k0 := k 0; have k1 := k 1; have k2 := k 2; have k3 := k 3
    simp at k0 k1 k2 k3
    exact Prod.ext k0 (Prod.ext k1 (Prod.ext k2 k3))

/-- n and w both kill a, b, c, which have rank 3 : then the kernels agree -/
theorem par (P : Fin 13 → V4) (hl : ∀ a b c, (a ≠ b ∧ a ≠ c ∧ b ≠ c) → ∃ n, Mv P n a ∧ Mv P n b ∧ ¬ Mv P n c)
    (a b c u : Fin 13) (hd : a ≠ b ∧ a ≠ c ∧ b ≠ c) (n w : V4) (hn : n ≠ (0,0,0,0))
    (n1 : Mv P n a) (n2 : Mv P n b) (n3 : Mv P n c) (n4 : Mv P n u) (w1 : Mv P w a) (w2 : Mv P w b) (w3 : Mv P w c) : Mv P w u := by
  obtain ⟨p, p1, p2, p3⟩ := hl a b c hd
  obtain ⟨q, q1, q2, q3⟩ := hl a c b ⟨hd.2.1, hd.1, hd.2.2.symm⟩
  obtain ⟨r, r1, r2, r3⟩ := hl b c a ⟨hd.2.2, hd.1.symm, hd.2.1.symm⟩
  by_contra hw
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![![r.1,r.2.1,r.2.2.1,r.2.2.2], ![q.1,q.2.1,q.2.2.1,q.2.2.2], ![p.1,p.2.1,p.2.2.1,p.2.2.2], ![w.1,w.2.1,w.2.2.1,w.2.2.2]]
  let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![![(P a).1,(P b).1,(P c).1,(P u).1], ![(P a).2.1,(P b).2.1,(P c).2.1,(P u).2.1],
    ![(P a).2.2.1,(P b).2.2.1,(P c).2.2.1,(P u).2.2.1], ![(P a).2.2.2,(P b).2.2.2,(P c).2.2.2,(P u).2.2.2]]
  have hAB : (A * B).det ≠ 0 := by
    unfold Mv at *
    have ht : (A * B).BlockTriangular id := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp at hxy <;>
        simp [A, B, Matrix.mul_apply, Fin.sum_univ_four] <;> assumption
    rw [Matrix.det_of_upperTriangular ht, Fin.prod_univ_four]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_ <;>
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_four] <;> assumption
  rw [Matrix.det_mul] at hAB
  have hB := right_ne_zero_of_mul hAB
  have hz : Matrix.vecMul ![n.1,n.2.1,n.2.2.1,n.2.2.2] B = 0 := by
    unfold Mv at *
    ext k
    fin_cases k <;> simp [B, Matrix.vecMul, dotProduct, Fin.sum_univ_four] <;> assumption
  have := Matrix.eq_zero_of_vecMul_eq_zero hB hz
  apply hn
  have k0 := congrFun this 0; have k1 := congrFun this 1; have k2 := congrFun this 2; have k3 := congrFun this 3
  simp at k0 k1 k2 k3
  exact Prod.ext k0 (Prod.ext k1 (Prod.ext k2 k3))

theorem glue (P : Fin 13 → V4) (i j : Fin 13)
    (hl : ∀ a b c, (a ≠ b ∧ a ≠ c ∧ b ≠ c) → ∃ n, Mv P n a ∧ Mv P n b ∧ ¬ Mv P n c) (hij : i ≠ j)
    (m : ℕ) (s : Fin 13 → Fin m → Prop) (hE : ∀ t, Ee P (fun u => s u t))
    (hd : ∀ t v, (∀ u, s u t ↔ s u v) → t = v) (hc : ∀ S, Ee P S → ∃ t, ∀ u, s u t ↔ S u)
    (rx ry : ℕ) (Tx Ty : List (ℕ × ℕ × ℕ)) (ux : okU rx Tx) (uy : okU ry Ty) (rp : List ℕ) (Ls : List (List ℕ))
    (hrp : (∀ L ∈ Ls, okG Ty L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp, e < 12 ∧ ∃ L ∈ Ls, gl L e = v)
    (hcore : ∀ e ∈ rp, ∀ q FF, Hyp q FF → Lab Ty 12 FF id → ∀ σ0, Lab Tx e FF σ0 → FF.card ≤ 53)
    (hx : AP P s i rx) (hy : AP P s j ry) : m ≤ 53 := by
  classical
  obtain ⟨cx, fx, x1, x2, x3⟩ := ap_iff ux hx
  obtain ⟨cy, fy, y1, y2, y3⟩ := ap_iff uy hy
  -- surjectivity of a labelling
  have hsur : ∃ v, v < 12 ∧ fy v = i := by
    have h1 : (Finset.range 12).image fy = Finset.univ.erase j := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hw
        exact Finset.mem_erase.mpr ⟨y2 v, Finset.mem_univ _⟩
      · rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem (Finset.mem_univ _)]
        · simp
        · intro a ha b hb hab
          simp only [Finset.coe_range, Set.mem_Iio] at ha hb
          exact y1 a b ha hb hab
    have h2 : i ∈ (Finset.range 12).image fy := by rw [h1]; exact Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩
    obtain ⟨v, hv, e⟩ := Finset.mem_image.mp h2
    exact ⟨v, Finset.mem_range.mp hv, e⟩
  obtain ⟨v0, hv0, ev0⟩ := hsur
  obtain ⟨e, he, he12, L, hL, eL⟩ := hrp.2 v0 (List.mem_range.mpr hv0)
  obtain ⟨g1, g2, g3, g4⟩ := hrp.1 L hL
  have g1' : ∀ v, v < 12 → gl L v < 12 := fun v hv => g1 v (List.mem_range.mpr hv)
  let g : ℕ → Fin 13 := fun u => if u < 12 then fy (gl L u) else j
  have gl12 : ∀ u, u < 12 → g u = fy (gl L u) := fun u hu => by simp [g, hu]
  have g12 : g 12 = j := by simp [g]
  have ge : g e = i := by rw [gl12 e he12, eL, ev0]
  have ginj : ∀ u v, u < 13 → v < 13 → g u = g v → u = v := by
    intro u v hu hv h
    by_cases h1 : u < 12 <;> by_cases h2 : v < 12
    · rw [gl12 u h1, gl12 v h2] at h
      exact g2 u (List.mem_range.mpr h1) v (List.mem_range.mpr h2) (y1 _ _ (g1' u h1) (g1' v h2) h)
    · have : v = 12 := by omega
      rw [gl12 u h1, this, g12] at h; exact absurd h (y2 _)
    · have : u = 12 := by omega
      rw [gl12 v h2, this, g12] at h; exact absurd h.symm (y2 _)
    · omega
  have gim : (Finset.range 13).image g = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injOn]
    · simp
    · intro a ha b hb hab
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      exact ginj a b ha hb hab
  have gsur : ∀ w, ∃ u, u < 13 ∧ g u = w := by
    intro w
    have : w ∈ (Finset.range 13).image g := by rw [gim]; exact Finset.mem_univ _
    obtain ⟨u, hu, h⟩ := Finset.mem_image.mp this
    exact ⟨u, Finset.mem_range.mp hu, h⟩
  choose r r1 r2 using gsur
  let F : Fin m → Finset ℕ := fun t => (Finset.range 13).filter fun u => s (g u) t
  have memF : ∀ t u, u ∈ F t ↔ u < 13 ∧ s (g u) t := by intro t u; simp [F]
  have Finj : Function.Injective F := by
    intro t v h
    apply hd
    intro w
    have h1 := memF t (r w); have h2 := memF v (r w)
    rw [h, h2, r2] at h1
    constructor
    · intro h3; exact (h1.mpr ⟨r1 w, h3⟩).2
    · intro h3; exact (h1.mp ⟨r1 w, h3⟩).2
  let FF : Finset (Finset ℕ) := Finset.univ.image F
  have hFF : FF.card = m := by simp [FF, Finset.card_image_of_injective _ Finj]
  have hH : Hyp (qv P g) FF := by
    constructor
    · intro S hS
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hS
      refine ⟨Finset.filter_subset _ _, ?_⟩
      rw [← (hE t).1]
      unfold Cn
      apply Finset.card_bij (fun u _ => g u)
      · intro u hu; rw [memF] at hu; simp [hu.2]
      · intro u hu v hv h; rw [memF] at hu hv; exact ginj u v hu.1 hv.1 h
      · intro w hw; simp at hw; exact ⟨r w, (memF _ _).mpr ⟨r1 w, by rw [r2]; exact hw⟩, r2 w⟩
    · intro S hS a b c ha hb hc' hdis u hu
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hS
      rw [memF] at ha hb hc' ⊢
      obtain ⟨_, n, hn, hnu⟩ := hE t
      rw [dz_mv]
      constructor
      · rintro ⟨n', h0, h1, h2, h3, h4⟩
        refine ⟨hu, (hnu _).mp ?_⟩
        exact par P hl (g a) (g b) (g c) (g u) ⟨fun h => hdis.1 (ginj _ _ ha.1 hb.1 h), fun h => hdis.2.1 (ginj _ _ ha.1 hc'.1 h),
          fun h => hdis.2.2 (ginj _ _ hb.1 hc'.1 h)⟩ n' n h0 h1 h2 h3 h4 ((hnu _).mpr ha.2) ((hnu _).mpr hb.2) ((hnu _).mpr hc'.2)
      · rintro ⟨_, h⟩
        exact ⟨n, hn, (hnu _).mpr ha.2, (hnu _).mpr hb.2, (hnu _).mpr hc'.2, (hnu _).mpr h⟩
  have hcnt : ∀ z, z < 13 → (FF.filter fun S => z ∈ S).card = Cn (s (g z)) := by
    intro z hz
    unfold Cn
    symm
    apply Finset.card_bij (fun t _ => F t)
    · intro t ht; simp at ht
      rw [Finset.mem_filter]; exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), (memF _ _).mpr ⟨hz, ht⟩⟩
    · intro t _ v _ h; exact Finj h
    · intro S hS
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hS
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h1
      exact ⟨t, by simp; exact ((memF _ _).mp h2).2, rfl⟩
  have hput : ∀ (a b c d : ℕ), a < 13 → b < 13 → c < 13 → d < 13 →
      Ee P (fun u => u = g a ∨ u = g b ∨ u = g c ∨ u = g d) → insert a (tri b c d) ∈ FF := by
    intro a b c d ha hb hc' hd' h
    obtain ⟨t, ht⟩ := hc _ h
    refine Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ?_⟩
    ext u
    rw [memF, ht, Finset.mem_insert, mem_tri]
    constructor
    · rintro ⟨hu, h | h | h | h⟩
      · exact Or.inl (ginj _ _ hu ha h)
      · exact Or.inr (Or.inl (ginj _ _ hu hb h))
      · exact Or.inr (Or.inr (Or.inl (ginj _ _ hu hc' h)))
      · exact Or.inr (Or.inr (Or.inr (ginj _ _ hu hd' h)))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨ha, Or.inl rfl⟩
      · exact ⟨hb, Or.inr (Or.inl rfl)⟩
      · exact ⟨hc', Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨hd', Or.inr (Or.inr (Or.inr rfl))⟩
  have rg : ∀ u, u < 13 → r (g u) = u := fun u hu => ginj _ _ (r1 _) hu (r2 _)
  -- the labelling of j
  have l0 : Lab Ty 12 FF (fun v => r (fy v)) := by
    refine lab_mk uy.1 uy.2.2.1 ?_ ?_ ?_ ?_
    · intro v _; refine ⟨r1 _, fun h => y2 v ?_⟩; rw [← r2 (fy v), h, g12]
    · intro u v hu hv h; apply y1 u v hu hv; rw [← r2 (fy u), h, r2]
    · intro t ht
      apply hput _ _ _ _ (by norm_num) (r1 _) (r1 _) (r1 _)
      rw [g12, r2, r2, r2]; exact y3 t ht
    · rw [hcnt 12 (by norm_num), g12]; exact cy
  have l1 := lab_comp l0 L ⟨g1, g2, g3, g4⟩
  have l2 : Lab Ty 12 FF id := by
    have hid : ∀ v, v < 12 → r (fy (gl L v)) = v := fun v hv => by rw [← gl12 v hv]; exact rg v (by omega)
    obtain ⟨a1, a2, a3, a4⟩ := l1
    refine ⟨fun v hv => ⟨by simp; omega, by simp; omega⟩, fun u v _ _ h => h, ?_, ?_⟩
    · intro t ht
      obtain ⟨_, t1, t2, t3⟩ := uy.1 t ht
      have := a3 t ht
      dsimp only at this
      rw [hid _ t1, hid _ t2, hid _ t3] at this; exact this
    · intro S hS hz
      obtain ⟨t, ht, h⟩ := a4 S hS hz
      obtain ⟨_, t1, t2, t3⟩ := uy.1 t ht
      dsimp only at h
      rw [hid _ t1, hid _ t2, hid _ t3] at h; exact ⟨t, ht, h⟩
  have l3 : Lab Tx e FF (fun v => r (fx v)) := by
    refine lab_mk ux.1 ux.2.2.1 ?_ ?_ ?_ ?_
    · intro v _; refine ⟨r1 _, fun h => x2 v ?_⟩; rw [← r2 (fx v), h, ge]
    · intro u v hu hv h; apply x1 u v hu hv; rw [← r2 (fx u), h, r2]
    · intro t ht
      apply hput _ _ _ _ (by omega) (r1 _) (r1 _) (r1 _)
      rw [ge, r2, r2, r2]; exact x3 t ht
    · rw [hcnt e (by omega), ge]; exact cx
  have := hcore e he _ _ hH l2 _ l3
  omega
end glue

def G0 : Pg := ⟨0,0,4,[.S 3 0 0 0 [], .S 4 0 0 1 [(3,4)], .S 5 2 3 2 [], .S 6 2 4 3 [], .D 8 0 0 3 6 [], .C 4 5 8, .D 7 1 0 3 4 [], .D 1 0 0 5 7 [], .D 11 1 0 1 4 [], .C 5 6 11, .D 2 2 1 3 11 [], .C 2 6 7, .D 9 1 0 1 6 [], .C 2 5 9, .C 7 8 9, .D 10 2 8 1 3 [], .C 2 4 10, .C 9 10 11],[10,9,2,11,1,7,8,6,5,4,3],[(1,3,10),(1,4,11),(1,5,7),(1,6,9),(2,3,11),(2,4,10),(2,5,9),(2,6,7),(3,4,7),(3,6,8),(4,5,8),(5,6,11),(7,8,9),(9,10,11)],14⟩
def D0 : PD := ⟨G0,[(3,4)],[3,4,5,6],[(0,4,[0,2,1,4,3,6,5,7,8,9,10,11])],[[0,1,2,3,4,5,6,7,8,9,10,11],[11,6,5,1,2,4,3,0,10,8,9,7],[7,4,3,5,6,1,2,11,9,10,8,0]]⟩
def G1 : Pg := ⟨0,1,5,[.S 3 0 0 0 [], .S 4 0 0 1 [], .S 10 2 3 2 [], .S 11 2 4 3 [], .D 2 0 0 3 11 [], .C 2 4 10, .D 7 0 0 3 4 [], .D 6 0 0 2 7 [], .D 0 2 2 4 6 [], .D 5 2 7 0 3 [], .C 5 6 11, .D 8 1 0 0 10 [], .C 3 6 8, .C 4 5 8, .D 9 2 6 2 5 [], .C 7 8 9, .C 9 10 11],[9,8,5,0,6,7,2,11,10,4,3],[(0,3,5),(0,4,6),(0,8,10),(2,3,11),(2,4,10),(2,5,9),(2,6,7),(3,4,7),(3,6,8),(4,5,8),(5,6,11),(7,8,9),(9,10,11)],13⟩
def D1 : PD := ⟨G1,[],[3,4,10,11],[],[[0,1,2,3,4,5,6,7,8,9,10,11],[0,2,1,4,3,6,5,7,8,9,10,11],[11,6,5,1,2,4,3,0,10,8,9,7],[11,5,6,2,1,3,4,0,10,8,9,7],[7,4,3,5,6,1,2,11,9,10,8,0],[7,3,4,6,5,2,1,11,9,10,8,0]]⟩
def G2 : Pg := ⟨0,8,4,[.S 3 0 0 0 [], .S 4 0 0 1 [(3,4)], .S 5 2 4 2 [], .S 6 2 3 3 [], .D 0 0 0 3 5 [], .C 0 4 6, .D 7 0 0 3 4 [], .D 1 1 0 5 7 [], .D 2 1 0 0 1 [], .C 2 6 7, .D 11 1 0 1 4 [], .C 2 3 11, .C 5 6 11, .D 10 2 0 1 3 [], .C 2 4 10, .D 9 2 7 1 6 [], .C 2 5 9, .C 9 10 11],[9,10,11,2,1,7,0,6,5,4,3],[(0,1,2),(0,3,5),(0,4,6),(1,3,10),(1,4,11),(1,5,7),(1,6,9),(2,3,11),(2,4,10),(2,5,9),(2,6,7),(3,4,7),(5,6,11),(9,10,11)],14⟩
def D2 : PD := ⟨G2,[(3,4)],[3,4,5,6],[(0,4,[0,2,1,4,3,6,5,7,8,9,10,11])],[[0,1,2,3,4,5,6,7,8,9,10,11],[11,6,5,1,2,4,3,0,10,8,9,7],[7,4,3,5,6,1,2,11,9,10,8,0]]⟩
def G3 : Pg := ⟨1,0,5,[.S 6 0 0 0 [], .S 8 0 0 1 [], .S 7 2 6 2 [(6,7)], .S 10 2 8 3 [], .D 1 0 0 6 8 [], .C 1 7 10, .D 2 0 0 6 10 [], .C 2 7 8, .D 5 0 0 1 2 [], .D 3 2 1 5 7 [], .D 4 2 2 3 8 [], .C 4 5 6, .D 9 1 0 3 6 [], .C 4 7 9, .C 5 8 9, .D 11 2 5 1 4 [], .C 2 3 11],[11,9,4,3,5,2,1,10,7,8,6],[(1,2,5),(1,4,11),(1,6,8),(1,7,10),(2,3,11),(2,6,10),(2,7,8),(3,4,8),(3,5,7),(3,6,9),(4,5,6),(4,7,9),(5,8,9)],13⟩
def D3 : PD := ⟨G3,[(6,7)],[6,8,7,10],[(0,7,[0,2,1,4,3,5,7,6,8,9,10,11])],[[0,2,1,4,3,5,7,6,8,9,10,11],[2,0,1,4,5,3,7,8,6,9,10,11],[1,0,2,3,5,4,6,8,7,9,10,11],[7,6,8,0,2,1,5,3,4,11,9,10],[6,7,8,0,1,2,5,4,3,11,9,10],[8,6,7,1,2,0,4,3,5,11,9,10],[3,4,5,8,7,6,0,1,2,10,11,9],[4,3,5,8,6,7,0,2,1,10,11,9],[5,4,3,6,7,8,2,1,0,10,11,9]]⟩
def G4 : Pg := ⟨1,9,3,[.S 3 0 0 0 [], .S 4 0 0 1 [(3,4)], .S 6 2 3 2 [], .S 7 2 4 3 [], .D 5 0 0 3 7 [(3,5),(4,5)], .C 4 5 6, .D 8 2 5 3 4 [], .D 0 1 0 6 7 [], .D 1 1 0 0 3 [], .C 1 6 8, .D 2 1 0 0 4 [], .C 1 2 5, .C 2 7 8, .D 11 1 0 0 5 [], .C 1 4 11, .C 2 3 11, .D 10 1 0 0 8 [], .C 1 7 10, .C 2 6 10],[10,11,2,1,0,8,5,7,6,4,3],[(0,1,3),(0,2,4),(0,5,11),(0,6,7),(0,8,10),(1,2,5),(1,4,11),(1,6,8),(1,7,10),(2,3,11),(2,6,10),(2,7,8),(3,4,8),(3,5,7),(4,5,6)],15⟩
def D4 : PD := ⟨G4,[(3,4),(3,5),(4,5)],[3,4,6,7],[(0,4,[0,2,1,4,3,5,7,6,8,9,10,11]),(0,5,[2,1,0,5,4,3,8,7,6,9,10,11]),(1,5,[1,0,2,3,5,4,6,8,7,9,10,11])],[[0,2,1,4,3,5,7,6,8,9,10,11],[7,6,8,0,2,1,5,3,4,11,9,10],[3,4,5,8,7,6,0,1,2,10,11,9]]⟩
def G5 : Pg := ⟨2,0,5,[.S 3 0 0 0 [], .S 5 0 0 1 [(3,5)], .S 6 2 3 2 [(3,6)], .S 8 2 5 3 [(3,8)], .D 9 1 0 3 8 [], .C 5 6 9, .D 4 0 0 3 5 [], .D 7 2 4 6 8 [], .D 1 0 0 3 7 [], .C 1 4 8, .D 2 2 1 4 6 [], .C 2 5 7, .D 11 0 0 1 5 [], .C 2 3 11, .C 4 9 11, .D 10 2 11 1 6 [], .C 2 8 10, .C 7 9 10],[10,11,2,1,7,4,9,8,6,5,3],[(1,3,7),(1,4,8),(1,5,11),(1,6,10),(2,3,11),(2,4,6),(2,5,7),(2,8,10),(3,4,5),(3,8,9),(4,9,11),(5,6,9),(6,7,8),(7,9,10)],14⟩
def D5 : PD := ⟨G5,[(3,8),(3,5),(3,6)],[3,5,6,8],[(0,8,[0,1,2,8,7,6,5,4,3,9,11,10]),(0,5,[0,2,1,5,4,3,8,7,6,9,10,11]),(0,6,[0,2,1,6,7,8,3,4,5,9,11,10])],[[0,1,2,8,7,6,5,4,3,9,11,10],[4,3,5,1,0,2,8,7,6,10,9,11],[7,8,6,1,0,2,3,4,5,11,9,10]]⟩
def G6 : Pg := ⟨2,1,5,[.S 3 0 0 0 [], .S 5 0 0 1 [], .S 7 2 3 2 [], .S 11 2 5 3 [], .D 2 0 0 3 11 [], .C 2 5 7, .D 4 0 0 3 5 [], .D 0 2 2 4 7 [], .D 6 0 0 0 3 [], .C 2 4 6, .D 8 2 4 0 5 [(3,8)], .C 6 7 8, .D 9 1 0 3 8 [], .C 4 9 11, .C 5 6 9, .D 10 2 6 0 11 [], .C 2 8 10, .C 7 9 10],[10,9,8,6,0,4,2,11,7,5,3],[(0,3,6),(0,4,7),(0,5,8),(0,10,11),(2,3,11),(2,4,6),(2,5,7),(2,8,10),(3,4,5),(3,8,9),(4,9,11),(5,6,9),(6,7,8),(7,9,10)],14⟩
def D6 : PD := ⟨G6,[(3,8)],[3,5,7,11],[(0,8,[0,1,2,8,7,6,5,4,3,9,11,10])],[[0,1,2,8,7,6,5,4,3,9,11,10],[0,2,1,5,4,3,8,7,6,9,10,11],[4,3,5,1,0,2,8,7,6,10,9,11],[7,8,6,1,0,2,3,4,5,11,9,10],[7,6,8,2,0,1,5,4,3,11,9,10],[4,5,3,2,0,1,6,7,8,10,9,11]]⟩
def G7 : Pg := ⟨2,9,4,[.S 3 0 0 0 [], .S 5 0 0 1 [(3,5)], .S 6 2 5 2 [(3,6)], .S 8 2 3 3 [(3,8)], .D 0 1 0 3 6 [], .C 0 5 8, .D 4 0 0 3 5 [], .D 7 0 0 0 4 [], .C 6 7 8, .D 1 1 0 3 7 [], .C 1 4 8, .D 2 1 0 0 1 [], .C 2 4 6, .C 2 5 7, .D 11 2 4 1 5 [], .C 2 3 11, .D 10 2 7 0 11 [], .C 1 6 10, .C 2 8 10],[10,11,2,1,7,4,0,8,6,5,3],[(0,1,2),(0,3,6),(0,4,7),(0,5,8),(0,10,11),(1,3,7),(1,4,8),(1,5,11),(1,6,10),(2,3,11),(2,4,6),(2,5,7),(2,8,10),(3,4,5),(6,7,8)],15⟩
def D7 : PD := ⟨G7,[(3,8),(3,5),(3,6)],[3,5,6,8],[(0,8,[0,1,2,8,7,6,5,4,3,9,11,10]),(0,5,[0,2,1,5,4,3,8,7,6,9,10,11]),(0,6,[0,2,1,6,7,8,3,4,5,9,11,10])],[[0,1,2,8,7,6,5,4,3,9,11,10],[4,3,5,1,0,2,8,7,6,10,9,11],[7,8,6,1,0,2,3,4,5,11,9,10]]⟩
def G8 : Pg := ⟨3,0,5,[.S 3 0 0 0 [], .S 5 0 0 1 [], .S 6 2 3 2 [(3,6)], .S 11 2 5 3 [], .D 2 0 0 3 11 [], .C 2 5 6, .D 4 0 0 3 5 [(3,4)], .D 1 2 2 4 11 [], .D 8 0 0 1 3 [], .C 2 4 8, .D 7 2 4 1 5 [(3,7)], .C 6 7 8, .D 9 1 0 3 7 [], .C 4 6 9, .C 5 8 9, .D 10 2 8 1 6 [], .C 2 7 10, .C 9 10 11],[10,9,7,8,1,4,2,11,6,5,3],[(1,3,8),(1,4,11),(1,5,7),(1,6,10),(2,3,11),(2,4,8),(2,5,6),(2,7,10),(3,4,5),(3,7,9),(4,6,9),(5,8,9),(6,7,8),(9,10,11)],14⟩
def D8 : PD := ⟨G8,[(3,7),(3,4),(3,6)],[3,5,6,11],[(0,7,[0,1,2,7,6,8,4,3,5,9,11,10]),(0,4,[0,2,1,4,3,5,7,6,8,9,10,11]),(0,6,[0,2,1,6,7,8,3,4,5,9,11,10])],[[0,1,2,7,6,8,4,3,5,9,11,10],[1,0,2,3,5,4,8,7,6,9,10,11],[2,0,1,6,8,7,5,4,3,9,11,10],[7,6,8,0,1,2,4,5,3,11,9,10],[3,4,5,0,1,2,6,8,7,10,9,11],[4,3,5,0,2,1,7,8,6,10,9,11],[6,7,8,0,2,1,3,5,4,11,9,10],[8,7,6,1,2,0,3,4,5,11,9,10],[5,3,4,1,2,0,7,6,8,10,9,11]]⟩
def G9 : Pg := ⟨3,9,4,[.S 3 0 0 0 [], .S 4 0 0 1 [(3,4)], .S 6 2 4 2 [(3,6)], .S 7 2 3 3 [(3,7)], .D 0 1 0 3 6 [], .C 0 4 7, .D 5 0 0 3 4 [(3,5),(4,5)], .D 8 2 5 6 7 [(3,8)], .D 1 1 0 3 8 [], .C 1 5 7, .D 2 1 0 0 1 [], .C 2 4 8, .C 2 5 6, .D 11 0 0 0 5 [], .C 1 4 11, .C 2 3 11, .D 10 2 11 0 8 [], .C 1 6 10, .C 2 7 10],[10,11,2,1,8,5,0,7,6,4,3],[(0,1,2),(0,3,6),(0,4,7),(0,5,11),(0,8,10),(1,3,8),(1,4,11),(1,5,7),(1,6,10),(2,3,11),(2,4,8),(2,5,6),(2,7,10),(3,4,5),(6,7,8)],15⟩
def D9 : PD := ⟨G9,[(3,7),(3,4),(3,6),(3,8),(3,5),(4,5)],[3,4,6,7],[(0,7,[0,1,2,7,6,8,4,3,5,9,11,10]),(0,4,[0,2,1,4,3,5,7,6,8,9,10,11]),(0,6,[0,2,1,6,7,8,3,4,5,9,11,10]),(0,8,[1,2,0,8,7,6,3,5,4,9,11,10]),(0,5,[1,2,0,5,3,4,7,8,6,9,10,11]),(1,5,[1,0,2,3,5,4,8,7,6,9,10,11])],[[0,1,2,7,6,8,4,3,5,9,11,10],[7,6,8,0,1,2,4,5,3,11,9,10],[3,4,5,0,1,2,6,8,7,10,9,11]]⟩
def Tx0 : List (ℕ×ℕ×ℕ) := [(0,1,2),(0,3,5),(0,4,6),(0,8,10),(1,3,10),(1,4,11),(1,5,7),(1,6,9),(2,3,11),(2,4,10),(2,5,9),(2,6,7),(3,4,7),(3,6,8),(4,5,8),(5,6,11),(7,8,9),(9,10,11)]
def Ds0 : List PD := [D0, D1, D2]
def Tx1 : List (ℕ×ℕ×ℕ) := [(0,1,3),(0,2,4),(0,5,11),(0,6,7),(0,8,10),(1,2,5),(1,4,11),(1,6,8),(1,7,10),(2,3,11),(2,6,10),(2,7,8),(3,4,8),(3,5,7),(3,6,9),(4,5,6),(4,7,9),(5,8,9)]
def Ds1 : List PD := [D3, D4]
def Tx2 : List (ℕ×ℕ×ℕ) := [(0,1,2),(0,3,6),(0,4,7),(0,5,8),(0,10,11),(1,3,7),(1,4,8),(1,5,11),(1,6,10),(2,3,11),(2,4,6),(2,5,7),(2,8,10),(3,4,5),(3,8,9),(4,9,11),(5,6,9),(6,7,8),(7,9,10)]
def Ds2 : List PD := [D5, D6, D7]
def Tx3 : List (ℕ×ℕ×ℕ) := [(0,1,2),(0,3,6),(0,4,7),(0,5,11),(0,8,10),(1,3,8),(1,4,11),(1,5,7),(1,6,10),(2,3,11),(2,4,8),(2,5,6),(2,7,10),(3,4,5),(3,7,9),(4,6,9),(5,8,9),(6,7,8),(9,10,11)]
def Ds3 : List PD := [D8, D9]
def UU : List ℕ := ([0x9ab78956b45836834726725924a23b16915714b13a08a046035012,0x58947945636935734827826a23b17a16814b12508a06705b024013,0x79a67856949b38934528a25724623b16a15b1481370ab058047036012,0x9ab67858946937934527a25624823b16a15714b13808a05b047036012,0x7ab69a56848b46737936b34525723a18915b14a126078059024013,0x89b79a6ab67858a46937b34525924723615614813a05704b038012,0x78968b67a59a49b4583ab35734626924718a15612307b038025014,0x89b79a6ab57846845936735a34b26924718a15612307b038025014,0x78a68967b59a49b4563ab35834727923616a14812508b057024013,0x89a7ab69b56846745937835a34b27923616a14812508b057024013,0x79a58947b46837835626a25724923b16714513a08a06905b034012,0x57856948947b38a36727926a24523b17a14613509a06805b034012,0x89a67956847b45937834626a25723b17a13512405b04803a029016,0x67a59a56848a46945738937b2ab27823417913512608b036025014,0x89a57856a47936835934b28b24623719b16714512a069048025013,0x59a57848a46937936828926724523b18b16a14713507a056034012,0x69a67858947b37a35634828b25724617914513b12a08a05b049023016]:List Nat)
def Y4 : YC where
  p := 524389
  T := [(0,1,3),(0,2,4),(0,5,9),(0,7,8),(1,2,6),(1,4,10),(1,5,11),(1,8,9),(2,3,10),(2,5,7),(3,4,5),(3,6,11),(3,7,9),(4,6,7),(4,8,11),(5,6,8),(6,9,10),(7,10,11)]
  fr := (0,1,2,5)
  W := [([(0,0,1)],[],[]),([],[(0,0,1)],[]),([],[],[(0,0,1)]),([(0,0,1)],[(1,0,1)],[]),([(1,0,1),(0,0,-1)],[],[(1,0,1)]),([(0,0,1)],[(0,0,1)],[(0,0,1)]),([],[(0,0,1)],[(0,1,1)]),([(1,0,1),(0,0,-1)],[(1,0,1),(0,0,-1)],[(1,1,1),(1,0,1),(0,1,-1)]),([(1,0,-1)],[(1,1,1),(1,0,-1),(0,1,-1),(0,0,1)],[(1,2,1),(1,0,-1),(0,2,-1),(0,1,1)]),([(1,0,-1)],[(1,2,1),(1,0,-1),(0,2,-1),(0,1,1)],[(1,2,1),(1,0,-1),(0,2,-1),(0,1,1)]),([(1,0,1),(0,0,-1)],[(2,0,1),(1,0,-1)],[(1,0,1)]),([(0,1,-1)],[(1,1,-1),(0,0,-1)],[(0,1,-1)])]
  S0 := []
  ps := some (3,0,1,2)
  S1 := [(4,0,2,3,5,[(0,0,1)]),(10,1,4,2,3,[(0,0,1)])]
  pt := (6,1,2,0)
  S2 := [(7,2,5,4,6,[(0,0,1)]),(8,0,7,5,6,[(0,0,1)]),(9,0,5,1,8,[(0,0,1)]),(11,1,5,3,6,[(0,0,1)])]
  main := ⟨[([(1,2,-1)],3,7,9),([(1,1,-1),(1,0,-1),(0,1,1)],4,8,11)],[(0,3,1),(0,1,-1),(0,0,-1)],[((0,5,7),[(1,1,1),(0,1,-1),(0,0,1)],[(0,0,1)]),((0,1,7),[(1,1,1),(1,0,1),(0,1,-1)],[(0,0,1)]),((0,1,4),[(1,0,1)],[(0,0,1)])]⟩
  dg := 2
  lc := 1
  c4 := 0
  c3 := 1
  c2 := 1
  c1 := 0
  c0 := 0
  a := 1
  g := [(0,1,-1),(0,0,1)]
  rel := ⟨[([(0,0,-1)],3,7,9)],[(1,0,1),(0,1,1),(0,0,-1)],[((0,5,7),[(1,1,1),(0,1,-1),(0,0,1)],[(0,0,1)]),((0,1,7),[(1,1,1),(1,0,1),(0,1,-1)],[(0,0,1)])]⟩
  exs := []
  sols := [((289500,234890),[(1,0,0),(0,1,0),(0,0,1),(1,289500,0),(289499,0,289500),(1,1,1),(0,1,234890),(289499,289499,41646),(234889,511425,234888),(234889,234888,234888),(289499,12964,289500),(289499,12963,289499)]),((355380,169010),[(1,0,0),(0,1,0),(0,0,1),(1,355380,0),(355379,0,355380),(1,1,1),(0,1,169010),(355379,355379,492888),(169009,306518,169008),(169009,169008,169008),(355379,217871,355380),(355379,217870,355379)]),((403901,120489),[(1,0,0),(0,1,0),(0,0,1),(1,403901,0),(403900,0,403901),(1,1,1),(0,1,120489),(403900,403900,514245),(120488,230833,120487),(120488,120487,120487),(403900,293556,403901),(403900,293555,403900)])]
def HL4 : List HD := []
def Gs4_0 : List Pg := [G0, G2, G7, G9]
def C4_0_0 : XC := ⟨⟨524389,[262202,436991,393291,316468,440890,348654,56818],[[0,500553,444936,436192,273895,274526,516640],[23836,0,333701,373446,69264,18153,379129],[79453,190688,0,478703,261539,60243,367468],[88197,150943,45686,0,121528,480546,61414],[250494,455125,262850,402861,0,167540,210586],[249863,506236,464146,43843,356849,0,229957],[7749,145260,156921,462975,313803,294432,0]],4,7,[[1,3],[2,4],[5,9],[7,8],[6],[10],[11]],[0,524387,18,469778,491499,16,32906,170630,58800,87485,465571,465555]⟩,(0,524387,18),(0,524374,3),264,[0,0,1,0,1,2,4,3,3,2,5,6],0⟩
def W4_0_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,289500,0),(289499,0,289500),(1,1,1),(0,1,234890),(289499,289499,41646),(234889,511425,234888),(234889,234888,234888),(289499,12964,289500),(289499,12963,289499)]
def C4_0_1 : XC := ⟨⟨524389,[262202,436991,393291,10594,68703,40913,209080],[[0,500553,444936,348247,125041,132509,225769],[23836,0,333701,410400,102445,21926,412310],[79453,190688,0,391049,348360,322503,279814],[176142,113989,133340,0,31657,320213,300862],[399348,421944,176029,492732,0,223021,246817],[391880,502463,201886,204176,301368,0,466355],[298620,112079,244575,223527,277572,58034,0]],4,7,[[1,3],[2,4],[5,9],[7,8],[6],[10],[11]],[0,524387,18,338018,104172,16,420233,295391,331552,82183,192819,192803]⟩,(0,524387,18),(0,524374,3),264,[0,0,1,0,1,2,4,3,3,2,5,6],0⟩
def W4_0_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,355380,0),(355379,0,355380),(1,1,1),(0,1,169010),(355379,355379,492888),(169009,306518,169008),(169009,169008,169008),(355379,217871,355380),(355379,217870,355379)]
def C4_0_2 : XC := ⟨⟨524389,[262202,436991,393291,83369,441633,392653,12213],[[0,500553,444936,219845,109562,45846,123627],[23836,0,333701,2733,424188,341294,209664],[79453,190688,0,449171,184635,78083,337936],[304544,521656,75218,0,506267,25546,471984],[414827,100201,339754,18122,0,437337,257675],[478543,183095,446306,498843,87052,0,423973],[400762,314725,186453,52405,266714,100416,0]],4,7,[[1,3],[2,4],[5,9],[7,8],[6],[10],[11]],[0,524387,18,240976,453161,16,71244,58386,133933,354625,390438,390422]⟩,(0,524387,18),(0,524374,3),264,[0,0,1,0,1,2,4,3,3,2,5,6],0⟩
def W4_0_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,403901,0),(403900,0,403901),(1,1,1),(0,1,120489),(403900,403900,514245),(120488,230833,120487),(120488,120487,120487),(403900,293556,403901),(403900,293555,403900)]
def Gs4_1 : List Pg := [G1, G3, G5, G6, G8]
def C4_1_0 : XC := ⟨⟨524389,[262202,2,477581,262191,421356,105699],[[0,143015,520603,333702,15555,281238],[381374,0,471502,143015,366230,290744],[3786,52887,0,450399,513281,275534],[190687,381374,73990,0,264677,260891],[508834,158159,11108,259712,0,286375],[243151,233645,248855,263498,238014,0]],5,6,[[0,3],[2,6],[4,10],[5,11],[8,9],[7]],[2,0,524385,2,469776,524387,109218,412414,54615,54615,469776,469780]⟩,(2,0,524385),(15,0,524381),524345,[0,0,1,0,2,3,1,5,4,4,2,3],1⟩
def W4_1_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,289500,0),(289499,0,289500),(1,1,1),(0,1,234890),(289499,289499,41646),(234889,511425,234888),(234889,234888,234888),(289499,12964,289500),(289499,12963,289499)]
def C4_1_1 : XC := ⟨⟨524389,[262202,2,178935,262191,188128,350479],[[0,143015,479581,333702,377728,277957],[381374,0,45340,143015,202142,126897],[44808,479049,0,253723,423025,5267],[190687,381374,270666,0,461353,416545],[146661,322247,101364,63036,0,17739],[246432,397492,519122,107844,506650,0]],5,6,[[0,3],[2,6],[4,10],[5,11],[8,9],[7]],[2,0,524385,2,338016,524387,372738,312373,186375,186375,338016,338020]⟩,(2,0,524385),(15,0,524381),524345,[0,0,1,0,2,3,1,5,4,4,2,3],1⟩
def W4_1_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,355380,0),(355379,0,355380),(1,1,1),(0,1,169010),(355379,355379,492888),(169009,306518,169008),(169009,169008,169008),(355379,217871,355380),(355379,217870,355379)]
def C4_1_2 : XC := ⟨⟨524389,[262202,2,234959,262191,245500,385606],[[0,143015,382296,333702,502945,31934],[381374,0,198233,143015,337391,297434],[142093,326156,0,249312,493844,100574],[190687,381374,275077,0,465764,323671],[21444,186998,30545,58625,0,67726],[492455,226955,423815,200718,456663,0]],5,6,[[0,3],[2,6],[4,10],[5,11],[8,9],[7]],[2,0,524385,2,240974,524387,42433,323987,283417,283417,240974,240978]⟩,(2,0,524385),(15,0,524381),524345,[0,0,1,0,2,3,1,5,4,4,2,3],1⟩
def W4_1_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,403901,0),(403900,0,403901),(1,1,1),(0,1,120489),(403900,403900,514245),(120488,230833,120487),(120488,120487,120487),(403900,293556,403901),(403900,293555,403900)]
def Gs4_2 : List Pg := [G0, G2, G7, G9]
def C4_2_0 : XC := ⟨⟨524389,[436991,2,364924,37456,207467,244176,474125],[[0,95344,422170,190685,83978,390430,281541],[429045,0,273449,508498,193996,434093,33352],[102219,250940,0,172255,480285,12946,410249],[333704,15891,352134,0,19250,348775,145558],[440411,330393,44104,505139,0,157021,393747],[133959,90296,511443,175614,367368,0,187481],[242848,491037,114140,378831,130642,336908,0]],4,7,[[0,4],[1,6],[3,10],[5,7],[8],[9],[11]],[524371,4,0,109204,32908,524375,4,142126,439643,382273,84764,84760]⟩,(524371,4,0),(524386,8,0),524257,[0,1,0,2,0,3,1,3,4,5,2,6],2⟩
def W4_2_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,289500,0),(289499,0,289500),(1,1,1),(0,1,234890),(289499,289499,41646),(234889,511425,234888),(234889,234888,234888),(289499,12964,289500),(289499,12963,289499)]
def C4_2_1 : XC := ⟨⟨524389,[436991,2,320247,37456,468681,225504,326920],[[0,95344,363354,190685,91524,50761,347903],[429045,0,186091,508498,106638,488789,328329],[161035,338298,0,77055,512706,343056,72297],[333704,15891,447334,0,355287,107938,240758],[432865,417751,11683,169102,0,35667,260332],[473628,35600,181333,416451,488722,0,196377],[176486,196060,452092,283631,264057,328012,0]],4,7,[[0,4],[1,6],[3,10],[5,7],[8],[9],[11]],[524371,4,0,372724,420235,524375,4,268584,281466,255815,242941,242937]⟩,(524371,4,0),(524386,8,0),524257,[0,1,0,2,0,3,1,3,4,5,2,6],2⟩
def W4_2_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,355380,0),(355379,0,355380),(1,1,1),(0,1,169010),(355379,355379,492888),(169009,306518,169008),(169009,169008,169008),(355379,217871,355380),(355379,217870,355379)]
def C4_2_2 : XC := ⟨⟨524389,[436991,2,169598,37456,355051,327096,461123],[[0,95344,358604,190685,205871,340625,467000],[429045,0,17176,508498,462112,443706,35582],[165785,507213,0,20830,167027,216061,311982],[333704,15891,503559,0,308762,210688,296983],[318518,62277,357362,215627,0,188690,204012],[183764,80683,308328,313701,335699,0,365269],[57389,488807,212407,227406,320377,159120,0]],4,7,[[0,4],[1,6],[3,10],[5,7],[8],[9],[11]],[524371,4,0,42419,71246,524375,4,113679,327715,410720,196692,196688]⟩,(524371,4,0),(524386,8,0),524257,[0,1,0,2,0,3,1,3,4,5,2,6],2⟩
def W4_2_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,403901,0),(403900,0,403901),(1,1,1),(0,1,120489),(403900,403900,514245),(120488,230833,120487),(120488,120487,120487),(403900,293556,403901),(403900,293555,403900)]
def Gs4_3 : List Pg := [G1, G3, G5, G6, G8]
def C4_3_0 : XC := ⟨⟨524389,[262202,364924,323529,236542,390361,474537],[[0,89709,194443,65988,433414,375127],[434680,0,277225,136879,444402,503813],[329946,247164,0,451693,165739,450336],[458401,387510,72696,0,252337,471819],[90975,79987,358650,272052,0,151325],[149262,20576,74053,52570,373064,0]],5,6,[[0,1],[2,10],[4,5],[6,11],[7,9],[8]],[54611,524387,415185,0,356349,469794,84762,87332,248561,277246,330421,439627]⟩,(54611,524387,415185),(147388,524374,305948),371989,[0,0,1,0,2,2,3,4,5,4,1,3],3⟩
def W4_3_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,289500,0),(289499,0,289500),(1,1,1),(0,1,234890),(289499,289499,41646),(234889,511425,234888),(234889,234888,234888),(289499,12964,289500),(289499,12963,289499)]
def C4_3_1 : XC := ⟨⟨524389,[262202,320247,197769,17966,390989,372706],[[0,191624,301296,262158,246561,246359],[332765,0,179339,416925,449543,263499],[223093,345050,0,139197,242114,364090],[262231,107464,385192,0,466572,4924],[277828,74846,282275,57817,0,139795],[278030,260890,160299,519465,384594,0]],5,6,[[0,1],[2,10],[4,5],[6,11],[7,9],[8]],[186371,524387,151665,0,344466,338034,242939,358387,277629,28260,433113,281450]⟩,(186371,524387,151665),(86810,524374,303297),95214,[0,0,1,0,2,2,3,4,5,4,1,3],3⟩
def W4_3_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,355380,0),(355379,0,355380),(1,1,1),(0,1,169010),(355379,355379,492888),(169009,306518,169008),(169009,169008,169008),(355379,217871,355380),(355379,217870,355379)]
def C4_3_2 : XC := ⟨⟨524389,[262202,169598,156361,294641,131708,54879],[[0,423893,146450,250612,101053,469290],[100496,0,262452,404752,473168,42319],[377939,261937,0,361365,51135,456165],[273777,119637,163024,0,361768,510971],[423336,51221,473254,162621,0,70875],[55099,482070,68224,13418,453514,0]],5,6,[[0,1],[2,10],[4,5],[6,11],[7,9],[8]],[283413,524387,481970,0,348001,240992,196690,78668,522506,218809,285278,327699]⟩,(283413,524387,481970),(290236,524374,439518),57846,[0,0,1,0,2,2,3,4,5,4,1,3],3⟩
def W4_3_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,403901,0),(403900,0,403901),(1,1,1),(0,1,120489),(403900,403900,514245),(120488,230833,120487),(120488,120487,120487),(403900,293556,403901),(403900,293555,403900)]
def Gs4_4 : List Pg := [G1, G3, G5, G6, G8]
def C4_4_0 : XC := ⟨⟨524389,[436991,477581,323529,461809,24465,437733],[[0,296637,312488,308003,391978,235339],[227752,0,476764,423880,280636,121767],[211901,47625,0,361365,327424,476888],[216386,100509,163024,0,470688,317234],[132411,243753,196965,53701,0,308307],[289050,402622,47501,207155,216082,0]],5,6,[[0,2],[1,10],[3,5],[6,7],[8,11],[9]],[32890,54613,491481,168040,0,54595,312742,113463,446625,334644,77782,56077]⟩,(32890,54613,491481),(180278,71071,344108),457728,[0,1,0,2,0,2,3,3,4,5,1,4],4⟩
def W4_4_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,289500,0),(289499,0,289500),(1,1,1),(0,1,234890),(289499,289499,41646),(234889,511425,234888),(234889,234888,234888),(289499,12964,289500),(289499,12963,289499)]
def C4_4_1 : XC := ⟨⟨524389,[436991,178935,197769,71519,411977,318783],[[0,321273,263216,325093,416614,348562],[203116,0,219985,396587,26514,310157],[261173,304404,0,101800,439048,279675],[199296,127802,422589,0,152529,397862],[107775,497875,85341,371860,0,475441],[175827,214232,244714,126527,48948,0]],5,6,[[0,2],[1,10],[3,5],[6,7],[8,11],[9]],[420217,186373,104154,179923,0,186355,39572,517975,265961,53939,258446,492308]⟩,(420217,186373,104154),(507027,134300,17359),239275,[0,1,0,2,0,2,3,3,4,5,1,4],4⟩
def W4_4_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,355380,0),(355379,0,355380),(1,1,1),(0,1,169010),(355379,355379,492888),(169009,306518,169008),(169009,169008,169008),(355379,217871,355380),(355379,217870,355379)]
def C4_4_2 : XC := ⟨⟨524389,[436991,234959,156361,388025,307733,373781],[[0,49495,282383,463357,144836,426737],[474894,0,399700,418998,455596,505619],[242006,124689,0,220135,488884,467013],[61032,105391,304254,0,489128,444906],[379553,68793,35505,35261,0,249134],[97652,18770,57376,79483,275255,0]],5,6,[[0,2],[1,10],[3,5],[6,7],[8,11],[9]],[71228,283415,453143,176388,0,283397,172051,417398,336240,135832,188167,500387]⟩,(71228,283415,453143),(361464,319042,162922),351379,[0,1,0,2,0,2,3,3,4,5,1,4],4⟩
def W4_4_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,403901,0),(403900,0,403901),(1,1,1),(0,1,120489),(403900,403900,514245),(120488,230833,120487),(120488,120487,120487),(403900,293556,403901),(403900,293555,403900)]
def Gs4_5 : List Pg := [G1, G3, G5, G6, G8]
def C4_5_0 : XC := ⟨⟨524389,[393291,262191,37456,323529,304974,101803],[[0,286030,95346,73477,307899,413133],[238359,0,405210,34513,249625,82774],[429043,119179,0,401398,454106,171887],[450912,489876,122991,0,69212,161955],[216490,274764,70283,455177,0,355985],[111256,441615,352502,362434,168404,0]],5,6,[[0,9],[1,11],[2,7],[3,4],[6,8],[10]],[524373,2,14,54595,469794,0,142128,200781,28669,524373,495722,495706]⟩,(524373,2,14),(12,524382,524384),88,[0,1,2,3,3,0,4,2,4,0,5,1],5⟩
def W4_5_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,289500,0),(289499,0,289500),(1,1,1),(0,1,234890),(289499,289499,41646),(234889,511425,234888),(234889,234888,234888),(289499,12964,289500),(289499,12963,289499)]
def C4_5_1 : XC := ⟨⟨524389,[393291,262191,37456,197769,106608,287003],[[0,286030,95346,337403,43973,414097],[238359,0,405210,460564,327452,160601],[429043,119179,0,258598,28778,413748],[186986,63825,265791,0,486274,142630],[480416,196937,495611,38115,0,413523],[110292,363788,110641,381759,110866,0]],5,6,[[0,9],[1,11],[2,7],[3,4],[6,8],[10]],[524373,2,14,186355,338034,0,268586,351959,275004,524373,249387,249371]⟩,(524373,2,14),(12,524382,524384),88,[0,1,2,3,3,0,4,2,4,0,5,1],5⟩
def W4_5_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,355380,0),(355379,0,355380),(1,1,1),(0,1,169010),(355379,355379,492888),(169009,306518,169008),(169009,169008,169008),(355379,217871,355380),(355379,217870,355379)]
def C4_5_2 : XC := ⟨⟨524389,[393291,262191,37456,156361,465658,198064],[[0,286030,95346,304189,77187,30860],[238359,0,405210,196164,281015,114164],[429043,119179,0,436455,399042,81766],[220200,328225,87934,0,231103,195959],[447202,243374,125347,293286,0,279263],[493529,410225,442623,328430,245126,0]],5,6,[[0,9],[1,11],[2,7],[3,4],[6,8],[10]],[524373,2,14,283397,240992,0,113681,496052,220676,524373,303715,303699]⟩,(524373,2,14),(12,524382,524384),88,[0,1,2,3,3,0,4,2,4,0,5,1],5⟩
def W4_5_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,403901,0),(403900,0,403901),(1,1,1),(0,1,120489),(403900,403900,514245),(120488,230833,120487),(120488,120487,120487),(403900,293556,403901),(403900,293555,403900)]
def Gs4_6 : List Pg := [G1, G3, G5, G6, G8]
def C4_6_0 : XC := ⟨⟨524389,[2,236542,461809,304974,461162,440890],[[0,443496,423126,270374,103171,239062],[80893,0,260778,349820,169935,152150],[101263,263611,0,434360,407678,127945],[254015,174569,90029,0,131527,10583],[421218,354454,116711,392862,0,131537],[285327,372239,396444,513806,392852,0]],5,6,[[1,2],[3,11],[4,7],[5,8],[9,10],[0]],[491483,415171,524385,439627,211647,382261,0,211647,397504,506726,159795,269017]⟩,(491483,415171,524385),(344123,305953,524381),457816,[5,0,0,1,2,3,0,2,3,4,4,1],6⟩
def W4_6_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,289500,0),(289499,0,289500),(1,1,1),(0,1,234890),(289499,289499,41646),(234889,511425,234888),(234889,234888,234888),(289499,12964,289500),(289499,12963,289499)]
def C4_6_1 : XC := ⟨⟨524389,[2,17966,71519,106608,297873,68703],[[0,446945,179863,384204,46256,56163],[77444,0,199570,65979,468242,293330],[344526,324819,0,85961,457861,497015],[140185,458410,438428,0,27543,232264],[478133,56147,66528,496846,0,524],[468226,231059,27374,292125,523865,0]],5,6,[[1,2],[3,11],[4,7],[5,8],[9,10],[0]],[104156,151651,524385,281450,484817,255803,0,484817,282511,130864,137726,510468]⟩,(104156,151651,524385),(17374,303302,524381),239363,[5,0,0,1,2,3,0,2,3,4,4,1],6⟩
def W4_6_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,355380,0),(355379,0,355380),(1,1,1),(0,1,169010),(355379,355379,492888),(169009,306518,169008),(169009,169008,169008),(355379,217871,355380),(355379,217870,355379)]
def C4_6_2 : XC := ⟨⟨524389,[2,294641,388025,465658,112202,441633],[[0,376622,430733,351545,324780,482575],[147767,0,146826,141203,142144,264574],[93656,377563,0,174677,504400,288322],[172844,383186,349712,0,490772,35665],[199609,382245,19989,33617,0,62136],[41814,259815,236067,488724,462253,0]],5,6,[[1,2],[3,11],[4,7],[5,8],[9,10],[0]],[453145,481956,524385,327699,352338,410708,0,352338,368741,411178,226896,269333]⟩,(453145,481956,524385),(162937,439523,524381),351467,[5,0,0,1,2,3,0,2,3,4,4,1],6⟩
def W4_6_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,403901,0),(403900,0,403901),(1,1,1),(0,1,120489),(403900,403900,514245),(120488,230833,120487),(120488,120487,120487),(403900,293556,403901),(403900,293555,403900)]
def Gs4_7 : List Pg := [G1, G3, G5, G6, G8]
def C4_7_0 : XC := ⟨⟨524389,[316468,37456,390361,461809,375398,105699],[[0,50950,504774,180064,35158,305402],[473439,0,327974,375102,283844,476171],[19615,196415,0,523589,129564,109149],[344325,149287,800,0,195838,522002],[489231,240545,394825,328551,0,13591],[218987,48218,415240,2387,510798,0]],5,6,[[0,8],[2,5],[3,9],[4,6],[10,11],[1]],[353759,111975,382263,437057,410926,323608,312742,0,291071,230946,21685,51836]⟩,(353759,111975,382263),(22435,185795,125672),509718,[0,5,1,2,3,1,3,0,0,2,4,4],7⟩
def W4_7_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,289500,0),(289499,0,289500),(1,1,1),(0,1,234890),(289499,289499,41646),(234889,511425,234888),(234889,234888,234888),(289499,12964,289500),(289499,12963,289499)]
def C4_7_1 : XC := ⟨⟨524389,[10594,37456,390989,71519,492593,350479],[[0,23055,210642,460834,353910,416515],[501334,0,157747,122126,477237,393422],[313747,366642,0,523977,103795,314025],[63555,402263,412,0,186093,380417],[170479,47152,420594,338296,0,132671],[107874,130967,210364,143972,391718,0]],5,6,[[0,8],[2,5],[3,9],[4,6],[10,11],[1]],[228998,212016,255805,166002,6414,172430,39572,0,273468,408541,290507,347075]⟩,(228998,212016,255805),(181298,185586,320661),12439,[0,5,1,2,3,1,3,0,0,2,4,4],7⟩
def W4_7_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,355380,0),(355379,0,355380),(1,1,1),(0,1,169010),(355379,355379,492888),(169009,306518,169008),(169009,169008,169008),(355379,217871,355380),(355379,217870,355379)]
def C4_7_2 : XC := ⟨⟨524389,[83369,37456,131708,388025,269166,385606],[[0,440876,52939,388622,392680,67522],[83513,0,48176,379909,373486,236387],[471450,476213,0,77755,23908,154602],[135767,144480,446634,0,437921,213094],[131709,150903,500481,86468,0,216038],[456867,288002,369787,311295,308351,0]],5,6,[[0,8],[2,5],[3,9],[4,6],[10,11],[1]],[466003,200402,410710,445721,106991,28337,172051,0,484305,409343,212149,125426]⟩,(466003,200402,410710),(320653,153016,78056),2100,[0,5,1,2,3,1,3,0,0,2,4,4],7⟩
def W4_7_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,403901,0),(403900,0,403901),(1,1,1),(0,1,120489),(403900,403900,514245),(120488,230833,120487),(120488,120487,120487),(403900,293556,403901),(403900,293555,403900)]
def Gs4_8 : List Pg := [G0, G2, G7, G9]
def C4_8_0 : XC := ⟨⟨524389,[316468,421356,24465,304974,207467,474537,398250],[[0,442132,352208,474067,153659,384143,148227],[82257,0,77837,148316,170559,154257,92618],[172181,446552,0,152296,327602,307717,97469],[50322,376073,372093,0,451324,244726,54302],[370730,353830,196787,73065,0,370100,143376],[140246,370132,216672,279663,154289,0,13246],[376162,431771,426920,470087,381013,511143,0]],4,7,[[0,7],[1,9],[4,11],[5,6],[2],[3],[10]],[465589,469774,84746,275828,77764,495720,126885,233318,0,140666,498443,468312]⟩,(465589,469774,84746),(149654,453325,283990),112556,[0,1,4,5,2,3,3,0,0,1,6,2],8⟩
def W4_8_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,289500,0),(289499,0,289500),(1,1,1),(0,1,234890),(289499,289499,41646),(234889,511425,234888),(234889,234888,234888),(289499,12964,289500),(289499,12963,289499)]
def C4_8_1 : XC := ⟨⟨524389,[10594,188128,411977,106608,468681,372706,437508],[[0,170859,436070,316297,209773,57119,18205],[353530,0,285364,436577,323114,376034,361153],[88319,239025,0,98047,126834,136562,267812],[208092,87812,426342,0,287804,320195,393951],[314616,201275,397555,236585,0,33515,111546],[467270,148355,387827,204194,490874,0,456876],[506184,163236,256577,130438,412843,67513,0]],4,7,[[0,7],[1,9],[4,11],[5,6],[2],[3],[10]],[192837,338014,242923,246760,258428,249385,241878,250921,0,487042,88629,32081]⟩,(192837,338014,242923),(420023,390096,152439),432304,[0,1,4,5,2,3,3,0,0,1,6,2],8⟩
def W4_8_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,355380,0),(355379,0,355380),(1,1,1),(0,1,169010),(355379,355379,492888),(169009,306518,169008),(169009,169008,169008),(355379,217871,355380),(355379,217870,355379)]
def C4_8_2 : XC := ⟨⟨524389,[83369,245500,307733,465658,355051,54879,411306],[[0,166097,233262,285661,147354,352826,371569],[358292,0,508514,518370,153304,271959,486048],[291127,15875,0,335340,42722,86935,247646],[238728,6019,189049,0,316453,449804,55698],[377035,371085,481667,207936,0,440872,85582],[171563,252430,437454,74585,83517,0,503749],[152820,38341,276743,468691,438807,20640,0]],4,7,[[0,7],[1,9],[4,11],[5,6],[2],[3],[10]],[390456,240972,196674,1883,188149,303713,155648,40084,0,421100,461648,24002]⟩,(390456,240972,196674),(479089,205354,87967),504006,[0,1,4,5,2,3,3,0,0,1,6,2],8⟩
def W4_8_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,403901,0),(403900,0,403901),(1,1,1),(0,1,120489),(403900,403900,514245),(120488,230833,120487),(120488,120487,120487),(403900,293556,403901),(403900,293555,403900)]
def Gs4_9 : List Pg := [G0, G2, G7, G9]
def C4_9_0 : XC := ⟨⟨524389,[393291,421356,390361,461162,244176,437733,279399],[[0,257215,187742,124161,181791,130112,263166],[267174,0,48370,508910,108823,384014,146009],[336647,476019,0,258332,278091,161118,414102],[400228,15479,266057,0,432267,405697,234018],[342598,415566,246298,92122,0,90889,377120],[394277,140375,363271,118692,433500,0,384954],[261223,378380,110287,290371,147269,139435,0]],4,7,[[0,5],[1,8],[3,7],[6,10],[2],[4],[11]],[436904,469774,142116,247143,189745,16,17663,293443,383723,0,86035,522923]⟩,(436904,469774,142116),(196711,453325,398730),219237,[0,1,4,2,5,0,3,2,1,0,3,6],9⟩
def W4_9_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,289500,0),(289499,0,289500),(1,1,1),(0,1,234890),(289499,289499,41646),(234889,511425,234888),(234889,234888,234888),(289499,12964,289500),(289499,12963,289499)]
def C4_9_1 : XC := ⟨⟨524389,[393291,188128,390989,297873,225504,318783,153434],[[0,126216,317777,255160,50399,522538,393594],[398173,0,185125,136161,116997,43872,211258],[206612,339264,0,499413,82655,391901,206493],[269229,388228,24976,0,398902,143975,419692],[473990,407392,441734,125487,0,230963,384826],[1851,480517,132488,380414,293426,0,232591],[130795,313131,317896,104697,139563,291798,0]],4,7,[[0,5],[1,8],[3,7],[6,10],[2],[4],[11]],[442206,338014,268574,496129,470450,16,393525,115848,37347,0,300651,218452]⟩,(442206,338014,268574),(454929,390096,203741),190076,[0,1,4,2,5,0,3,2,1,0,3,6],9⟩
def W4_9_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,355380,0),(355379,0,355380),(1,1,1),(0,1,169010),(355379,355379,492888),(169009,306518,169008),(169009,169008,169008),(355379,217871,355380),(355379,217870,355379)]
def C4_9_2 : XC := ⟨⟨524389,[393291,245500,131708,112202,327096,373781,183986],[[0,283975,18866,97401,101511,14756,201330],[240414,0,448209,213020,227060,72665,453148],[505523,76180,0,100356,68317,185881,452037],[426988,311369,424033,0,3082,308414,323550],[422878,297329,456072,521307,0,364618,474112],[509633,451724,338508,215975,159771,0,49868],[323059,71241,72352,200839,50277,474521,0]],4,7,[[0,5],[1,8],[3,7],[6,10],[2],[4],[11]],[169764,240972,113669,305580,388557,16,113211,115046,103289,0,137667,307415]⟩,(169764,240972,113669),(397066,205354,446346),115340,[0,1,4,2,5,0,3,2,1,0,3,6],9⟩
def W4_9_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,403901,0),(403900,0,403901),(1,1,1),(0,1,120489),(403900,403900,514245),(120488,230833,120487),(120488,120487,120487),(403900,293556,403901),(403900,293555,403900)]
def Gs4_10 : List Pg := [G0, G2, G7, G9]
def C4_10_0 : XC := ⟨⟨524389,[477581,364924,461162,375398,348654,101803,398250],[[0,357875,164161,109945,90791,440620,173536],[166514,0,153533,437625,222680,209699,424644],[360228,370856,0,378972,43407,184491,165747],[414444,86764,145417,0,446213,401002,459655],[433598,301709,480982,78176,0,132742,186374],[83769,314690,339898,123387,391647,0,416855],[350853,99745,358642,64734,338015,107534,0]],4,7,[[1,4],[2,3],[6,9],[7,11],[0],[5],[8]],[58818,54613,439625,193968,446607,28667,364594,502704,25946,438354,0,30151]⟩,(58818,54613,439625),(374738,71071,240396),411701,[4,0,1,1,0,5,2,3,6,2,0,3],10⟩
def W4_10_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,289500,0),(289499,0,289500),(1,1,1),(0,1,234890),(289499,289499,41646),(234889,511425,234888),(234889,234888,234888),(289499,12964,289500),(289499,12963,289499)]
def C4_10_1 : XC := ⟨⟨524389,[178935,320247,297873,492593,40913,287003,437508],[[0,310239,57585,253969,184035,1315,399500],[214150,0,60492,366095,263839,110181,212437],[466804,463897,0,275043,307150,312559,504320],[270420,158294,249346,0,452628,315998,407050],[340354,260550,217239,71761,0,4754,219987],[523074,414208,211830,208391,519635,0,317257],[124889,311952,20069,117339,304402,207132,0]],4,7,[[1,4],[2,3],[6,9],[7,11],[0],[5],[8]],[331570,186373,281448,91276,265943,275002,386663,233882,435760,223738,0,56568]⟩,(331570,186373,281448),(104369,134300,371947),91953,[4,0,1,1,0,5,2,3,6,2,0,3],10⟩
def W4_10_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,355380,0),(355379,0,355380),(1,1,1),(0,1,169010),(355379,355379,492888),(169009,306518,169008),(169009,169008,169008),(355379,217871,355380),(355379,217870,355379)]
def C4_10_2 : XC := ⟨⟨524389,[234959,169598,112202,269166,392653,198064,411306],[[0,66029,493329,503709,144683,406620,485274],[458360,0,510584,311801,37876,90100,364025],[31060,13805,0,461498,393123,84544,178495],[20680,212588,62891,0,130869,150623,926],[379706,486513,131266,393520,0,472699,404066],[117769,434289,439845,373766,51690,0,57246],[39115,160364,345894,523463,120323,467143,0]],4,7,[[1,4],[2,3],[6,9],[7,11],[0],[5],[8]],[133951,283415,327697,239111,336222,220674,297493,312240,62741,386722,0,437666]⟩,(133951,283415,327697),(45303,319042,436419),20251,[4,0,1,1,0,5,2,3,6,2,0,3],10⟩
def W4_10_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,403901,0),(403900,0,403901),(1,1,1),(0,1,120489),(403900,403900,514245),(120488,230833,120487),(120488,120487,120487),(403900,293556,403901),(403900,293555,403900)]
def Gs4_11 : List Pg := [G0, G2, G7, G9]
def C4_11_0 : XC := ⟨⟨524389,[262191,236542,24465,375398,56818,474125,279399],[[0,302297,35115,331146,115345,343703,63964],[222092,0,85207,136086,129971,523590,279086],[489274,439182,0,290168,358772,308680,470762],[193243,388303,234221,0,347325,225978,396546],[409044,394418,165617,177064,0,405865,477958],[180686,799,215709,298411,118524,0,53808],[460425,245303,53627,127843,46431,470581,0]],4,7,[[1,5],[3,6],[4,8],[7,10],[0],[2],[9]],[58834,54609,439629,84762,468312,28683,255372,472553,56077,1466,494238,0]⟩,(58834,54609,439629),(374726,71063,240404),411877,[4,0,5,1,2,0,1,3,2,6,3,0],11⟩
def W4_11_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,289500,0),(289499,0,289500),(1,1,1),(0,1,234890),(289499,289499,41646),(234889,511425,234888),(234889,234888,234888),(289499,12964,289500),(289499,12963,289499)]
def C4_11_1 : XC := ⟨⟨524389,[262191,17966,411977,492593,209080,326920,153434],[[0,301802,332493,471880,326446,187059,502571],[222587,0,474994,197618,459538,450025,207680],[191896,49395,0,331659,147914,5413,518142],[52509,326771,192730,0,186550,287638,231863],[197943,64851,376475,337839,0,26215,9320],[337330,74364,518976,236751,498174,0,49224],[21818,316709,6247,292526,515069,475165,0]],4,7,[[1,5],[3,6],[4,8],[7,10],[0],[2],[9]],[331586,186369,281452,242939,32081,275018,13921,177314,492308,305937,467821,0]⟩,(331586,186369,281452),(104357,134292,371955),92129,[4,0,5,1,2,0,1,3,2,6,3,0],11⟩
def W4_11_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,355380,0),(355379,0,355380),(1,1,1),(0,1,169010),(355379,355379,492888),(169009,306518,169008),(169009,169008,169008),(355379,217871,355380),(355379,217870,355379)]
def C4_11_2 : XC := ⟨⟨524389,[262191,294641,307733,269166,12213,461123,183986],[[0,447484,285776,285012,46144,46908,123304],[76905,0,160497,33635,10600,117227,497467],[238613,363892,0,191389,34547,159826,270176],[239377,490754,333000,0,397131,80886,218479],[478245,513789,489842,127258,0,151205,195822],[477481,407162,364563,443503,373184,0,409334],[401085,26922,254213,305910,328567,115055,0]],4,7,[[1,5],[3,6],[4,8],[7,10],[0],[2],[9]],[133967,283411,327701,196690,24002,220690,255056,398963,500387,216974,86723,0]⟩,(133967,283411,327701),(45291,319034,436427),20427,[4,0,5,1,2,0,1,3,2,6,3,0],11⟩
def W4_11_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,403901,0),(403900,0,403901),(1,1,1),(0,1,120489),(403900,403900,514245),(120488,230833,120487),(120488,120487,120487),(403900,293556,403901),(403900,293555,403900)]
def rp4 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11]
def Ls4 : List (List ℕ) := [[0,1,2,3,4,5,6,7,8,9,10,11]]
def Y5 : YC where
  p := 524341
  T := [(0,1,2),(0,3,8),(0,4,11),(0,5,7),(1,3,10),(1,4,8),(1,5,6),(2,3,6),(2,4,7),(2,5,9),(3,4,5),(3,7,11),(4,6,9),(5,8,10),(6,7,8),(6,10,11),(7,9,10),(8,9,11)]
  fr := (0,1,3,4)
  W := [([(0,0,1)],[],[]),([],[(0,0,1)],[]),([(0,0,1)],[(1,0,1)],[]),([],[],[(0,0,1)]),([(0,0,1)],[(0,0,1)],[(0,0,1)]),([(0,1,1)],[(0,1,1)],[(0,1,1),(0,0,1)]),([(0,1,-1)],[(1,1,-1)],[(0,1,-1),(0,0,-1)]),([(1,1,1),(1,0,1),(0,0,-1)],[(1,1,1)],[(1,1,1),(1,0,1)]),([(0,0,1)],[],[(0,0,1)]),([(0,2,1),(0,1,2)],[(1,1,1),(0,2,1),(0,1,1)],[(0,2,1),(0,1,2),(0,0,1)]),([],[(0,1,1)],[(0,0,1)]),([(1,1,-1),(1,0,-1),(0,0,1)],[(1,1,-1)],[(1,1,-1)])]
  S0 := [(8,0,3,1,4,[(0,0,1)])]
  ps := some (2,0,1,3)
  S1 := []
  pt := (5,3,4,0)
  S2 := [(6,1,5,2,3,[(0,0,1)]),(7,0,5,2,4,[(0,0,1)]),(9,2,5,4,6,[(1,0,1),(0,0,-1)]),(10,1,3,5,8,[(0,0,1)]),(11,0,4,3,7,[(0,0,1)])]
  main := ⟨[([(1,1,1),(1,0,2),(0,2,1),(0,1,5),(0,0,3)],7,9,10),([(1,2,-1),(1,1,-3),(1,0,-2),(0,2,-1),(0,0,1)],8,9,11)],[(0,3,1),(0,2,6),(0,1,3),(0,0,-1)],[((0,1,5),[(0,1,1),(0,0,1)],[(0,0,1)]),((0,3,6),[(0,1,1)],[(1,0,1)])]⟩
  dg := 2
  lc := 1
  c4 := -6
  c3 := -3
  c2 := 1
  c1 := 0
  c0 := 0
  a := 3
  g := [(0,2,1),(0,1,4),(0,0,1)]
  rel := ⟨[([(1,0,-1),(0,1,-1),(0,0,-3)],7,9,10),([(1,1,1),(1,0,1),(0,1,1),(0,0,1)],8,9,11)],[(1,0,3),(0,2,-1),(0,1,-4),(0,0,-1)],[((0,1,5),[(0,1,1),(0,0,1)],[(0,0,1)]),((0,3,6),[(0,1,1)],[(1,0,1)])]⟩
  exs := []
  sols := [((135641,256109),[(1,0,0),(0,1,0),(1,135641,0),(0,0,1),(1,1,1),(256109,256109,256110),(268232,283404,268231),(376577,240937,376578),(1,0,1),(419045,403873,419046),(0,256109,1),(147764,283404,283404)]),((521292,138688),[(1,0,0),(0,1,0),(1,521292,0),(0,0,1),(1,1,1),(138688,138688,138689),(385653,240866,385652),(280425,283475,280426),(1,0,1),(237817,382604,237818),(0,138688,1),(243916,240866,240866)]),((391752,129538),[(1,0,0),(0,1,0),(1,391752,0),(0,0,1),(1,1,1),(129538,129538,129539),(394803,86,394802),(391665,524255,391666),(1,0,1),(391838,262214,391839),(0,129538,1),(132676,86,86)])]
def HL5 : List HD := []
def Gs5_0 : List Pg := [G0, G2, G7, G9]
def C5_0_0 : XC := ⟨⟨524341,[262178,436951,393255,154096,380332,382704,119011],[[0,214503,15889,367551,89399,347413,226328],[309838,0,143001,278147,131032,258425,444984],[508452,381340,0,89458,403024,283167,36589],[156790,246194,434883,0,471162,456163,341879],[434942,393309,121317,53179,0,325171,162950],[176928,265916,241174,68178,199170,0,26174],[298013,79357,487752,182462,361391,498167,0]],4,7,[[1,2],[3,8],[4,11],[5,7],[6],[9],[10]],[0,524339,253059,18,16,427375,66622,4438,18,442990,12141,339736]⟩,(0,524339,18),(0,524326,3),264,[0,0,0,1,2,3,4,3,1,5,6,2],0⟩
def W5_0_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,135641,0),(0,0,1),(1,1,1),(256109,256109,256110),(268232,283404,268231),(376577,240937,376578),(1,0,1),(419045,403873,419046),(0,256109,1),(147764,283404,283404)]
def C5_0_1 : XC := ⟨⟨524341,[262178,436951,393255,210258,200195,57003,166735],[[0,214503,15889,319745,228337,488591,41824],[309838,0,143001,218981,314683,480783,385818],[508452,381340,0,341045,515707,486768,43844],[204596,305360,183296,0,461814,48142,381639],[296004,209658,8634,62527,0,263551,94980],[35750,43558,37573,476199,260790,0,175075],[482517,138523,480497,142702,429361,349266,0]],4,7,[[1,2],[3,8],[4,11],[5,7],[6],[9],[10]],[0,524339,6098,18,16,121662,167912,285990,18,369470,246983,183469]⟩,(0,524339,18),(0,524326,3),264,[0,0,0,1,2,3,4,3,1,5,6,2],0⟩
def W5_0_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,521292,0),(0,0,1),(1,1,1),(138688,138688,138689),(385653,240866,385652),(280425,283475,280426),(1,0,1),(237817,382604,237818),(0,138688,1),(243916,240866,240866)]
def C5_0_2 : XC := ⟨⟨524341,[262178,436951,393255,171685,418636,99388,14032],[[0,214503,15889,27714,182771,117343,518359],[309838,0,143001,480046,30948,237966,122542],[508452,381340,0,427507,82284,374085,142017],[496627,44295,96834,0,115724,425198,229801],[341570,493393,442057,408617,0,459953,290234],[406998,286375,150256,99143,64388,0,13275],[5982,401799,382324,294540,234107,511066,0]],4,7,[[1,2],[3,8],[4,11],[5,7],[6],[9],[10]],[0,524339,265178,18,16,499603,289831,233727,18,236582,265283,1376]⟩,(0,524339,18),(0,524326,3),264,[0,0,0,1,2,3,4,3,1,5,6,2],0⟩
def W5_0_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,391752,0),(0,0,1),(1,1,1),(129538,129538,129539),(394803,86,394802),(391665,524255,391666),(1,0,1),(391838,262214,391839),(0,129538,1),(132676,86,86)]
def Gs5_3 : List Pg := [G1, G3, G5, G6, G8]
def C5_3_0 : XC := ⟨⟨524341,[436951,2,48159,337076,195329,205466],[[0,190670,230851,381337,740,231588],[333671,0,175332,317782,137950,429129],[293490,349009,0,308098,208778,278905],[143004,206559,216243,0,226546,252553],[523601,386391,315563,297795,0,70088],[292753,95212,245436,271788,454253,0]],5,6,[[0,8],[1,10],[2,6],[4,5],[7,11],[9]],[524323,4,18205,0,524327,84861,500168,477454,524323,364774,500095,46887]⟩,(524323,4,0),(524338,8,0),524209,[0,1,2,0,3,3,2,4,0,5,1,4],3⟩
def W5_3_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,135641,0),(0,0,1),(1,1,1),(256109,256109,256110),(268232,283404,268231),(376577,240937,376578),(1,0,1),(419045,403873,419046),(0,256109,1),(147764,283404,283404)]
def C5_3_1 : XC := ⟨⟨524341,[436951,2,350779,337076,444194,420160],[[0,190670,151226,381337,484163,111045],[333671,0,15519,317782,280400,180137],[373115,508822,0,291156,342782,396530],[143004,206559,233185,0,226349,32836],[40178,243941,181559,297992,0,102560],[413296,344204,127811,491505,421781,0]],5,6,[[0,8],[1,10],[2,6],[4,5],[7,11],[9]],[524323,4,512127,0,524327,155732,313802,280978,524323,395756,30411,243363]⟩,(524323,4,0),(524338,8,0),524209,[0,1,2,0,3,3,2,4,0,5,1,4],3⟩
def W5_3_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,521292,0),(0,0,1),(1,1,1),(138688,138688,138689),(385653,240866,385652),(280425,283475,280426),(1,0,1),(237817,382604,237818),(0,138688,1),(243916,240866,240866)]
def C5_3_2 : XC := ⟨⟨524341,[436951,2,485754,337076,485747,91329],[[0,190670,189933,381337,39447,229377],[333671,0,238154,317782,58322,375858],[334408,286187,0,20416,449435,87222],[143004,206559,503925,0,23771,286634],[484894,466019,74906,500570,0,351666],[294964,148483,437119,237707,172675,0]],5,6,[[0,8],[1,10],[2,6],[4,5],[7,11],[9]],[524323,4,518308,0,524327,283832,234664,290460,524323,287864,518152,233881]⟩,(524323,4,0),(524338,8,0),524209,[0,1,2,0,3,3,2,4,0,5,1,4],3⟩
def W5_3_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,391752,0),(0,0,1),(1,1,1),(129538,129538,129539),(394803,86,394802),(391665,524255,391666),(1,0,1),(391838,262214,391839),(0,129538,1),(132676,86,86)]
def Gs5_6 : List Pg := [G1, G3, G5, G6, G8]
def C5_6_0 : XC := ⟨⟨524341,[289165,48159,172685,470599,284502,380332],[[0,330220,181057,426229,51051,149382],[194121,0,97246,362013,54581,430536],[343284,427095,0,456465,87033,45824],[98112,162328,67876,0,248394,355869],[473290,469760,437308,275947,0,311929],[374959,93805,478517,168472,212412,0]],5,6,[[1,5],[2,3],[4,9],[7,8],[10,11],[0]],[457719,12119,481963,24173,494011,350118,0,151641,481892,65045,234765,518320]⟩,(457719,12119,24173),(300321,219732,110487),390317,[5,0,1,1,2,0,0,3,3,2,4,4],6⟩
def W5_6_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,135641,0),(0,0,1),(1,1,1),(256109,256109,256110),(268232,283404,268231),(376577,240937,376578),(1,0,1),(419045,403873,419046),(0,256109,1),(147764,283404,283404)]
def C5_6_1 : XC := ⟨⟨524341,[273354,350779,232400,488930,27183,200195],[[0,307724,422543,234946,120127,173108],[216617,0,375586,135394,376592,422014],[101798,148755,0,175555,98385,78411],[289395,388947,348786,0,409888,207352],[404214,147749,425956,114453,0,92711],[351233,102327,445930,316989,431630,0]],5,6,[[1,5],[2,3],[4,9],[7,8],[10,11],[0]],[356429,246961,326016,210539,289588,167847,0,366097,42627,472125,259246,18217]⟩,(356429,246961,210539),(358670,446467,278713),458308,[5,0,1,1,2,0,0,3,3,2,4,4],6⟩
def W5_6_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,521292,0),(0,0,1),(1,1,1),(138688,138688,138689),(385653,240866,385652),(280425,283475,280426),(1,0,1),(237817,382604,237818),(0,138688,1),(243916,240866,240866)]
def C5_6_2 : XC := ⟨⟨524341,[223993,485754,280023,37449,143589,418636],[[0,231760,297582,166257,100435,373633],[292581,0,209794,267970,466417,201532],[226759,314547,0,191820,89796,486449],[358084,256371,332521,0,18965,384705],[423906,57924,434545,505376,0,494737],[150708,322809,37892,139636,29604,0]],5,6,[[1,5],[2,3],[4,9],[7,8],[10,11],[0]],[234510,265261,240697,289677,265107,6448,0,6699,524187,511362,30342,512139]⟩,(234510,265261,289677),(389907,382417,135039),200585,[5,0,1,1,2,0,0,3,3,2,4,4],6⟩
def W5_6_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,391752,0),(0,0,1),(1,1,1),(129538,129538,129539),(394803,86,394802),(391665,524255,391666),(1,0,1),(391838,262214,391839),(0,129538,1),(132676,86,86)]
def Gs5_9 : List Pg := [G0, G2, G7, G9]
def C5_9_0 : XC := ⟨⟨524341,[322864,172685,45386,147356,382704,18591,205466],[[0,340995,113072,423460,485953,155593,374937],[183346,0,49197,338175,342139,303854,351816],[411269,475144,0,508601,305956,386304,98065],[100881,186166,15740,0,408682,317565,61710],[38388,182202,218385,115659,0,465826,416173],[368748,220487,138037,206776,58515,0,517997],[149404,172525,426276,462631,108168,6344,0]],4,7,[[2,5],[4,6],[7,10],[8,11],[0],[1],[3]],[81351,313753,239100,159567,30330,357963,459296,175978,240918,0,392735,428012]⟩,(81351,313753,159567),(81888,212739,123515),315185,[4,5,0,6,1,0,1,2,3,0,2,3],9⟩
def W5_9_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,135641,0),(0,0,1),(1,1,1),(256109,256109,256110),(268232,283404,268231),(376577,240937,376578),(1,0,1),(419045,403873,419046),(0,256109,1),(147764,283404,283404)]
def C5_9_1 : XC := ⟨⟨524341,[434749,232400,100198,169458,57003,131542,420160],[[0,29981,133714,508126,103974,420288,134275],[494360,0,351204,501457,80210,210432,404200],[390627,173137,0,85389,180518,102563,444027],[16215,22884,438952,0,228499,233337,213330],[420367,444131,343823,295842,0,23481,315615],[104053,313909,421778,291004,500860,0,120818],[390066,120141,80314,311011,208726,403523,0]],4,7,[[2,5],[4,6],[7,10],[8,11],[0],[1],[3]],[154871,475638,261815,128585,234753,171277,52216,94754,283456,0,167683,56649]⟩,(154871,475638,128585),(306537,432653,274324),399929,[4,5,0,6,1,0,1,2,3,0,2,3],9⟩
def W5_9_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,521292,0),(0,0,1),(1,1,1),(138688,138688,138689),(385653,240866,385652),(280425,283475,280426),(1,0,1),(237817,382604,237818),(0,138688,1),(243916,240866,240866)]
def C5_9_2 : XC := ⟨⟨524341,[517895,280023,81765,382017,99388,349480,91329],[[0,312369,38221,124145,414022,281858,194340],[211972,0,63286,483805,379583,149307,170815],[486120,461055,0,330454,189409,422395,432839],[400196,40536,193887,0,433446,325318,355616],[110319,144758,334932,90895,0,192767,481855],[242483,375034,101946,199023,331574,0,137037],[330001,353526,91502,168725,42486,387304,0]],4,7,[[2,5],[4,6],[7,10],[8,11],[0],[1],[3]],[287759,259339,23186,236477,259234,519706,12979,253759,524236,0,488330,40406]⟩,(287759,259339,236477),(135988,403188,126484),335152,[4,5,0,6,1,0,1,2,3,0,2,3],9⟩
def W5_9_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,391752,0),(0,0,1),(1,1,1),(129538,129538,129539),(394803,86,394802),(391665,524255,391666),(1,0,1),(391838,262214,391839),(0,129538,1),(132676,86,86)]
def rp5 : List ℕ := [0,3,6,9]
def Ls5 : List (List ℕ) := [[0,1,2,3,4,5,6,7,8,9,10,11],[2,0,1,4,5,3,8,6,7,10,11,9],[1,2,0,5,3,4,7,8,6,11,9,10]]
def Y6 : YC where
  p := 524369
  T := [(0,1,4),(0,2,5),(0,3,8),(0,7,11),(1,2,3),(1,5,6),(1,8,10),(2,4,7),(2,6,9),(3,4,6),(3,5,7),(3,10,11),(4,5,8),(4,9,11),(5,9,10),(6,7,10),(6,8,11),(7,8,9)]
  fr := (0,1,2,6)
  W := [([(0,0,1)],[],[]),([],[(0,0,1)],[]),([],[],[(0,0,1)]),([],[(0,0,1)],[(0,1,1)]),([(0,1,-1)],[(0,1,-1),(0,0,1)],[]),([(0,0,1)],[],[(0,0,1)]),([(0,0,1)],[(0,0,1)],[(0,0,1)]),([(0,1,1)],[(0,1,1),(0,0,-1)],[(0,2,1)]),([(0,2,-1)],[(0,1,-1),(0,0,1)],[(0,2,-1),(0,1,1)]),([(0,2,1),(0,1,-2),(0,0,1)],[(0,2,1),(0,1,-2),(0,0,1)],[(0,3,1),(0,2,-1),(0,0,1)]),([(0,4,1),(0,3,-2),(0,2,2)],[(0,2,-1),(0,1,2),(0,0,-1)],[(0,4,1),(0,3,-3),(0,2,4),(0,1,-2)]),([(0,4,1),(0,3,-2),(0,2,2)],[(0,4,1),(0,3,-3),(0,2,4),(0,1,-3),(0,0,1)],[(0,5,1),(0,4,-2),(0,3,2),(0,2,-1)])]
  S0 := [(5,0,2,1,6,[(0,0,1)])]
  ps := none
  S1 := []
  pt := (3,1,2,0)
  S2 := [(4,0,1,3,6,[(0,0,1)]),(7,2,4,3,5,[(0,0,1)]),(8,0,3,4,5,[(0,0,1)]),(9,2,6,7,8,[(0,1,1)]),(10,1,8,5,9,[(0,1,1)]),(11,0,7,3,10,[(0,1,1)])]
  main := ⟨[([(0,0,1)],6,7,10)],[(0,5,1),(0,4,-3),(0,3,5),(0,2,-4),(0,1,1),(0,0,1)],[((0,1,3),[(0,1,1)],[(0,0,1)])]⟩
  dg := 0
  lc := 1
  c4 := 3
  c3 := -5
  c2 := 4
  c1 := -1
  c0 := -1
  a := 1
  g := []
  rel := ⟨[],[],[]⟩
  exs := []
  sols := [((0,490388),[(1,0,0),(0,1,0),(0,0,1),(0,1,490388),(33981,33982,0),(1,0,1),(1,1,1),(490388,490387,47823),(476546,33982,442565),(115786,115786,422715),(469430,408583,162501),(469430,196483,80696)]),((0,204342),[(1,0,0),(0,1,0),(0,0,1),(0,1,204342),(320027,320028,0),(1,0,1),(1,1,1),(204342,204341,149494),(374875,320028,54848),(265180,265180,112991),(147645,259189,299834),(147645,95493,354681)]),((0,155805),[(1,0,0),(0,1,0),(0,0,1),(0,1,155805),(368564,368565,0),(1,0,1),(1,1,1),(155805,155804,59539),(464830,368565,96266),(272299,272299,326747),(28958,252070,498879),(28958,343075,70775)]),((0,146073),[(1,0,0),(0,1,0),(0,0,1),(0,1,146073),(378296,378297,0),(1,0,1),(1,1,1),(146073,146072,222350),(302019,378297,448092),(454574,454574,217710),(4655,69795,241519),(4655,95447,165241)]),((0,52133),[(1,0,0),(0,1,0),(0,0,1),(0,1,52133),(472236,472237,0),(1,0,1),(1,1,1),(52133,52132,45162),(479207,472237,6971),(465266,465266,492944),(398055,59103,370377),(398055,318245,377347)])]
def HL6 : List HD := []
def Gs6_0 : List Pg := [G0, G2, G7, G9]
def C6_0_0 : XC := ⟨⟨524369,[262192,87395,225431,158892,393276,173398,173808],[[0,452864,202353,57508,460809,414061,205330],[71505,0,89374,360693,476698,238732,329611],[322016,434995,0,88066,455079,78545,425474],[466861,163676,436303,0,115510,122507,447837],[63560,47671,69290,408859,0,424748,60451],[110308,285637,445824,401862,99621,0,474490],[319039,194758,98895,76532,463918,49879,0]],4,7,[[1,4],[2,5],[3,8],[7,11],[6],[9],[10]],[0,524367,18,437078,456405,18,16,404409,32671,36132,10376,10824]⟩,(0,524367,18),(0,524354,3),264,[0,0,1,2,0,1,4,3,2,5,6,3],0⟩
def W6_0_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(0,1,490388),(33981,33982,0),(1,0,1),(1,1,1),(490388,490387,47823),(476546,33982,442565),(115786,115786,422715),(469430,408583,162501),(469430,196483,80696)]
def C6_0_1 : XC := ⟨⟨524369,[262192,87395,412664,136379,393276,484997,55860],[[0,452864,15274,241835,460809,419394,461640],[71505,0,154411,268297,476698,413288,176325],[509095,369958,0,263421,26424,211486,318023],[282534,256072,260948,0,211136,266730,99027],[63560,47671,497945,313233,0,329122,210423],[104975,111081,312883,257639,195247,0,427542],[62729,348044,206346,425342,313946,96827,0]],4,7,[[1,4],[2,5],[3,8],[7,11],[6],[9],[10]],[0,524367,18,7571,408682,18,16,184734,347208,454740,159313,425213]⟩,(0,524367,18),(0,524354,3),264,[0,0,1,2,0,1,4,3,2,5,6,3],0⟩
def W6_0_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(0,1,204342),(320027,320028,0),(1,0,1),(1,1,1),(204342,204341,149494),(374875,320028,54848),(265180,265180,112991),(147645,259189,299834),(147645,95493,354681)]
def C6_0_2 : XC := ⟨⟨524369,[262192,87395,456768,465126,393276,511896,332434],[[0,452864,171050,341160,460809,195244,223918],[71505,0,285484,465062,476698,496882,488831],[353319,238885,0,34318,220750,184292,388859],[183209,59307,490051,0,392120,9429,9014],[63560,47671,303619,132249,0,148138,171845],[329125,27487,340077,514940,376231,0,16535],[300451,35538,135510,515355,352524,507834,0]],4,7,[[1,4],[2,5],[3,8],[7,11],[6],[9],[10]],[0,524367,18,182643,311608,18,16,235725,471289,93158,85778,63431]⟩,(0,524367,18),(0,524354,3),264,[0,0,1,2,0,1,4,3,2,5,6,3],0⟩
def W6_0_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(0,1,155805),(368564,368565,0),(1,0,1),(1,1,1),(155805,155804,59539),(464830,368565,96266),(272299,272299,326747),(28958,252070,498879),(28958,343075,70775)]
def C6_0_3 : XC := ⟨⟨524369,[262192,87395,17334,387345,393276,31450,453554],[[0,452864,513822,487067,460809,467767,70349],[71505,0,202088,515927,476698,374955,208803],[10547,322281,0,251538,300938,317348,388091],[37302,8442,272831,0,340915,440429,60120],[63560,47671,223431,183454,0,199343,280157],[56602,149414,207021,83940,325026,0,523364],[454020,315566,136278,464249,244212,1005,0]],4,7,[[1,4],[2,5],[3,8],[7,11],[6],[9],[10]],[0,524367,18,7467,292144,18,16,39573,492265,387787,12800,161599]⟩,(0,524367,18),(0,524354,3),264,[0,0,1,2,0,1,4,3,2,5,6,3],0⟩
def W6_0_3 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(0,1,146073),(378296,378297,0),(1,0,1),(1,1,1),(146073,146072,222350),(302019,378297,448092),(454574,454574,217710),(4655,69795,241519),(4655,95447,165241)]
def C6_0_4 : XC := ⟨⟨524369,[262192,87395,462553,519477,393276,65075,116354],[[0,452864,305138,8562,460809,267320,246400],[71505,0,317378,10790,476698,168423,202693],[219231,206991,0,268384,315672,304730,243337],[515807,513579,255985,0,306849,265261,472458],[63560,47671,208697,217520,0,233409,55737],[257049,355946,219639,259108,290960,0,393356],[277969,321676,281032,51911,468632,131013,0]],4,7,[[1,4],[2,5],[3,8],[7,11],[6],[9],[10]],[0,524367,18,414023,104264,18,16,184283,229742,76925,256152,387697]⟩,(0,524367,18),(0,524354,3),264,[0,0,1,2,0,1,4,3,2,5,6,3],0⟩
def W6_0_4 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(0,1,52133),(472236,472237,0),(1,0,1),(1,1,1),(52133,52132,45162),(479207,472237,6971),(465266,465266,492944),(398055,59103,370377),(398055,318245,377347)]
def Gs6_3 : List Pg := [G1, G3, G5, G6, G8]
def C6_3_0 : XC := ⟨⟨524369,[225431,2,173388,75238,363030,88727],[[0,177253,69623,168368,51355,468094],[347116,0,163375,30548,304866,418260],[454746,360994,0,437975,154591,476609],[356001,493821,86394,0,386271,503727],[473014,219503,369778,138098,0,296184],[56275,106109,47760,20642,228185,0]],5,6,[[0,8],[1,2],[4,6],[5,7],[10,11],[9]],[87291,388445,524365,0,77191,87287,475732,255886,508485,60400,282457,282457]⟩,(87291,388445,524365),(101958,252521,524361),290496,[0,1,1,0,2,3,2,3,0,5,4,4],3⟩
def W6_3_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(0,1,490388),(33981,33982,0),(1,0,1),(1,1,1),(490388,490387,47823),(476546,33982,442565),(115786,115786,422715),(469430,408583,162501),(469430,196483,80696)]
def C6_3_1 : XC := ⟨⟨524369,[412664,2,468455,244025,494584,401105],[[0,429904,349053,310012,405253,324402],[94465,0,79158,166407,339193,485994],[175316,445211,0,92521,76501,98326],[214357,357962,431848,0,283756,316167],[119116,185176,447868,240613,0,479538],[199967,38375,426043,208202,44831,0]],5,6,[[0,8],[1,2],[4,6],[5,7],[10,11],[9]],[516798,292999,524365,0,404124,516794,285424,46638,230772,350509,361201,361201]⟩,(516798,292999,524365),(435727,61629,524361),294000,[0,1,1,0,2,3,2,3,0,5,4,4],3⟩
def W6_3_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(0,1,204342),(320027,320028,0),(1,0,1),(1,1,1),(204342,204341,149494),(374875,320028,54848),(265180,265180,112991),(147645,259189,299834),(147645,95493,354681)]
def C6_3_2 : XC := ⟨⟨524369,[456768,2,465162,521937,140332,106583],[[0,361147,412736,116623,52015,103604],[163222,0,102077,462970,285337,147617],[111633,422292,0,434051,301515,133855],[407746,61399,90318,0,80508,420260],[472354,239032,222854,443861,0,187349],[420765,376752,390514,104109,337020,0]],5,6,[[0,8],[1,2],[4,6],[5,7],[10,11],[9]],[341726,98851,524365,0,96418,341722,440573,189795,17255,132239,317128,317128]⟩,(341726,98851,524365),(56969,197702,524361),408456,[0,1,1,0,2,3,2,3,0,5,4,4],3⟩
def W6_3_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(0,1,155805),(368564,368565,0),(1,0,1),(1,1,1),(155805,155804,59539),(464830,368565,96266),(272299,272299,326747),(28958,252070,498879),(28958,343075,70775)]
def C6_3_3 : XC := ⟨⟨524369,[17334,2,96986,243819,515593,250969],[[0,260460,321177,384102,326129,386846],[263909,0,310429,251129,55137,401615],[203192,213940,0,292520,429319,15348],[140267,273240,231849,0,41558,137216],[198240,469232,95050,482811,0,360900],[137523,122754,509021,387153,163469,0]],5,6,[[0,8],[1,2],[4,6],[5,7],[10,11],[9]],[516902,59923,524365,0,258832,516898,52452,424875,135196,155736,415141,415141]⟩,(516902,59923,524365),(86165,119846,524361),119973,[0,1,1,0,2,3,2,3,0,5,4,4],3⟩
def W6_3_3 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(0,1,146073),(378296,378297,0),(1,0,1),(1,1,1),(146073,146072,222350),(302019,378297,448092),(454574,454574,217710),(4655,69795,241519),(4655,95447,165241)]
def C6_3_4 : XC := ⟨⟨524369,[462553,2,205217,428753,71770,510656],[[0,200992,373012,212990,309312,481332],[323377,0,155462,280863,302538,119823],[151357,368907,0,29686,39137,181334],[311379,243506,494683,0,18273,146978],[215057,221831,485232,506096,0,344490],[43037,404546,343035,377391,179879,0]],5,6,[[0,8],[1,2],[4,6],[5,7],[10,11],[9]],[110346,208532,524365,0,212165,110342,318874,131556,156924,349864,197164,197164]⟩,(110346,208532,524365),(367985,417064,524361),459566,[0,1,1,0,2,3,2,3,0,5,4,4],3⟩
def W6_3_4 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(0,1,52133),(472236,472237,0),(1,0,1),(1,1,1),(52133,52132,45162),(479207,472237,6971),(465266,465266,492944),(398055,59103,370377),(398055,318245,377347)]
def Gs6_6 : List Pg := [G1, G3, G5, G6, G8]
def C6_6_0 : XC := ⟨⟨524369,[262181,337094,173388,309094,53758,393276],[[0,166845,464050,12407,128816,190680],[357524,0,409374,444384,99747,238347],[60319,114995,0,119734,168751,173490],[511962,79985,404635,0,64010,112153],[395553,424622,355618,460359,0,350419],[333689,286022,350879,412216,173950,0]],5,6,[[1,5],[2,9],[3,4],[7,10],[8,11],[0]],[524353,2,14,48637,48637,524367,0,96516,212245,102054,300621,304258]⟩,(524353,2,14),(12,524362,524364),88,[5,0,1,2,2,0,0,3,4,1,3,4],6⟩
def W6_6_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(0,1,490388),(33981,33982,0),(1,0,1),(1,1,1),(490388,490387,47823),(476546,33982,442565),(115786,115786,422715),(469430,408583,162501),(469430,196483,80696)]
def C6_6_1 : XC := ⟨⟨524369,[262181,337094,468455,314448,182627,393276],[[0,166845,427182,455235,31276,190680],[357524,0,236088,521382,429460,238347],[97187,288281,0,350283,398630,460632],[69134,2987,174086,0,98218,428546],[493093,94909,125739,426151,0,246187],[333689,286022,63737,95823,278182,0]],5,6,[[1,5],[2,9],[3,4],[7,10],[8,11],[0]],[524353,2,14,238945,238945,524367,0,280864,129249,491199,256258,172355]⟩,(524353,2,14),(12,524362,524364),88,[5,0,1,2,2,0,0,3,4,1,3,4],6⟩
def W6_6_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(0,1,204342),(320027,320028,0),(1,0,1),(1,1,1),(204342,204341,149494),(374875,320028,54848),(265180,265180,112991),(147645,259189,299834),(147645,95493,354681)]
def C6_6_2 : XC := ⟨⟨524369,[262181,337094,465162,438748,299752,393276],[[0,166845,370141,128732,377223,190680],[357524,0,415698,333793,86234,238347],[154228,108671,0,275525,352387,519241],[395637,190576,248844,0,340363,392458],[147146,438135,171982,184006,0,145098],[333689,286022,5128,131911,379271,0]],5,6,[[1,5],[2,9],[3,4],[7,10],[8,11],[0]],[524353,2,14,83796,83796,524367,0,225381,415633,237903,208321,164934]⟩,(524353,2,14),(12,524362,524364),88,[5,0,1,2,2,0,0,3,4,1,3,4],6⟩
def W6_6_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(0,1,155805),(368564,368565,0),(1,0,1),(1,1,1),(155805,155804,59539),(464830,368565,96266),(272299,272299,326747),(28958,252070,498879),(28958,343075,70775)]
def C6_6_3 : XC := ⟨⟨524369,[262181,337094,96986,372721,20045,393276],[[0,166845,349719,210388,165679,190680],[357524,0,342034,360569,85062,238347],[174650,182335,0,44502,373269,235436],[313981,163800,479867,0,1524,272478],[358690,439307,151100,522845,0,42220],[333689,286022,288933,251891,482149,0]],5,6,[[1,5],[2,9],[3,4],[7,10],[8,11],[0]],[524353,2,14,471917,471917,524367,0,19138,100102,354487,300162,332312]⟩,(524353,2,14),(12,524362,524364),88,[5,0,1,2,2,0,0,3,4,1,3,4],6⟩
def W6_6_3 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(0,1,146073),(378296,378297,0),(1,0,1),(1,1,1),(146073,146072,222350),(302019,378297,448092),(454574,454574,217710),(4655,69795,241519),(4655,95447,165241)]
def C6_6_4 : XC := ⟨⟨524369,[262181,337094,205217,237512,186264,393276],[[0,166845,248036,27463,59726,190680],[357524,0,26895,175153,324394,238347],[276333,497474,0,449371,327741,279638],[496906,349216,74998,0,234773,510469],[464643,199975,196628,289596,0,455478],[333689,286022,244731,13900,68891,0]],5,6,[[1,5],[2,9],[3,4],[7,10],[8,11],[0]],[524353,2,14,205495,205495,524367,0,426773,191553,387492,507711,74837]⟩,(524353,2,14),(12,524362,524364),88,[5,0,1,2,2,0,0,3,4,1,3,4],6⟩
def W6_6_4 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(0,1,52133),(472236,472237,0),(1,0,1),(1,1,1),(52133,52132,45162),(479207,472237,6971),(465266,465266,492944),(398055,59103,370377),(398055,318245,377347)]
def Gs6_9 : List Pg := [G0, G2, G7, G9]
def C6_9_0 : XC := ⟨⟨524369,[337094,372118,164232,471850,173398,460805,88727],[[0,20107,388267,163304,299833,192982,109997],[504262,0,333674,471155,138610,366781,96212],[136102,190695,0,65694,177631,84842,227193],[361065,53214,458675,0,109580,402309,165438],[224536,385759,346738,414789,0,297210,317708],[331387,157588,439527,122060,227159,0,462987],[414372,428157,297176,358931,206661,61382,0]],4,7,[[2,6],[4,11],[5,10],[7,8],[0],[1],[3]],[488237,410550,47897,463969,219192,11765,422315,439616,12247,0,101270,82231]⟩,(488237,410550,47897),(468645,71823,469808),87942,[4,5,0,6,1,2,0,3,3,0,2,1],9⟩
def W6_9_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(0,1,490388),(33981,33982,0),(1,0,1),(1,1,1),(490388,490387,47823),(476546,33982,442565),(115786,115786,422715),(469430,408583,162501),(469430,196483,80696)]
def C6_9_1 : XC := ⟨⟨524369,[337094,363937,272301,120853,484997,353498,401105],[[0,122287,97302,147877,242272,445573,203027],[402082,0,82178,391482,190113,92778,463408],[427067,442191,0,472797,59935,222413,168717],[376492,132887,51572,0,127894,56565,435806],[282097,334256,464434,396475,0,384172,402215],[78796,431591,301956,467804,140197,0,241725],[321342,60961,355652,88563,122154,282644,0]],4,7,[[2,6],[4,11],[5,10],[7,8],[0],[1],[3]],[69629,445973,41937,173860,143414,111566,33170,355069,453521,0,331573,272488]⟩,(69629,445973,41937),(492513,72442,247207),426530,[4,5,0,6,1,2,0,3,3,0,2,1],9⟩
def W6_9_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(0,1,204342),(320027,320028,0),(1,0,1),(1,1,1),(204342,204341,149494),(374875,320028,54848),(265180,265180,112991),(147645,259189,299834),(147645,95493,354681)]
def C6_9_2 : XC := ⟨⟨524369,[337094,155919,475632,203872,511896,82101,106583],[[0,338858,181662,304379,410992,473693,206314],[185511,0,419178,121073,355171,483616,88525],[342707,105191,0,234571,58403,469715,388081],[219990,403296,289798,0,193632,499462,340237],[113377,169198,465966,330737,0,162527,304427],[50676,40753,54654,24907,361842,0,390910],[318055,435844,136288,184132,219942,133459,0]],4,7,[[2,6],[4,11],[5,10],[7,8],[0],[1],[3]],[431211,238021,141603,392130,273173,48445,286466,347431,141657,0,157357,15712]⟩,(431211,238021,141603),(482399,102598,211612),519737,[4,5,0,6,1,2,0,3,3,0,2,1],9⟩
def W6_9_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(0,1,155805),(368564,368565,0),(1,0,1),(1,1,1),(155805,155804,59539),(464830,368565,96266),(272299,272299,326747),(28958,252070,498879),(28958,343075,70775)]
def C6_9_3 : XC := ⟨⟨524369,[337094,105261,261032,434371,31450,76157,250969],[[0,13994,498882,283458,521063,55064,24226],[510375,0,186630,234885,335468,462120,187233],[25487,337739,0,94825,228847,355547,396755],[240911,289484,429544,0,411277,307751,347861],[3306,188901,295522,113092,0,172135,371331],[469305,62249,168822,216618,352234,0,406973],[500143,337136,127614,176508,153038,117396,0]],4,7,[[2,6],[4,11],[5,10],[7,8],[0],[1],[3]],[136582,486061,71608,368633,433803,208190,169882,189050,315969,0,258847,486386]⟩,(136582,486061,71608),(397421,166760,348975),478745,[4,5,0,6,1,2,0,3,3,0,2,1],9⟩
def W6_9_3 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(0,1,146073),(378296,378297,0),(1,0,1),(1,1,1),(146073,146072,222350),(302019,378297,448092),(454574,454574,217710),(4655,69795,241519),(4655,95447,165241)]
def C6_9_4 : XC := ⟨⟨524369,[337094,112507,516335,300340,65075,338509,510656],[[0,481810,470063,328098,463425,395037,419723],[42559,0,115596,442799,233231,239725,94924],[54306,408773,0,246044,397790,257608,415137],[196271,81570,278325,0,115151,244744,65500],[60944,291138,126579,409218,0,296270,8499],[129332,284644,266761,279625,228099,0,38825],[104646,429445,109232,458869,515870,485544,0]],4,7,[[2,6],[4,11],[5,10],[7,8],[0],[1],[3]],[447444,516875,221296,174505,503585,144371,136877,241965,125346,0,199743,191893]⟩,(447444,516875,221296),(256468,110776,295515),59713,[4,5,0,6,1,2,0,3,3,0,2,1],9⟩
def W6_9_4 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(0,1,52133),(472236,472237,0),(1,0,1),(1,1,1),(52133,52132,45162),(479207,472237,6971),(465266,465266,492944),(398055,59103,370377),(398055,318245,377347)]
def rp6 : List ℕ := [0,3,6,9]
def Ls6 : List (List ℕ) := [[0,1,2,3,4,5,6,7,8,9,10,11],[2,0,1,4,5,3,8,6,7,10,11,9],[1,2,0,5,3,4,7,8,6,11,9,10]]
def Y7 : YC where
  p := 524353
  T := [(0,1,4),(0,2,5),(0,3,8),(0,7,11),(1,2,3),(1,5,6),(1,8,10),(2,4,7),(2,6,9),(3,4,11),(3,5,10),(3,6,7),(4,5,9),(4,6,8),(5,7,8),(6,10,11),(7,9,10),(8,9,11)]
  fr := (0,1,2,6)
  W := [([(0,0,1)],[],[]),([],[(0,0,1)],[]),([],[],[(0,0,1)]),([],[(0,0,1)],[(1,0,1)]),([(0,0,1)],[(0,1,1)],[]),([(0,0,1)],[],[(0,0,1)]),([(0,0,1)],[(0,0,1)],[(0,0,1)]),([(0,0,-1)],[(0,1,-1)],[(1,1,-1),(1,0,1),(0,0,-1)]),([(1,1,1),(1,0,-1),(0,0,1)],[(0,1,1)],[(1,1,1)]),([(0,1,-1)],[(0,1,-1)],[(0,1,-1),(0,0,1)]),([(2,1,1),(2,0,-1),(1,0,1)],[(1,0,1),(0,0,-1)],[(2,1,1)]),([(1,0,1),(0,0,-1)],[(1,2,1)],[(2,2,1),(2,1,-1),(1,1,1)])]
  S0 := [(5,0,2,1,6,[(0,0,1)])]
  ps := some (3,1,2,0)
  S1 := []
  pt := (4,0,1,2)
  S2 := [(7,2,4,3,6,[(0,0,1)]),(8,0,3,4,6,[(0,0,1)]),(9,2,6,4,5,[(0,0,1)]),(10,1,8,3,5,[(0,0,1)]),(11,0,7,3,4,[(0,0,1)])]
  main := ⟨[([(2,3,-2),(2,2,4),(2,1,-2),(1,2,-7),(1,1,11),(1,0,-4),(0,1,-5),(0,0,4)],5,7,8),([(0,4,-1),(0,3,5),(0,2,-8),(0,1,4)],6,10,11),([(1,4,1),(1,3,-6),(1,2,9),(1,1,-4),(0,3,1),(0,2,-5),(0,1,4)],7,9,10),([(1,2,1),(1,1,-1),(0,1,1)],8,9,11)],[(0,3,1),(0,2,-5),(0,1,7),(0,0,-4)],[((0,1,8),[(0,1,1)],[(1,0,1)]),((0,3,10),[(1,1,1),(1,0,-1),(0,0,1)],[(1,0,1)])]⟩
  dg := 2
  lc := 1
  c4 := 5
  c3 := -7
  c2 := 4
  c1 := 0
  c0 := 0
  a := 2
  g := [(0,2,-1),(0,1,3),(0,0,-1)]
  rel := ⟨[([(1,1,-3),(1,0,3),(0,0,-3)],5,7,8),([(0,3,-1),(0,2,3),(0,1,-2)],6,10,11),([(1,3,1),(1,2,-4),(1,1,3),(0,2,1),(0,1,-3)],7,9,10),([(1,1,1),(1,0,-1),(0,0,1)],8,9,11)],[(1,0,2),(0,2,1),(0,1,-3),(0,0,1)],[((0,1,8),[(0,1,1)],[(1,0,1)]),((0,3,10),[(1,1,1),(1,0,-1),(0,0,1)],[(1,0,1)])]⟩
  exs := []
  sols := [((214870,504337),[(1,0,0),(0,1,0),(0,0,1),(0,1,214870),(1,504337,0),(1,0,1),(1,1,1),(524352,20016,309483),(214870,504337,429739),(20016,20016,20017),(359603,214869,504336),(214869,355141,504336)]),((396286,490425),[(1,0,0),(0,1,0),(0,0,1),(0,1,396286),(1,490425,0),(1,0,1),(1,1,1),(524352,33928,128067),(396286,490425,268218),(33928,33928,33929),(443355,396285,490424),(396285,46011,490424)]),((175374,53949),[(1,0,0),(0,1,0),(0,0,1),(0,1,175374),(1,53949,0),(1,0,1),(1,1,1),(524352,470404,348979),(175374,53949,350747),(470404,470404,470405),(114661,175373,53948),(175373,123192,53948)])]
def HL7 : List HD := []
def Gs7_0 : List Pg := [G0, G2, G7, G9]
def C7_0_0 : XC := ⟨⟨524353,[262184,436961,142266,137409,393264,164759,391905],[[0,119171,437264,388162,397237,486366,233653],[405182,0,46141,303321,429015,273696,332946],[87089,478212,0,69741,460864,104437,483764],[136191,221032,454612,0,273644,33225,408839],[127116,95338,63489,250709,0,67079,158965],[37987,250657,419916,491128,457274,0,108716],[290700,191407,40589,115514,365388,415637,0]],4,7,[[1,4],[2,5],[3,8],[7,11],[6],[9],[10]],[0,524351,18,197187,40032,18,16,287132,434392,320274,258662,502471]⟩,(0,524351,18),(0,524338,3),264,[0,0,1,2,0,1,4,3,2,5,6,3],0⟩
def W7_0_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(0,1,214870),(1,504337,0),(1,0,1),(1,1,1),(524352,20016,309483),(214870,504337,429739),(20016,20016,20017),(359603,214869,504336),(214869,355141,504336)]
def C7_0_1 : XC := ⟨⟨524353,[262184,436961,420320,502668,393264,8645,269234],[[0,119171,215022,123749,397237,306295,474744],[405182,0,443184,52717,429015,123241,506546],[309331,81169,0,153451,449642,465211,366328],[400604,471636,370902,0,207687,385753,33166],[127116,95338,74711,316666,0,1122,147743],[218058,401112,59142,138600,523231,0,269856],[49609,17807,158025,491187,376610,254497,0]],4,7,[[1,4],[2,5],[3,8],[7,11],[6],[9],[10]],[0,524351,18,316557,67856,18,16,139938,176603,18513,169767,345962]⟩,(0,524351,18),(0,524338,3),264,[0,0,1,2,0,1,4,3,2,5,6,3],0⟩
def W7_0_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(0,1,396286),(1,490425,0),(1,0,1),(1,1,1),(524352,33928,128067),(396286,490425,268218),(33928,33928,33929),(443355,396285,490424),(396285,46011,490424)]
def C7_0_2 : XC := ⟨⟨524353,[262184,436961,191222,459499,393264,75836,256766],[[0,119171,507646,91889,397237,399050,312502],[405182,0,475961,296423,429015,192959,399887],[16707,48392,0,249520,281205,308247,524345],[432464,227930,274833,0,58915,91472,364388],[127116,95338,243148,465438,0,376703,503659],[125303,331394,216106,432881,147650,0,119961],[211851,124466,8,159965,20694,404392,0]],4,7,[[1,4],[2,5],[3,8],[7,11],[6],[9],[10]],[0,524351,18,10612,416455,18,16,97284,437665,185540,95965,200327]⟩,(0,524351,18),(0,524338,3),264,[0,0,1,2,0,1,4,3,2,5,6,3],0⟩
def W7_0_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(0,1,175374),(1,53949,0),(1,0,1),(1,1,1),(524352,470404,348979),(175374,53949,350747),(470404,470404,470405),(114661,175373,53948),(175373,123192,53948)]
def Gs7_3 : List Pg := [G1, G3, G5, G6, G8]
def C7_3_0 : XC := ⟨⟨524353,[142266,2,261754,448303,80214,434752],[[0,306896,115988,125175,13495,330161],[217457,0,425535,84894,517391,53048],[408365,98818,0,29966,485467,17710],[399178,439459,494387,0,24962,44499],[510858,6962,38886,499391,0,347259],[194192,471305,506643,479854,177094,0]],5,6,[[0,8],[1,2],[4,11],[5,10],[6,7],[9]],[327166,335127,524349,0,473063,327162,137936,386417,249122,208427,402782,220344]⟩,(327166,335127,524349),(404111,145901,524345),476531,[0,1,1,0,2,3,4,4,0,5,3,2],3⟩
def W7_3_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(0,1,214870),(1,504337,0),(1,0,1),(1,1,1),(524352,20016,309483),(214870,504337,429739),(20016,20016,20017),(359603,214869,504336),(214869,355141,504336)]
def C7_3_1 : XC := ⟨⟨524353,[420320,2,510837,164329,485035,523064],[[0,318402,102499,368289,515262,67116],[205951,0,248833,79141,163987,96260],[421854,275520,0,152646,29772,150826],[156064,445212,371707,0,298202,499984],[9091,360366,494581,226151,0,308374],[457237,428093,373527,24369,215979,0]],5,6,[[0,8],[1,2],[4,11],[5,10],[6,7],[9]],[207796,12085,524349,0,231962,207792,219877,304476,153124,16721,470531,309799]⟩,(207796,12085,524349),(384216,24170,524345),125504,[0,1,1,0,2,3,4,4,0,5,3,2],3⟩
def W7_3_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(0,1,396286),(1,490425,0),(1,0,1),(1,1,1),(524352,33928,128067),(396286,490425,268218),(33928,33928,33929),(443355,396285,490424),(396285,46011,490424)]
def C7_3_2 : XC := ⟨⟨524353,[191222,2,134939,174554,156933,228605],[[0,521822,217062,99315,423073,211646],[2531,0,389714,501784,445749,129013],[307291,134639,0,32667,455048,485754],[425038,22569,491686,0,436450,518057],[101280,78604,69305,87903,0,482264],[312707,395340,38599,6296,42089,0]],5,6,[[0,8],[1,2],[4,11],[5,10],[6,7],[9]],[513741,177143,524349,0,343670,513737,166527,357826,384262,299175,306490,256384]⟩,(513741,177143,524349),(522599,354286,524345),446473,[0,1,1,0,2,3,4,4,0,5,3,2],3⟩
def W7_3_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(0,1,175374),(1,53949,0),(1,0,1),(1,1,1),(524352,470404,348979),(175374,53949,350747),(470404,470404,470405),(114661,175373,53948),(175373,123192,53948)]
def Gs7_6 : List Pg := [G1, G3, G5, G6, G8]
def C7_6_0 : XC := ⟨⟨524353,[262173,112361,80214,444691,453001,393264],[[0,71503,501429,191584,234042,381348],[452850,0,403292,445988,406723,476682],[22924,121061,0,303052,131730,47876],[332769,78365,221301,0,478480,283420],[290311,117630,392623,45873,0,148185],[143005,47671,476477,240933,376168,0]],5,6,[[1,5],[2,9],[3,7],[4,8],[10,11],[0]],[524337,2,14,386417,484305,524351,0,177986,440982,14,163735,138258]⟩,(524337,2,14),(12,524346,524348),88,[5,0,1,2,3,0,0,2,3,1,4,4],6⟩
def W7_6_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(0,1,214870),(1,504337,0),(1,0,1),(1,1,1),(524352,20016,309483),(214870,504337,429739),(20016,20016,20017),(359603,214869,504336),(214869,355141,504336)]
def C7_6_1 : XC := ⟨⟨524353,[262173,112361,485035,137976,209430,393264],[[0,71503,359056,49211,107529,381348],[452850,0,94566,193201,486567,476682],[165297,429787,0,9402,378041,14210],[475142,331152,514951,0,449935,193383],[416824,37786,146312,74418,0,328259],[143005,47671,510143,330970,196094,0]],5,6,[[1,5],[2,9],[3,7],[4,8],[10,11],[0]],[524337,2,14,304476,456481,524351,0,287751,492738,14,40473,93045]⟩,(524337,2,14),(12,524346,524348),88,[5,0,1,2,3,0,0,2,3,1,4,4],6⟩
def W7_6_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(0,1,396286),(1,490425,0),(1,0,1),(1,1,1),(524352,33928,128067),(396286,490425,268218),(33928,33928,33929),(443355,396285,490424),(396285,46011,490424)]
def C7_6_2 : XC := ⟨⟨524353,[262173,112361,156933,156585,401696,393264],[[0,71503,188222,402730,182783,381348],[452850,0,348255,195008,477176,476682],[336131,176098,0,164237,181424,33252],[121623,329345,360116,0,430132,47546],[341570,47177,342929,94221,0,95580],[143005,47671,491101,476807,428773,0]],5,6,[[1,5],[2,9],[3,7],[4,8],[10,11],[0]],[524337,2,14,357826,107882,524351,0,58647,114960,14,320148,293100]⟩,(524337,2,14),(12,524346,524348),88,[5,0,1,2,3,0,0,2,3,1,4,4],6⟩
def W7_6_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(0,1,175374),(1,53949,0),(1,0,1),(1,1,1),(524352,470404,348979),(175374,53949,350747),(470404,470404,470405),(114661,175373,53948),(175373,123192,53948)]
def Gs7_9 : List Pg := [G0, G2, G7, G9]
def C7_9_0 : XC := ⟨⟨524353,[112361,251411,50132,111884,164759,3978,434752],[[0,183582,263689,512261,462499,363094,332749],[340771,0,79500,49678,84893,114715,329462],[260664,444853,0,75394,267078,273492,274573],[12092,474675,448959,0,377911,430932,281147],[61854,439460,257275,146442,0,452696,377777],[161259,409638,250861,93421,71657,0,48620],[191604,194891,249780,243206,146576,475733,0]],4,7,[[2,6],[4,5],[7,10],[8,11],[0],[1],[3]],[204079,40036,280224,315926,54887,484303,524339,193576,508763,0,268015,11681]⟩,(204079,40036,280224),(240189,384249,424273),188217,[4,5,0,6,1,1,0,2,3,0,2,3],9⟩
def W7_9_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(0,1,214870),(1,504337,0),(1,0,1),(1,1,1),(524352,20016,309483),(214870,504337,429739),(20016,20016,20017),(359603,214869,504336),(214869,355141,504336)]
def C7_9_1 : XC := ⟨⟨524353,[112361,72113,355800,357879,8645,426495,523064],[[0,62235,425485,266717,219805,322645,6307],[462118,0,162141,254580,26677,458591,402805],[98868,362212,0,75412,271699,444530,204642],[257636,269773,448941,0,102886,103249,460352],[304548,497676,252654,421467,0,200760,345258],[201708,65762,79823,421104,323593,0,219870],[518046,121548,319711,64001,179095,304483,0]],4,7,[[2,6],[4,5],[7,10],[8,11],[0],[1],[3]],[505840,67860,474992,507632,61430,456479,524339,23151,264600,0,308776,93203]⟩,(505840,67860,474992),(407133,286865,354713),363767,[4,5,0,6,1,1,0,2,3,0,2,3],9⟩
def W7_9_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(0,1,396286),(1,490425,0),(1,0,1),(1,1,1),(524352,33928,128067),(396286,490425,268218),(33928,33928,33929),(443355,396285,490424),(396285,46011,490424)]
def C7_9_2 : XC := ⟨⟨524353,[112361,104313,140175,77,75836,93875,228605],[[0,78249,404133,336012,251833,327983,86278],[446104,0,5600,26606,134085,113079,342522],[120220,518753,0,132445,130422,140624,254219],[188341,497747,391908,0,119739,337354,266084],[272520,390268,393931,404614,0,515342,418960],[196370,411274,383729,186999,9011,0,355496],[438075,181831,270134,258269,105393,168857,0]],4,7,[[2,6],[4,5],[7,10],[8,11],[0],[1],[3]],[338813,416459,293420,225178,408060,107880,524339,307574,275426,0,209668,419340]⟩,(338813,416459,293420),(401315,377651,269745),495886,[4,5,0,6,1,1,0,2,3,0,2,3],9⟩
def W7_9_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(0,1,175374),(1,53949,0),(1,0,1),(1,1,1),(524352,470404,348979),(175374,53949,350747),(470404,470404,470405),(114661,175373,53948),(175373,123192,53948)]
def rp7 : List ℕ := [0,3,6,9]
def Ls7 : List (List ℕ) := [[0,1,2,3,4,5,6,7,8,9,10,11],[2,0,1,4,5,3,8,6,7,10,11,9],[1,2,0,5,3,4,7,8,6,11,9,10]]
def Y8 : YC where
  p := 524389
  T := [(0,1,3),(0,2,4),(0,5,7),(0,8,11),(1,2,5),(1,4,8),(1,6,10),(2,3,6),(2,7,9),(3,4,7),(3,5,8),(3,10,11),(4,5,6),(4,9,11),(5,9,10),(6,7,11),(6,8,9),(7,8,10)]
  fr := (0,1,2,6)
  W := [([(0,0,1)],[],[]),([],[(0,0,1)],[]),([],[],[(0,0,1)]),([(0,0,-1)],[(0,0,-1)],[]),([(0,0,1)],[],[(0,1,1)]),([],[(0,0,-1)],[(0,1,1),(0,0,-1)]),([(0,0,1)],[(0,0,1)],[(0,0,1)]),([(0,0,1)],[(0,1,1)],[(0,2,-1),(0,1,1)]),([(0,1,1),(0,0,-1)],[(0,0,-1)],[(0,2,1),(0,1,-1)]),([(0,1,-1)],[(0,2,-1)],[(0,3,1),(0,2,-3),(0,1,2),(0,0,-1)]),([(0,1,-1)],[(0,1,-2),(0,0,1)],[(0,1,-1)]),([(0,2,-1),(0,1,2),(0,0,-2)],[(0,0,-1)],[(0,2,1),(0,1,-1)])]
  S0 := [(3,0,1,2,6,[(0,0,1)])]
  ps := none
  S1 := []
  pt := (4,0,2,1)
  S2 := [(5,1,2,4,6,[(0,0,1)]),(7,0,5,3,4,[(0,0,1)]),(8,1,4,3,5,[(0,0,1)]),(9,2,7,6,8,[(0,0,1)]),(10,1,6,5,9,[(0,1,1),(0,0,-1)]),(11,0,8,3,10,[(0,1,1)])]
  main := ⟨[([(0,0,1)],6,7,11)],[(0,3,1),(0,1,-1),(0,0,1)],[((0,1,5),[(0,1,1),(0,0,-1)],[(0,0,1)])]⟩
  dg := 2
  lc := 1
  c4 := 0
  c3 := 1
  c2 := -1
  c1 := 0
  c0 := 0
  a := 1
  g := []
  rel := ⟨[],[],[]⟩
  exs := []
  sols := [((0,403900),[(1,0,0),(0,1,0),(0,0,1),(524388,524388,0),(1,0,403900),(0,524388,403899),(1,1,1),(1,403900,514244),(403899,524388,10145),(120489,110344,493952),(120489,240979,120489),(393753,524388,10145)]),((0,355379),[(1,0,0),(0,1,0),(0,0,1),(524388,524388,0),(1,0,355379),(0,524388,355378),(1,1,1),(1,355379,492887),(355378,524388,31502),(169010,137508,429881),(169010,338021,169010),(323875,524388,31502)]),((0,289499),[(1,0,0),(0,1,0),(0,0,1),(524388,524388,0),(1,0,289499),(0,524388,289498),(1,1,1),(1,289499,41645),(289498,524388,482744),(234890,276535,124933),(234890,469781,234890),(331142,524388,482744)])]
def HL8 : List HD := []
def Gs8_0 : List Pg := [G0, G2, G7, G9]
def C8_0_0 : XC := ⟨⟨524389,[262202,436991,12213,364171,393291,322151,188499],[[0,500553,123627,514618,444936,105037,522717],[23836,0,209664,155466,333701,387899,145080],[400762,314725,0,320501,186453,234464,106192],[9771,368923,203888,0,297688,491805,326770],[79453,190688,337936,226701,0,225331,491237],[419352,136490,289925,32584,299058,0,23451],[1672,379309,418197,197619,33152,500938,0]],4,7,[[1,3],[2,4],[5,7],[8,11],[6],[9],[10]],[0,524387,18,2,453143,453127,16,58368,182612,280224,113677,182612]⟩,(0,524387,18),(0,524374,3),264,[0,0,1,0,1,2,4,2,3,5,6,3],0⟩
def W8_0_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(524388,524388,0),(1,0,403900),(0,524388,403899),(1,1,1),(1,403900,514244),(403899,524388,10145),(120489,110344,493952),(120489,240979,120489),(393753,524388,10145)]
def C8_0_1 : XC := ⟨⟨524389,[262202,436991,209080,36323,393291,470996,372002],[[0,500553,225769,76892,444936,474764,13807],[23836,0,412310,157841,333701,63781,57862],[298620,112079,0,265623,244575,79082,211578],[447497,366548,258766,0,355810,167079,59297],[79453,190688,279814,168579,0,411629,211268],[49625,460608,445307,357310,112760,0,165468],[510582,466527,312811,465092,313121,358921,0]],4,7,[[1,3],[2,4],[5,7],[8,11],[6],[9],[10]],[0,524387,18,2,104154,104138,16,295373,42649,121396,268582,42649]⟩,(0,524387,18),(0,524374,3),264,[0,0,1,0,1,2,4,2,3,5,6,3],0⟩
def W8_0_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(524388,524388,0),(1,0,355379),(0,524388,355378),(1,1,1),(1,355379,492887),(355378,524388,31502),(169010,137508,429881),(169010,338021,169010),(323875,524388,31502)]
def C8_0_2 : XC := ⟨⟨524389,[262202,436991,56818,322745,393291,494621,164385],[[0,500553,516640,218909,444936,65356,162661],[23836,0,379129,187249,333701,1192,364350],[7749,145260,0,375256,156921,512767,39],[305480,337140,149133,0,268156,111809,448191],[79453,190688,367468,256233,0,237023,473397],[459033,523197,11622,412580,287366,0,136836],[361728,160039,524350,76198,50992,387553,0]],4,7,[[1,3],[2,4],[5,7],[8,11],[6],[9],[10]],[0,524387,18,2,491481,491465,16,170612,299170,122557,142124,299170]⟩,(0,524387,18),(0,524374,3),264,[0,0,1,0,1,2,4,2,3,5,6,3],0⟩
def W8_0_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(524388,524388,0),(1,0,289499),(0,524388,289498),(1,1,1),(1,289499,41645),(289498,524388,482744),(234890,276535,124933),(234890,469781,234890),(331142,524388,482744)]
def Gs8_3 : List Pg := [G1, G3, G5, G6, G8]
def C8_3_0 : XC := ⟨⟨524389,[262202,37456,288181,8583,182392,374980],[[0,362305,312627,329505,36131,384613],[162084,0,378907,293097,42241,509920],[211762,145482,0,54643,198545,41426],[194884,231292,469746,0,506154,171069],[488258,482148,325844,18235,0,115174],[139776,14469,482963,353320,409215,0]],5,6,[[0,1],[2,6],[4,7],[5,8],[10,11],[9]],[524387,2,524375,0,113677,113691,524375,425439,98948,405828,127301,119240]⟩,(524387,2,524375),(524374,15,5),524169,[0,0,1,0,2,3,1,2,3,5,4,4],3⟩
def W8_3_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(524388,524388,0),(1,0,403900),(0,524388,403899),(1,1,1),(1,403900,514244),(403899,524388,10145),(120489,110344,493952),(120489,240979,120489),(393753,524388,10145)]
def C8_3_1 : XC := ⟨⟨524389,[262202,37456,353702,29317,34070,172997],[[0,362305,226324,137442,474217,63511],[162084,0,440557,354747,70156,108831],[298065,83832,0,51785,457710,211430],[386947,169642,472604,0,255299,87195],[50172,454233,66679,269090,0,508985],[460878,415558,312959,437194,15404,0]],5,6,[[0,1],[2,6],[4,7],[5,8],[10,11],[9]],[524387,2,524375,0,268582,268596,524375,103006,421381,211330,69438,484387]⟩,(524387,2,524375),(524374,15,5),524169,[0,0,1,0,2,3,1,2,3,5,4,4],3⟩
def W8_3_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(524388,524388,0),(1,0,355379),(0,524388,355378),(1,1,1),(1,355379,492887),(355378,524388,31502),(169010,137508,429881),(169010,338021,169010),(323875,524388,31502)]
def C8_3_2 : XC := ⟨⟨524389,[262202,37456,268086,323233,321503,26969],[[0,362305,300071,66976,23575,274579],[162084,0,191177,105367,288045,134460],[224318,333212,0,322619,297177,395478],[457413,419022,201770,0,163379,94513],[500814,236344,227212,361010,0,357884],[249810,389929,128911,429876,166505,0]],5,6,[[0,1],[2,6],[4,7],[5,8],[10,11],[9]],[524387,2,524375,0,142124,142138,524375,520355,4032,431784,327656,445133]⟩,(524387,2,524375),(524374,15,5),524169,[0,0,1,0,2,3,1,2,3,5,4,4],3⟩
def W8_3_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(524388,524388,0),(1,0,289499),(0,524388,289498),(1,1,1),(1,289499,41645),(289498,524388,482744),(234890,276535,124933),(234890,469781,234890),(331142,524388,482744)]
def Gs8_6 : List Pg := [G1, G3, G5, G6, G8]
def C8_6_0 : XC := ⟨⟨524389,[262191,37456,428509,338959,166454,393291],[[0,405210,323210,320359,362554,238359],[119179,0,184517,221930,287268,429043],[201179,339872,0,96381,92097,511688],[204030,302459,428008,0,299422,173873],[161835,237121,432292,224967,0,507578],[286030,95346,12701,350516,16811,0]],5,6,[[1,10],[2,3],[4,5],[7,11],[8,9],[0]],[524373,2,14,14,410694,410694,0,141365,496701,488691,240980,134648]⟩,(524373,2,14),(12,524382,524384),88,[5,0,1,1,2,2,0,3,4,4,0,3],6⟩
def W8_6_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(524388,524388,0),(1,0,403900),(0,524388,403899),(1,1,1),(1,403900,514244),(403899,524388,10145),(120489,110344,493952),(120489,240979,120489),(393753,524388,10145)]
def C8_6_1 : XC := ⟨⟨524389,[262191,37456,388033,138781,108013,393291],[[0,405210,105247,13933,316117,238359],[119179,0,338642,44073,263536,429043],[419142,185747,0,370263,210544,161665],[510456,480316,154126,0,230920,32721],[208272,260853,313845,293469,0,366426],[286030,95346,362724,491668,157963,0]],5,6,[[1,10],[2,3],[4,5],[7,11],[8,9],[0]],[524373,2,14,14,255789,255789,0,269714,523257,442856,338022,502916]⟩,(524373,2,14),(12,524382,524384),88,[5,0,1,1,2,2,0,3,4,4,0,3],6⟩
def W8_6_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(524388,524388,0),(1,0,355379),(0,524388,355378),(1,1,1),(1,355379,492887),(355378,524388,31502),(169010,137508,429881),(169010,338021,169010),(323875,524388,31502)]
def C8_6_2 : XC := ⟨⟨524389,[262191,37456,457053,82079,367109,393291],[[0,405210,453471,190098,393944,238359],[119179,0,239581,186873,307275,429043],[70918,284808,0,248414,245596,423092],[334291,337516,275975,0,494605,31757],[130445,217114,278793,29784,0,365462],[286030,95346,101297,492632,158927,0]],5,6,[[1,10],[2,3],[4,5],[7,11],[8,9],[0]],[524373,2,14,14,382247,382247,0,113234,28890,117059,469782,411364]⟩,(524373,2,14),(12,524382,524384),88,[5,0,1,1,2,2,0,3,4,4,0,3],6⟩
def W8_6_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(524388,524388,0),(1,0,289499),(0,524388,289498),(1,1,1),(1,289499,41645),(289498,524388,482744),(234890,276535,124933),(234890,469781,234890),(331142,524388,482744)]
def Gs8_9 : List Pg := [G0, G2, G7, G9]
def C8_9_0 : XC := ⟨⟨524389,[355051,168228,443316,166454,322151,203297,374980],[[0,244274,79349,259788,6519,332618,63835],[280115,0,58993,446647,226663,256460,470302],[445040,465396,0,240663,220307,338309,47738],[264601,77742,283726,0,471390,414467,282921],[517870,297726,304082,52999,0,197461,480029],[191771,267929,186080,109922,326928,0,50923],[460554,54087,476651,241468,44360,473466,0]],4,7,[[2,7],[4,11],[5,10],[6,8],[0],[1],[3]],[244165,161663,154259,118561,175230,139532,35698,403973,374333,0,523209,289879]⟩,(244165,161663,154259),(173304,46725,3104),32693,[4,5,0,6,1,2,3,0,3,0,2,1],9⟩
def W8_9_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(524388,524388,0),(1,0,403900),(0,524388,403899),(1,1,1),(1,403900,514244),(403899,524388,10145),(120489,110344,493952),(120489,240979,120489),(393753,524388,10145)]
def C8_9_1 : XC := ⟨⟨524389,[468681,110352,18638,108013,470996,106130,172997],[[0,243377,249174,512852,56856,180781,504088],[281012,0,111763,233834,500047,50551,464295],[275215,412626,0,472264,334853,57748,105704],[11537,290555,52125,0,154702,187978,194919],[467533,24342,189536,369687,0,281387,463982],[343608,473838,466641,336411,243002,0,42858],[20301,60094,418685,329470,60407,481531,0]],4,7,[[2,7],[4,11],[5,10],[6,8],[0],[1],[3]],[402993,332726,394592,313059,104537,23004,81533,488987,2944,0,448981,496544]⟩,(402993,332726,394592),(248588,379509,455744),177611,[4,5,0,6,1,2,3,0,3,0,2,1],9⟩
def W8_9_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(524388,524388,0),(1,0,355379),(0,524388,355378),(1,1,1),(1,355379,492887),(355378,524388,31502),(169010,137508,429881),(169010,338021,169010),(323875,524388,31502)]
def C8_9_2 : XC := ⟨⟨524389,[207467,248144,124746,367109,494621,252411,26969],[[0,249477,361857,391155,117139,111484,220179],[274912,0,57433,293947,84376,339925,228934],[162532,466956,0,108585,328550,217601,411887],[133234,230442,415804,0,132697,513549,77314],[407250,440013,195839,391692,0,411676,171429],[412905,184464,306788,10840,112713,0,82591],[304210,295455,112502,447075,352960,441798,0]],4,7,[[2,7],[4,11],[5,10],[6,8],[0],[1],[3]],[401832,29952,499935,92605,244786,361845,407330,155984,146794,0,76724,261223]⟩,(401832,29952,499935),(102503,98059,65557),315757,[4,5,0,6,1,2,3,0,3,0,2,1],9⟩
def W8_9_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(524388,524388,0),(1,0,289499),(0,524388,289498),(1,1,1),(1,289499,41645),(289498,524388,482744),(234890,276535,124933),(234890,469781,234890),(331142,524388,482744)]
def rp8 : List ℕ := [0,3,6,9]
def Ls8 : List (List ℕ) := [[0,1,2,3,4,5,6,7,8,9,10,11],[2,0,1,4,5,3,8,6,7,10,11,9],[1,2,0,5,3,4,7,8,6,11,9,10]]
def Y9 : YC where
  p := 524309
  T := [(0,1,3),(0,2,4),(0,5,7),(0,8,11),(1,2,5),(1,4,8),(1,6,10),(2,3,6),(2,7,9),(3,4,11),(3,5,10),(3,7,8),(4,5,9),(4,6,7),(5,6,8),(6,9,11),(7,10,11),(8,9,10)]
  fr := (0,1,2,6)
  W := [([(0,0,1)],[],[]),([],[(0,0,1)],[]),([],[],[(0,0,1)]),([(0,0,-1)],[(0,0,-1)],[]),([(0,0,1)],[],[(1,0,1)]),([],[(0,0,1)],[(0,1,1)]),([(0,0,1)],[(0,0,1)],[(0,0,1)]),([(1,0,-1),(0,1,-1),(0,0,1)],[(1,0,-1)],[(1,1,-1)]),([(0,1,-1)],[(0,0,-1)],[(1,1,-1)]),([(1,0,-1),(0,1,-1),(0,0,1)],[(1,0,-1)],[(2,0,-1),(1,1,-2),(1,0,1)]),([(0,1,1)],[(0,1,1),(0,0,1)],[(0,1,1)]),([(0,1,1),(0,0,1)],[(0,0,1)],[(1,1,1)])]
  S0 := [(3,0,1,2,6,[(0,0,1)])]
  ps := some (4,0,2,1)
  S1 := []
  pt := (5,1,2,0)
  S2 := [(7,0,5,4,6,[(0,0,1)]),(8,1,4,3,7,[(1,0,1)]),(9,2,7,4,5,[(0,0,1)]),(10,1,6,3,5,[(0,0,1)]),(11,0,8,3,4,[(1,0,1)])]
  main := ⟨[([(1,1,1),(1,0,-1),(0,2,1),(0,1,-2),(0,0,1)],5,6,8),([(0,0,1)],8,9,10)],[(0,2,1),(0,1,-3),(0,0,1)],[((0,1,5),[(0,1,1)],[(0,0,1)]),((2,5,7),[(1,0,1),(0,1,1),(0,0,-1)],[(0,0,1)])]⟩
  dg := 3
  lc := 1
  c4 := 3
  c3 := -1
  c2 := 0
  c1 := 0
  c0 := 0
  a := 1
  g := [(0,1,-1),(0,0,2)]
  rel := ⟨[([(0,0,1)],5,6,8)],[(1,0,1),(0,1,1),(0,0,-2)],[((0,1,5),[(0,1,1)],[(0,0,1)])]⟩
  exs := []
  sols := [((212278,312033),[(1,0,0),(0,1,0),(0,0,1),(524308,524308,0),(1,0,212278),(0,1,312033),(1,1,1),(524308,312031,312032),(212276,524308,312032),(524308,312031,99754),(312033,312034,312033),(312034,1,212277)]),((312032,212279),[(1,0,0),(0,1,0),(0,0,1),(524308,524308,0),(1,0,312032),(0,1,212279),(1,1,1),(524308,212277,212278),(312030,524308,212278),(524308,212277,424555),(212279,212280,212279),(212280,1,312031)])]
def HL9 : List HD := [⟨2,3,1,[0,12,1,2,8,5,4,6,7,9,11,10],[([(0,0,-1)],0,3,6)],(0,2,4,3),1,[[],[],[],[],[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[],[],[],[],[]]⟩]
def Gs9_0 : List Pg := [G0, G2, G7, G9]
def C9_0_0 : XC := ⟨⟨524309,[262162,87385,7420,301134,393231,144916,163409],[[0,119161,400420,297147,222434,405791,503693],[405148,0,189024,120794,428979,212855,52104],[123889,335285,0,496681,285285,72372,275406],[227162,403515,27628,0,78740,503282,127395],[301875,95330,239024,445569,0,269400,46962],[118518,311454,451937,21027,254909,0,70284],[20616,472205,248903,396914,477347,454025,0]],4,7,[[1,3],[2,4],[5,7],[8,11],[6],[9],[10]],[0,524307,18,2,150841,373502,16,273733,373488,122892,273745,150821]⟩,(0,524307,18),(0,524294,3),264,[0,0,1,0,1,2,4,2,3,5,6,3],0⟩
def W9_0_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(524308,524308,0),(1,0,212278),(0,1,312033),(1,1,1),(524308,312031,312032),(212276,524308,312032),(524308,312031,99754),(312033,312034,312033),(312034,1,212277)]
def C9_0_1 : XC := ⟨⟨524309,[262162,87385,516886,267482,393231,29369,322530],[[0,119161,147721,44448,222434,460113,250994],[405148,0,168456,141362,428979,192287,257714],[376588,355853,0,345393,366128,324843,407783],[479861,382947,178916,0,159583,271265,67234],[301875,95330,158181,364726,0,350243,127805],[64196,332022,199466,253044,174066,0,259394],[273315,266595,116526,457075,396504,264915,0]],4,7,[[1,3],[2,4],[5,7],[8,11],[6],[9],[10]],[0,524307,18,2,373486,150857,16,250596,150843,401419,250608,373466]⟩,(0,524307,18),(0,524294,3),264,[0,0,1,0,1,2,4,2,3,5,6,3],0⟩
def W9_0_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(524308,524308,0),(1,0,312032),(0,1,212279),(1,1,1),(524308,212277,212278),(312030,524308,212278),(524308,212277,424555),(212279,212280,212279),(212280,1,312031)]
def Gs9_3 : List Pg := [G1, G3, G5, G6, G8]
def C9_3_0 : XC := ⟨⟨524309,[262162,486858,137699,112671,174768,106272],[[0,76263,196331,308912,514776,170820],[448046,0,322581,341645,457578,68266],[327978,201728,0,485365,118443,422240],[215397,182664,38944,0,386800,141012],[9533,66731,405866,137509,0,251905],[353489,456043,102069,383297,272404,0]],5,6,[[0,1],[2,6],[4,11],[5,10],[7,8],[9]],[524307,2,524295,0,173960,350321,524295,450088,450088,276126,350321,74219]⟩,(524307,2,524295),(524294,15,5),524089,[0,0,1,0,2,3,1,4,4,5,3,2],3⟩
def W9_3_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(524308,524308,0),(1,0,212278),(0,1,312033),(1,1,1),(524308,312031,312032),(212276,524308,312032),(524308,312031,99754),(312033,312034,312033),(312034,1,212277)]
def C9_3_1 : XC := ⟨⟨524309,[262162,486858,92483,465871,174768,338519],[[0,76263,394708,110535,514776,420219],[448046,0,39670,58734,457578,351177],[129601,484639,0,24645,443998,202164],[413774,465575,499664,0,61245,297499],[9533,66731,80311,463064,0,53151],[104090,173132,322145,226810,471158,0]],5,6,[[0,1],[2,6],[4,11],[5,10],[7,8],[9]],[524307,2,524295,0,350331,173950,524295,74209,74209,248185,173950,450098]⟩,(524307,2,524295),(524294,15,5),524089,[0,0,1,0,2,3,1,4,4,5,3,2],3⟩
def W9_3_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(524308,524308,0),(1,0,312032),(0,1,212279),(1,1,1),(524308,212277,212278),(312030,524308,212278),(524308,212277,424555),(212279,212280,212279),(212280,1,312031)]
def Gs9_6 : List Pg := [G1, G3, G5, G6, G8]
def C9_6_0 : XC := ⟨⟨524309,[262151,486858,120299,85608,227200,393231],[[0,71497,61848,390965,488561,381316],[452812,0,425134,448964,500472,476642],[462461,99175,0,420750,379039,140886],[133344,75345,103559,0,73774,45560],[35748,23837,145270,450535,0,47659],[142993,47667,383423,478749,476650,0]],5,6,[[1,10],[2,3],[4,7],[5,8],[9,11],[0]],[524293,2,14,14,350331,173992,0,273745,447721,447707,2,76572]⟩,(524293,2,14),(12,524302,524304),88,[5,0,1,1,2,3,0,2,3,4,0,4],6⟩
def W9_6_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(524308,524308,0),(1,0,212278),(0,1,312033),(1,1,1),(524308,312031,312032),(212276,524308,312032),(524308,312031,99754),(312033,312034,312033),(312034,1,212277)]
def C9_6_1 : XC := ⟨⟨524309,[262151,486858,416798,423930,227200,393231],[[0,71497,295636,157177,488561,381316],[452812,0,504320,3841,500472,476642],[228673,19989,0,389556,26130,383415],[367132,520468,134753,0,426683,288089],[35748,23837,498179,97626,0,47659],[142993,47667,140894,236220,476650,0]],5,6,[[1,10],[2,3],[4,7],[5,8],[9,11],[0]],[524293,2,14,14,173960,350363,0,250608,76646,76632,2,447647]⟩,(524293,2,14),(12,524302,524304),88,[5,0,1,1,2,3,0,2,3,4,0,4],6⟩
def W9_6_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(524308,524308,0),(1,0,312032),(0,1,212279),(1,1,1),(524308,212277,212278),(312030,524308,212278),(524308,212277,424555),(212279,212280,212279),(212280,1,312031)]
def Gs9_9 : List Pg := [G0, G2, G7, G9]
def C9_9_0 : XC := ⟨⟨524309,[116763,43130,227200,310805,144916,513075,106272],[[0,382631,418661,137704,103249,453116,454691],[141678,0,298432,511060,296605,199379,220055],[105648,225877,0,167888,408346,459037,509728],[386605,13249,356421,0,199927,194386,73617],[421060,227704,115963,324382,0,404737,260350],[71193,324930,65272,329923,119572,0,10972],[69618,304254,14581,450692,263959,513337,0]],4,7,[[2,7],[4,5],[6,11],[8,10],[0],[1],[3]],[401417,399018,324785,248183,51074,350313,76602,173966,248213,0,27883,153204]⟩,(401417,399018,324785),(186731,273738,125294),366912,[4,5,0,6,1,1,2,0,3,0,3,2],9⟩
def W9_9_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(524308,524308,0),(1,0,212278),(0,1,312033),(1,1,1),(524308,312031,312032),(212276,524308,312032),(524308,312031,99754),(312033,312034,312033),(312034,1,212277)]
def C9_9_1 : XC := ⟨⟨524309,[309793,99863,227200,213453,29369,480356,338519],[[0,207793,402400,162120,253466,311054,72698],[316516,0,118242,211593,421439,304944,217379],[121909,406067,0,331817,375824,368942,362060],[362189,312716,192492,0,75298,432940,127801],[270843,102870,148485,449011,0,437849,293167],[213255,219365,155367,91369,86460,0,224274],[451611,306930,162249,396508,231142,300035,0]],4,7,[[2,7],[4,5],[6,11],[8,10],[0],[1],[3]],[122890,125295,199492,276124,473227,173942,447677,350337,276154,0,496310,371045]⟩,(122890,125295,199492),(337563,250601,399017),156913,[4,5,0,6,1,1,2,0,3,0,3,2],9⟩
def W9_9_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(524308,524308,0),(1,0,312032),(0,1,212279),(1,1,1),(524308,212277,212278),(312030,524308,212278),(524308,212277,424555),(212279,212280,212279),(212280,1,312031)]
def rp9 : List ℕ := [0,3,6,9]
def Ls9 : List (List ℕ) := [[0,1,2,3,4,5,6,7,8,9,10,11],[2,0,1,4,5,3,8,6,7,10,11,9],[1,2,0,5,3,4,7,8,6,11,9,10]]
def Y10 : YC where
  p := 526739
  T := [(0,1,2),(0,3,4),(0,5,11),(0,6,9),(0,8,10),(1,3,10),(1,4,5),(1,6,7),(2,3,11),(2,4,9),(2,5,7),(2,6,10),(3,5,6),(3,7,8),(4,6,8),(4,7,11),(5,8,9),(7,9,10)]
  fr := (0,1,3,5)
  W := [([(0,0,1)],[],[]),([],[(0,0,1)],[]),([(0,0,1)],[(0,1,1)],[]),([],[],[(0,0,1)]),([(0,0,1)],[],[(0,0,1)]),([(0,0,1)],[(0,0,1)],[(0,0,1)]),([(0,2,-1),(0,1,1),(0,0,-1)],[(0,2,-1),(0,1,1),(0,0,-1)],[(0,2,-1)]),([(0,2,-1),(0,1,1),(0,0,-1)],[(0,1,-1)],[(0,2,-1)]),([(0,4,1),(0,3,-2),(0,2,3),(0,1,-2),(0,0,1)],[(0,3,1),(0,2,-1),(0,1,1)],[(0,4,1),(0,3,-2),(0,2,4),(0,1,-3),(0,0,1)]),([(0,3,-1),(0,2,-1),(0,1,1),(0,0,-1)],[(0,3,-1),(0,2,1),(0,1,-1)],[(0,3,-1)]),([],[(0,3,1),(0,2,-1),(0,1,1)],[(0,4,1),(0,3,-2),(0,2,4),(0,1,-3),(0,0,1)]),([(0,0,1)],[(0,1,1)],[(0,1,1)])]
  S0 := [(4,0,3,1,5,[(0,0,1)])]
  ps := none
  S1 := []
  pt := (2,0,1,3)
  S2 := [(11,0,5,2,3,[(0,0,1)]),(7,2,5,4,11,[(0,0,1)]),(6,1,7,3,5,[(0,0,1)]),(8,3,7,4,6,[(0,0,1)]),(9,0,6,2,4,[(0,0,1)]),(10,0,8,1,3,[(0,0,1)])]
  main := ⟨[([(0,0,1)],2,6,10)],[(0,5,1),(0,4,-3),(0,3,7),(0,2,-7),(0,1,4),(0,0,-1)],[((0,3,6),[(0,2,1),(0,1,-1),(0,0,1)],[(0,0,1)])]⟩
  dg := 0
  lc := 1
  c4 := 3
  c3 := -7
  c2 := 7
  c1 := -4
  c0 := 1
  a := 1
  g := []
  rel := ⟨[],[],[]⟩
  exs := []
  sols := [((0,404934),[(1,0,0),(0,1,0),(1,404934,0),(0,0,1),(1,0,1),(1,1,1),(77582,77582,199388),(77582,121805,199388),(446910,177850,369327),(504054,348889,426472),(0,177850,369327),(1,404934,404934)]),((0,355073),[(1,0,0),(0,1,0),(1,355073,0),(0,0,1),(1,0,1),(1,1,1),(79610,79610,251277),(79610,171666,251277),(28452,86905,475580),(72316,439834,519445),(0,86905,475580),(1,355073,355073)]),((0,141329),[(1,0,0),(0,1,0),(1,141329,0),(0,0,1),(1,0,1),(1,1,1),(197967,197967,56639),(197967,385410,56639),(498011,317320,300043),(78615,209419,407387),(0,317320,300043),(1,141329,141329)]),((0,93626),[(1,0,0),(0,1,0),(1,93626,0),(0,0,1),(1,0,1),(1,1,1),(256187,256187,162562),(256187,433113,162562),(99569,349781,370120),(162594,176958,433146),(0,349781,370120),(1,93626,93626)]),((0,58519),[(1,0,0),(0,1,0),(1,58519,0),(0,0,1),(1,0,1),(1,1,1),(442135,442135,383617),(442135,468220,383617),(507284,121615,65148),(235917,405124,320521),(0,121615,65148),(1,58519,58519)])]
def HL10 : List HD := []
def Gs10_0 : List Pg := [G1, G3, G5, G6, G8]
def C10_0_0 : XC := ⟨⟨526739,[263377,87790,131684,145978,149856,151826],[[0,215484,367121,499666,108052,273746],[311255,0,143655,396394,447600,5832],[159618,383084,0,345988,105771,384293],[27073,130345,180751,0,383441,321826],[418687,79139,420968,143298,0,289038],[252993,520907,142446,204913,237701,0]],5,6,[[1,2],[3,4],[5,11],[6,9],[8,10],[7]],[0,526737,243610,18,18,16,273386,184940,498057,131111,498057,158076]⟩,(0,526737,18),(0,526724,3),264,[0,0,0,1,1,2,3,5,4,3,4,2],0⟩
def W10_0_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,404934,0),(0,0,1),(1,0,1),(1,1,1),(77582,77582,199388),(77582,121805,199388),(446910,177850,369327),(504054,348889,426472),(0,177850,369327),(1,404934,404934)]
def C10_0_1 : XC := ⟨⟨526739,[263377,87790,131684,53710,235210,70243],[[0,215484,367121,522335,399145,492912],[311255,0,143655,364436,34948,521936],[159618,383084,0,21921,39264,188385],[4404,162303,504818,0,89505,159363],[127594,491791,487475,437234,0,338911],[33827,4803,338354,367376,187828,0]],5,6,[[1,2],[3,4],[5,11],[6,9],[8,10],[7]],[0,526737,343332,18,18,16,149854,492481,485545,42518,485545,413778]⟩,(0,526737,18),(0,526724,3),264,[0,0,0,1,1,2,3,5,4,3,4,2],0⟩
def W10_0_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,355073,0),(0,0,1),(1,0,1),(1,1,1),(79610,79610,251277),(79610,171666,251277),(28452,86905,475580),(72316,439834,519445),(0,86905,475580),(1,355073,355073)]
def C10_0_2 : XC := ⟨⟨526739,[263377,87790,131684,80612,123043,36801],[[0,215484,367121,201669,40331,199101],[311255,0,143655,362289,103247,496946],[159618,383084,0,290711,112041,281359],[325070,164450,236028,0,394567,364585],[486408,423492,414698,132172,0,229594],[327638,29793,245380,162154,297145,0]],5,6,[[1,2],[3,4],[5,11],[6,9],[8,10],[7]],[0,526737,244081,18,18,16,96829,248682,25483,66521,25483,154308]⟩,(0,526737,18),(0,526724,3),264,[0,0,0,1,1,2,3,5,4,3,4,2],0⟩
def W10_0_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,141329,0),(0,0,1),(1,0,1),(1,1,1),(197967,197967,56639),(197967,385410,56639),(498011,317320,300043),(78615,209419,407387),(0,317320,300043),(1,141329,141329)]
def C10_0_3 : XC := ⟨⟨526739,[263377,87790,131684,73899,192516,198967],[[0,215484,367121,455008,167170,158725],[311255,0,143655,513088,15587,148465],[159618,383084,0,6235,324233,378338],[71731,13651,520504,0,506867,433380],[359569,511152,202506,19872,0,221686],[368014,378274,148401,93359,305053,0]],5,6,[[1,2],[3,4],[5,11],[6,9],[8,10],[7]],[0,526737,339487,18,18,16,306786,479673,168469,68366,168469,444538]⟩,(0,526737,18),(0,526724,3),264,[0,0,0,1,1,2,3,5,4,3,4,2],0⟩
def W10_0_3 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,93626,0),(0,0,1),(1,0,1),(1,1,1),(256187,256187,162562),(256187,433113,162562),(99569,349781,370120),(162594,176958,433146),(0,349781,370120),(1,93626,93626)]
def C10_0_4 : XC := ⟨⟨526739,[263377,87790,131684,417288,95697,296450],[[0,215484,367121,380392,514359,32745],[311255,0,143655,111607,69015,407035],[159618,383084,0,500360,296588,315920],[146347,415132,26379,0,134011,125484],[12380,457724,230151,392728,0,341369],[493994,119704,210819,401255,185370,0]],5,6,[[1,2],[3,4],[5,11],[6,9],[8,10],[7]],[0,526737,409701,18,18,16,226707,174537,402695,218479,402695,409565]⟩,(0,526737,18),(0,526724,3),264,[0,0,0,1,1,2,3,5,4,3,4,2],0⟩
def W10_0_4 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,58519,0),(0,0,1),(1,0,1),(1,1,1),(442135,442135,383617),(442135,468220,383617),(507284,121615,65148),(235917,405124,320521),(0,121615,65148),(1,58519,58519)]
def Gs10_1 : List Pg := [G0, G2, G7, G9]
def C10_1_0 : XC := ⟨⟨526739,[263377,2,263366,305474,426187,269158,302620],[[0,287312,143656,412187,445698,442366,110145],[239427,0,287312,50056,332055,374220,187949],[383083,239427,0,367634,500936,96490,91395],[114552,476683,159105,0,182973,317050,318738],[81041,194684,25803,343766,0,476490,201540],[84373,152519,430249,209689,50249,0,404444],[416594,338790,435344,208001,325199,122295,0]],4,7,[[0,2],[3,10],[4,5],[6,7],[8],[9],[11]],[2,0,2,526735,526737,526737,411090,411090,469990,355698,102909,487222]⟩,(2,0,526735),(15,0,526731),526695,[0,0,0,1,2,2,3,3,4,5,1,6],1⟩
def W10_1_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,404934,0),(0,0,1),(1,0,1),(1,1,1),(77582,77582,199388),(77582,121805,199388),(446910,177850,369327),(504054,348889,426472),(0,177850,369327),(1,404934,404934)]
def C10_1_1 : XC := ⟨⟨526739,[263377,2,263366,37509,247869,369410,450991],[[0,287312,143656,21462,320194,170506,371663],[239427,0,287312,430764,124834,203466,301851],[383083,239427,0,123265,334595,466363,138871],[505277,95975,403474,0,523286,184639,314810],[206545,401905,192144,3453,0,88744,510534],[356233,323273,60376,342100,437995,0,190445],[155076,224888,387868,211929,16205,336294,0]],4,7,[[0,2],[3,10],[4,5],[6,7],[8],[9],[11]],[2,0,2,526735,526737,526737,207590,207590,261540,173808,204636,159927]⟩,(2,0,526735),(15,0,526731),526695,[0,0,0,1,2,2,3,3,4,5,1,6],1⟩
def W10_1_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,355073,0),(0,0,1),(1,0,1),(1,1,1),(79610,79610,251277),(79610,171666,251277),(28452,86905,475580),(72316,439834,519445),(0,86905,475580),(1,355073,355073)]
def C10_1_2 : XC := ⟨⟨526739,[263377,2,263366,276794,266864,185542,244753],[[0,287312,143656,204422,159064,2531,189014],[239427,0,287312,410619,279922,301102,235920],[383083,239427,0,313070,380523,437688,443878],[322317,116120,213669,0,415291,160281,169508],[367675,246817,146216,111448,0,516369,106153],[524208,225637,89051,366458,10370,0,200862],[337725,290819,82861,357231,420586,325877,0]],4,7,[[0,2],[3,10],[4,5],[6,7],[8],[9],[11]],[2,0,2,526735,526737,526737,169378,169378,322589,107899,380045,488164]⟩,(2,0,526735),(15,0,526731),526695,[0,0,0,1,2,2,3,3,4,5,1,6],1⟩
def W10_1_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,141329,0),(0,0,1),(1,0,1),(1,1,1),(197967,197967,56639),(197967,385410,56639),(498011,317320,300043),(78615,209419,407387),(0,317320,300043),(1,141329,141329)]
def C10_1_3 : XC := ⟨⟨526739,[263377,2,263366,220906,40222,414202,320214],[[0,287312,143656,144239,341137,216933,473497],[239427,0,287312,84632,155075,300301,444808],[383083,239427,0,220558,146228,348127,403588],[382500,442107,306181,0,403456,140582,80967],[185602,371664,380511,123283,0,42678,350346],[309806,226438,178612,386157,484061,0,473313],[53242,81931,123151,445772,176393,53426,0]],4,7,[[0,2],[3,10],[4,5],[6,7],[8],[9],[11]],[2,0,2,526735,526737,526737,388865,388865,298875,172821,99737,152237]⟩,(2,0,526735),(15,0,526731),526695,[0,0,0,1,2,2,3,3,4,5,1,6],1⟩
def W10_1_3 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,93626,0),(0,0,1),(1,0,1),(1,1,1),(256187,256187,162562),(256187,433113,162562),(99569,349781,370120),(162594,176958,433146),(0,349781,370120),(1,93626,93626)]
def C10_1_4 : XC := ⟨⟨526739,[263377,2,263366,300615,335666,483723,524925],[[0,287312,143656,223282,122582,508454,244356],[239427,0,287312,316834,257364,353245,170262],[383083,239427,0,316264,170050,470976,167288],[303457,209905,210475,0,486179,11498,408882],[404157,269375,356689,40560,0,360165,411644],[18285,173494,55763,515241,166574,0,245855],[282383,356477,359451,117857,115095,280884,0]],4,7,[[0,2],[3,10],[4,5],[6,7],[8],[9],[11]],[2,0,2,526735,526737,526737,403280,403280,227237,243228,266147,292665]⟩,(2,0,526735),(15,0,526731),526695,[0,0,0,1,2,2,3,3,4,5,1,6],1⟩
def W10_1_4 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,58519,0),(0,0,1),(1,0,1),(1,1,1),(442135,442135,383617),(442135,468220,383617),(507284,121615,65148),(235917,405124,320521),(0,121615,65148),(1,58519,58519)]
def Gs10_2 : List Pg := [G1, G3, G5, G6, G8]
def C10_2_0 : XC := ⟨⟨526739,[263377,62489,353217,255509,398792,452503],[[0,148479,282489,411791,439261,183754],[378260,0,71930,261653,159018,328464],[244250,454809,0,27165,68086,34532],[114948,265086,499574,0,523787,68791],[87478,367721,458653,2952,0,121184],[342985,198275,492207,457948,405555,0]],5,6,[[0,1],[3,11],[4,9],[5,7],[6,10],[8]],[283129,526737,0,487238,243628,243626,318754,230308,414105,199188,475295,185279]⟩,(283129,526737,487238),(279881,526724,447704),92294,[0,0,0,1,2,3,4,3,5,2,4,1],2⟩
def W10_2_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,404934,0),(0,0,1),(1,0,1),(1,1,1),(77582,77582,199388),(77582,121805,199388),(446910,177850,369327),(504054,348889,426472),(0,177850,369327),(1,404934,404934)]
def C10_2_1 : XC := ⟨⟨526739,[263377,387606,419625,151203,445488,514829],[[0,484809,472898,187571,45136,10895],[41930,0,273824,487038,102878,428693],[53841,252915,0,116138,59959,255596],[339168,39701,410601,0,348172,512979],[481603,423861,466780,178567,0,480029],[515844,98046,271143,13760,46710,0]],5,6,[[0,1],[3,11],[4,9],[5,7],[6,10],[8]],[183407,526737,0,159943,343350,343348,5220,347847,85309,249045,192618,22076]⟩,(183407,526737,159943),(58705,526724,319853),179222,[0,0,0,1,2,3,4,3,5,2,4,1],2⟩
def W10_2_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,355073,0),(0,0,1),(1,0,1),(1,1,1),(79610,79610,251277),(79610,171666,251277),(28452,86905,475580),(72316,439834,519445),(0,86905,475580),(1,355073,355073)]
def C10_2_2 : XC := ⟨⟨526739,[263377,218353,439096,296259,500940,522120],[[0,109632,321336,437689,293532,332108],[417107,0,102607,149700,182231,439424],[205403,424132,0,224551,99660,491445],[89050,377039,302188,0,313875,277676],[233207,344508,427079,212864,0,185055],[194631,87315,35294,249063,341684,0]],5,6,[[0,1],[3,11],[4,9],[5,7],[6,10],[8]],[282658,526737,0,488180,244099,244097,466336,91450,365597,230242,356197,136783]⟩,(282658,526737,488180),(12979,526724,449588),102656,[0,0,0,1,2,3,4,3,5,2,4,1],2⟩
def W10_2_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,141329,0),(0,0,1),(1,0,1),(1,1,1),(197967,197967,56639),(197967,385410,56639),(498011,317320,300043),(78615,209419,407387),(0,317320,300043),(1,141329,141329)]
def C10_2_3 : XC := ⟨⟨526739,[263377,245525,175654,508095,268719,486602],[[0,524231,433476,512449,278160,210403],[2508,0,48655,326453,376466,89115],[93263,478084,0,396609,121920,6554],[14290,200286,130130,0,284571,75483],[248579,150273,404819,242168,0,249042],[316336,437624,520185,451256,277697,0]],5,6,[[0,1],[3,11],[4,9],[5,7],[6,10],[8]],[187252,526737,0,152253,339505,339503,508335,154483,156583,238710,115839,228560]⟩,(187252,526737,152253),(350912,526724,304473),94632,[0,0,0,1,2,3,4,3,5,2,4,1],2⟩
def W10_2_3 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,93626,0),(0,0,1),(1,0,1),(1,1,1),(256187,256187,162562),(256187,433113,162562),(99569,349781,370120),(162594,176958,433146),(0,349781,370120),(1,93626,93626)]
def C10_2_4 : XC := ⟨⟨526739,[263377,1215,153778,331091,128209,186073],[[0,350505,80463,277107,491429,494598],[176234,0,465918,397855,73552,192510],[446276,60821,0,22589,257385,389994],[249632,128884,504150,0,335515,362188],[35310,453187,269354,191224,0,407134],[32141,334229,136745,164551,119605,0]],5,6,[[0,1],[3,11],[4,9],[5,7],[6,10],[8]],[117038,526737,0,292681,409719,409717,281610,229440,31904,136553,440236,480854]⟩,(117038,526737,292681),(351046,526724,58590),59123,[0,0,0,1,2,3,4,3,5,2,4,1],2⟩
def W10_2_4 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,58519,0),(0,0,1),(1,0,1),(1,1,1),(442135,442135,383617),(442135,468220,383617),(507284,121615,65148),(235917,405124,320521),(0,121615,65148),(1,58519,58519)]
def Gs10_3 : List Pg := [G1, G3, G5, G6, G8]
def C10_3_0 : XC := ⟨⟨526739,[87790,2,62489,413866,512734,126158],[[0,191542,234400,383081,485493,404678],[335197,0,1197,494815,33356,525691],[292339,525542,0,183915,172116,461423],[143658,31924,342824,0,349268,160780],[41246,493383,354623,177471,0,173400],[122061,1048,65316,365959,353339,0]],5,6,[[0,4],[1,10],[2,11],[5,6],[7,8],[9]],[526721,4,39501,0,526721,526725,494069,144222,41366,223669,184661,39501]⟩,(526721,4,0),(526736,8,0),526607,[0,1,2,0,0,3,3,4,4,5,1,2],3⟩
def W10_3_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,404934,0),(0,0,1),(1,0,1),(1,1,1),(77582,77582,199388),(77582,121805,199388),(446910,177850,369327),(504054,348889,426472),(0,177850,369327),(1,404934,404934)]
def C10_3_1 : XC := ⟨⟨526739,[87790,2,387606,413866,86213,279145],[[0,191542,21021,383081,250844,127383],[335197,0,314389,494815,361650,105458],[505718,212350,0,81458,375596,285974],[143658,31924,445281,0,8194,393417],[275895,165089,151143,518545,0,249836],[399356,421281,240765,133322,276903,0]],5,6,[[0,4],[1,10],[2,11],[5,6],[7,8],[9]],[526721,4,366796,0,526721,526725,465677,307162,362223,457648,347620,366796]⟩,(526721,4,0),(526736,8,0),526607,[0,1,2,0,0,3,3,4,4,5,1,2],3⟩
def W10_3_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,355073,0),(0,0,1),(1,0,1),(1,1,1),(79610,79610,251277),(79610,171666,251277),(28452,86905,475580),(72316,439834,519445),(0,86905,475580),(1,355073,355073)]
def C10_3_2 : XC := ⟨⟨526739,[87790,2,218353,413866,56042,135496],[[0,191542,211893,383081,391736,313961],[335197,0,336366,494815,176529,157154],[314846,190373,0,322588,523497,476231],[143658,31924,204151,0,421544,395322],[135003,350210,3242,105195,0,494765],[212778,369585,50508,131417,31974,0]],5,6,[[0,4],[1,10],[2,11],[5,6],[7,8],[9]],[526721,4,38559,0,526721,526725,388896,85190,206167,476084,215802,38559]⟩,(526721,4,0),(526736,8,0),526607,[0,1,2,0,0,3,3,4,4,5,1,2],3⟩
def W10_3_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,141329,0),(0,0,1),(1,0,1),(1,1,1),(197967,197967,56639),(197967,385410,56639),(498011,317320,300043),(78615,209419,407387),(0,317320,300043),(1,141329,141329)]
def C10_3_3 : XC := ⟨⟨526739,[87790,2,245525,413866,355216,471065],[[0,191542,431937,383081,441557,308864],[335197,0,91157,494815,271727,291118],[94802,435582,0,191257,383557,305340],[143658,31924,335482,0,341361,208747],[85182,255012,143182,185378,0,261644],[217875,235621,221399,317992,265095,0]],5,6,[[0,4],[1,10],[2,11],[5,6],[7,8],[9]],[526721,4,374486,0,526721,526725,100555,281520,133621,414835,345646,374486]⟩,(526721,4,0),(526736,8,0),526607,[0,1,2,0,0,3,3,4,4,5,1,2],3⟩
def W10_3_3 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,93626,0),(0,0,1),(1,0,1),(1,1,1),(256187,256187,162562),(256187,433113,162562),(99569,349781,370120),(162594,176958,433146),(0,349781,370120),(1,93626,93626)]
def C10_3_4 : XC := ⟨⟨526739,[87790,2,1215,413866,514391,7595],[[0,191542,297876,383081,297897,425319],[335197,0,358252,494815,98481,500794],[228863,168487,0,194443,109480,3385],[143658,31924,332296,0,124662,501768],[228842,428258,417259,402077,0,145188],[101420,25945,523354,24971,381551,0]],5,6,[[0,4],[1,10],[2,11],[5,6],[7,8],[9]],[526721,4,234058,0,526721,526725,130978,235318,309911,7685,486460,234058]⟩,(526721,4,0),(526736,8,0),526607,[0,1,2,0,0,3,3,4,4,5,1,2],3⟩
def W10_3_4 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,58519,0),(0,0,1),(1,0,1),(1,1,1),(442135,442135,383617),(442135,468220,383617),(507284,121615,65148),(235917,405124,320521),(0,121615,65148),(1,58519,58519)]
def Gs10_4 : List Pg := [G1, G3, G5, G6, G8]
def C10_4_0 : XC := ⟨⟨526739,[87790,263366,353217,417695,110100,373970],[[0,430968,388110,409707,52910,176919],[95771,0,179271,489666,349701,407646],[138629,347468,0,259726,284560,207594],[117032,37073,267013,0,514656,264532],[473829,177038,242179,12083,0,477275],[349820,119093,319145,262207,49464,0]],5,6,[[0,3],[1,5],[2,9],[6,8],[7,11],[10]],[526721,2,283111,18,0,2,240716,329162,12684,354780,155979,197577]⟩,(526721,2,18),(526736,526732,3),132,[0,1,2,0,0,1,3,4,3,2,5,4],4⟩
def W10_4_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,404934,0),(0,0,1),(1,0,1),(1,1,1),(77582,77582,199388),(77582,121805,199388),(446910,177850,369327),(504054,348889,426472),(0,177850,369327),(1,404934,404934)]
def C10_4_1 : XC := ⟨⟨526739,[87790,263366,419625,467742,404519,88236],[[0,430968,74750,345791,266289,405093],[95771,0,100973,232630,14367,463093],[451989,425766,0,344613,280874,240763],[180948,294109,182126,0,22070,145293],[260450,512372,245865,504669,0,143776],[121646,63646,285976,381446,382963,0]],5,6,[[0,3],[1,5],[2,9],[6,8],[7,11],[10]],[526721,2,183389,18,0,2,88792,272904,321029,500166,306426,253835]⟩,(526721,2,18),(526736,526732,3),132,[0,1,2,0,0,1,3,4,3,2,5,4],4⟩
def W10_4_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,355073,0),(0,0,1),(1,0,1),(1,1,1),(79610,79610,251277),(79610,171666,251277),(28452,86905,475580),(72316,439834,519445),(0,86905,475580),(1,355073,355073)]
def C10_4_2 : XC := ⟨⟨526739,[87790,263366,439096,147211,323037,367259],[[0,430968,410617,341497,75417,14952],[95771,0,490533,471478,116036,272204],[116122,36206,0,437436,522559,147059],[185242,55261,89303,0,47043,391399],[451322,410703,4180,479696,0,210293],[511787,254535,379680,135340,316446,0]],5,6,[[0,3],[1,5],[2,9],[6,8],[7,11],[10]],[526721,2,282640,18,0,2,485725,333872,231650,15866,241285,192867]⟩,(526721,2,18),(526736,526732,3),132,[0,1,2,0,0,1,3,4,3,2,5,4],4⟩
def W10_4_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,141329,0),(0,0,1),(1,0,1),(1,1,1),(197967,197967,56639),(197967,385410,56639),(498011,317320,300043),(78615,209419,407387),(0,317320,300043),(1,141329,141329)]
def C10_4_3 : XC := ⟨⟨526739,[87790,263366,175654,272241,208575,471726],[[0,430968,190573,116356,382112,366371],[95771,0,156781,265061,102606,525882],[336166,369958,0,369345,351154,132174],[410383,261678,157394,0,86615,506225],[144627,424133,175585,440124,0,253124],[160368,857,394565,20514,273615,0]],5,6,[[0,3],[1,5],[2,9],[6,8],[7,11],[10]],[526721,2,187234,18,0,2,407341,234454,302090,483201,514115,292285]⟩,(526721,2,18),(526736,526732,3),132,[0,1,2,0,0,1,3,4,3,2,5,4],4⟩
def W10_4_3 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,93626,0),(0,0,1),(1,0,1),(1,1,1),(256187,256187,162562),(256187,433113,162562),(99569,349781,370120),(162594,176958,433146),(0,349781,370120),(1,93626,93626)]
def C10_4_4 : XC := ⟨⟨526739,[87790,263366,153778,474659,245373,295318],[[0,430968,324634,366872,516173,473227],[95771,0,221692,296963,199419,166782],[202105,305047,0,296797,172988,309929],[159867,229776,229942,0,494818,448363],[10566,327320,353751,31921,0,192482],[53512,359957,216810,78376,334257,0]],5,6,[[0,3],[1,5],[2,9],[6,8],[7,11],[10]],[526721,2,117020,18,0,2,357685,409855,185867,226164,362416,116884]⟩,(526721,2,18),(526736,526732,3),132,[0,1,2,0,0,1,3,4,3,2,5,4],4⟩
def W10_4_4 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,58519,0),(0,0,1),(1,0,1),(1,1,1),(442135,442135,383617),(442135,468220,383617),(507284,121615,65148),(235917,405124,320521),(0,121615,65148),(1,58519,58519)]
def Gs10_5 : List Pg := [G1, G3, G5, G6, G8]
def C10_5_0 : XC := ⟨⟨526739,[131684,263366,255509,413866,363699,203440],[[0,47885,172670,191544,25384,413083],[478854,0,77365,23943,484031,228386],[354069,449374,0,490293,196114,196972],[335195,502796,36446,0,163470,477113],[501355,42708,330625,363269,0,451800],[113656,298353,329767,49626,74939,0]],5,6,[[0,11],[1,4],[2,7],[3,6],[8,9],[10]],[526723,2,283113,14,526737,0,125067,213513,482674,183739,258888,158060]⟩,(526723,2,14),(12,526732,526734),88,[0,1,2,3,1,0,3,2,4,4,5,0],5⟩
def W10_5_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,404934,0),(0,0,1),(1,0,1),(1,1,1),(77582,77582,199388),(77582,121805,199388),(446910,177850,369327),(504054,348889,426472),(0,177850,369327),(1,404934,404934)]
def C10_5_1 : XC := ⟨⟨526739,[131684,263366,151203,413866,146464,121283],[[0,47885,113422,191544,27121,213562],[478854,0,486657,23943,445017,48187],[413317,40082,0,380609,371685,181313],[335195,502796,146130,0,234665,391527],[499618,81722,155054,292074,0,364017],[313177,478552,345426,135212,162722,0]],5,6,[[0,11],[1,4],[2,7],[3,6],[8,9],[10]],[526723,2,183391,14,526737,0,296382,480494,55830,147235,511062,413762]⟩,(526723,2,14),(12,526732,526734),88,[0,1,2,3,1,0,3,2,4,4,5,0],5⟩
def W10_5_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,355073,0),(0,0,1),(1,0,1),(1,1,1),(79610,79610,251277),(79610,171666,251277),(28452,86905,475580),(72316,439834,519445),(0,86905,475580),(1,355073,355073)]
def C10_5_2 : XC := ⟨⟨526739,[131684,263366,296259,413866,399580,436739],[[0,47885,62783,191544,224299,431893],[478854,0,17519,23943,253586,25223],[463956,509220,0,18914,190913,222353],[335195,502796,507825,0,143760,125300],[302440,273153,335826,382979,0,9058],[94846,501516,304386,401439,517681,0]],5,6,[[0,11],[1,4],[2,7],[3,6],[8,9],[10]],[526723,2,282642,14,526737,0,128364,503250,27500,123765,94591,154292]⟩,(526723,2,14),(12,526732,526734),88,[0,1,2,3,1,0,3,2,4,4,5,0],5⟩
def W10_5_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,141329,0),(0,0,1),(1,0,1),(1,1,1),(197967,197967,56639),(197967,385410,56639),(498011,317320,300043),(78615,209419,407387),(0,317320,300043),(1,141329,141329)]
def C10_5_3 : XC := ⟨⟨526739,[131684,263366,508095,413866,352331,246828],[[0,47885,211676,191544,82255,14991],[478854,0,43630,23943,61108,405740],[315063,483109,0,479280,344059,373540],[335195,502796,47459,0,386261,141793],[444484,465631,182680,140478,0,31903],[511748,120999,153199,384946,494836,0]],5,6,[[0,11],[1,4],[2,7],[3,6],[8,9],[10]],[526723,2,187236,14,526737,0,269467,96580,74226,129283,87113,444522]⟩,(526723,2,14),(12,526732,526734),88,[0,1,2,3,1,0,3,2,4,4,5,0],5⟩
def W10_5_3 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,93626,0),(0,0,1),(1,0,1),(1,1,1),(256187,256187,162562),(256187,433113,162562),(99569,349781,370120),(162594,176958,433146),(0,349781,370120),(1,93626,93626)]
def C10_5_4 : XC := ⟨⟨526739,[131684,263366,331091,413866,147440,152236],[[0,47885,253510,191544,311343,458795],[478854,0,404366,23943,97050,393829],[273229,122373,0,474501,453495,294783],[335195,502796,52238,0,364745,492370],[215396,429689,73244,161994,0,76990],[67944,132910,231956,34369,449749,0]],5,6,[[0,11],[1,4],[2,7],[3,6],[8,9],[10]],[526723,2,117022,14,526737,0,234226,286396,413104,469392,101824,409549]⟩,(526723,2,14),(12,526732,526734),88,[0,1,2,3,1,0,3,2,4,4,5,0],5⟩
def W10_5_4 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,58519,0),(0,0,1),(1,0,1),(1,1,1),(442135,442135,383617),(442135,468220,383617),(507284,121615,65148),(235917,405124,320521),(0,121615,65148),(1,58519,58519)]
def Gs10_6 : List Pg := [G1, G3, G5, G6, G8]
def C10_6_0 : XC := ⟨⟨526739,[145978,305474,398792,413866,417695,14968],[[0,445672,369124,41034,219656,77674],[81067,0,239922,525597,182104,340959],[157615,286817,0,88512,194138,461672],[485705,1142,438227,0,51312,270170],[307083,344635,332601,475427,0,387035],[449065,185780,65067,256569,139704,0]],5,6,[[0,9],[1,7],[2,10],[3,5],[4,8],[11]],[253353,115649,207985,32670,286023,401672,0,236776,253741,459936,499734,351780]⟩,(253353,115649,32670),(38827,431374,138829),230126,[0,1,2,3,4,3,0,1,4,0,2,5],6⟩
def W10_6_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,404934,0),(0,0,1),(1,0,1),(1,1,1),(77582,77582,199388),(77582,121805,199388),(446910,177850,369327),(504054,348889,426472),(0,177850,369327),(1,404934,404934)]
def C10_6_1 : XC := ⟨⟨526739,[53710,37509,445488,413866,467742,123609],[[0,156874,33401,295532,29074,351089],[369865,0,262478,216854,123544,16157],[493338,264261,0,447400,270565,202460],[231207,309885,79339,0,450802,140738],[497665,403195,256174,75937,0,337024],[175650,510582,324279,386001,189715,0]],5,6,[[0,9],[1,7],[2,10],[3,5],[4,8],[11]],[376885,319149,521519,61062,437947,230357,0,185880,199409,319488,419951,358327]⟩,(376885,319149,61062),(440319,289327,128689),147806,[0,1,2,3,4,3,0,1,4,0,2,5],6⟩
def W10_6_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,355073,0),(0,0,1),(1,0,1),(1,1,1),(79610,79610,251277),(79610,171666,251277),(28452,86905,475580),(72316,439834,519445),(0,86905,475580),(1,355073,355073)]
def C10_6_2 : XC := ⟨⟨526739,[80612,276794,500940,413866,147211,115432],[[0,409898,457280,427669,427970,361562],[116841,0,391843,151087,119796,394798],[69459,134896,0,417712,382704,121101],[99070,375652,109027,0,121364,455392],[98769,406943,144035,405375,0,25393],[165177,131941,405638,71347,501346,0]],5,6,[[0,9],[1,7],[2,10],[3,5],[4,8],[11]],[429910,357361,60403,137843,41014,398375,0,472771,169683,181261,174830,358574]⟩,(429910,357361,137843),(165893,117302,63643),258140,[0,1,2,3,4,3,0,1,4,0,2,5],6⟩
def W10_6_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,141329,0),(0,0,1),(1,0,1),(1,1,1),(197967,197967,56639),(197967,385410,56639),(498011,317320,300043),(78615,209419,407387),(0,317320,300043),(1,141329,141329)]
def C10_6_3 : XC := ⟨⟨526739,[73899,220906,268719,413866,272241,127727],[[0,296823,130268,526488,27553,450656],[229916,0,516813,79767,493299,253457],[396471,9926,0,274643,53990,164124],[251,446972,252096,0,335324,426779],[499186,33440,472749,191415,0,298171],[76083,273282,362615,99960,228568,0]],5,6,[[0,9],[1,7],[2,10],[3,5],[4,8],[11]],[219953,137874,18404,426184,119398,257272,0,212234,243487,502369,497372,388860]⟩,(219953,137874,426184),(194685,91386,299282),138182,[0,1,2,3,4,3,0,1,4,0,2,5],6⟩
def W10_6_3 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,93626,0),(0,0,1),(1,0,1),(1,1,1),(256187,256187,162562),(256187,433113,162562),(99569,349781,370120),(162594,176958,433146),(0,349781,370120),(1,93626,93626)]
def C10_6_4 : XC := ⟨⟨526739,[417288,300615,128209,413866,474659,401105],[[0,476852,506927,74039,229486,190997],[49887,0,471913,443308,296355,191642],[19812,54826,0,215446,396732,429591],[452700,83431,311293,0,298179,509320],[297253,230384,130007,228560,0,146684],[335742,335097,97148,17419,380055,0]],5,6,[[0,9],[1,7],[2,10],[3,5],[4,8],[11]],[300032,123459,245129,395761,169054,292513,0,472508,187184,116935,514885,122736]⟩,(300032,123459,395761),(213784,124084,423020),279224,[0,1,2,3,4,3,0,1,4,0,2,5],6⟩
def W10_6_4 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,58519,0),(0,0,1),(1,0,1),(1,1,1),(442135,442135,383617),(442135,468220,383617),(507284,121615,65148),(235917,405124,320521),(0,121615,65148),(1,58519,58519)]
def Gs10_7 : List Pg := [G1, G3, G5, G6, G8]
def C10_7_0 : XC := ⟨⟨526739,[305474,255509,512734,110100,94495,151826],[[0,401962,96069,260021,34199,6949],[124777,0,469946,2322,105126,164337],[430670,56793,0,481308,84186,394631],[266718,524417,45431,0,470504,143772],[492540,421613,442553,56235,0,22078],[519790,362402,132108,382967,504661,0]],5,6,[[1,6],[2,5],[3,8],[4,11],[9,10],[0]],[341799,115649,296431,382517,197577,313226,289963,0,27310,485833,419481,511491]⟩,(341799,115649,382517),(175433,431374,311784),391270,[5,0,1,2,3,1,0,0,2,4,4,3],7⟩
def W10_7_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,404934,0),(0,0,1),(1,0,1),(1,1,1),(77582,77582,199388),(77582,121805,199388),(446910,177850,369327),(504054,348889,426472),(0,177850,369327),(1,404934,404934)]
def C10_7_1 : XC := ⟨⟨526739,[37509,151203,86213,404519,34679,70243],[[0,22354,24626,358533,388819,436868],[504385,0,398511,379513,332392,215868],[502113,128228,0,456712,322448,110790],[168206,147226,70027,0,141596,406343],[137920,194347,204291,385143,0,68027],[89871,310871,415949,120396,458712,0]],5,6,[[1,6],[2,5],[3,8],[4,11],[9,10],[0]],[34258,319149,178892,219577,253835,46245,340859,0,339437,164872,97971,243189]⟩,(34258,319149,219577),(240942,289327,445719),311254,[5,0,1,2,3,1,0,0,2,4,4,3],7⟩
def W10_7_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,355073,0),(0,0,1),(1,0,1),(1,1,1),(79610,79610,251277),(79610,171666,251277),(28452,86905,475580),(72316,439834,519445),(0,86905,475580),(1,355073,355073)]
def C10_7_2 : XC := ⟨⟨526739,[276794,296259,56042,323037,218498,36801],[[0,11122,402382,173218,201557,189873],[515617,0,416022,1672,228000,90831],[124357,110717,0,19977,61128,431690],[353521,525067,506762,0,510197,35463],[325182,298739,465611,16542,0,151116],[336866,435908,95049,491276,375623,0]],5,6,[[1,6],[2,5],[3,8],[4,11],[9,10],[0]],[278057,357361,435289,441549,192867,23489,53968,0,216105,422874,240666,291102]⟩,(278057,357361,441549),(343843,117302,144316),438472,[5,0,1,2,3,1,0,0,2,4,4,3],7⟩
def W10_7_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,141329,0),(0,0,1),(1,0,1),(1,1,1),(197967,197967,56639),(197967,385410,56639),(498011,317320,300043),(78615,209419,407387),(0,317320,300043),(1,141329,141329)]
def C10_7_3 : XC := ⟨⟨526739,[220906,508095,355216,208575,207839,198967],[[0,7386,519566,121358,141450,70059],[519353,0,448968,65102,383018,44894],[7173,77771,0,434607,301514,257293],[405381,461637,92132,0,42225,39637],[385289,143721,225225,484514,0,338355],[456680,481845,269446,487102,188384,0]],5,6,[[1,6],[2,5],[3,8],[4,11],[9,10],[0]],[47066,137874,372256,245219,292285,430159,314505,0,200266,358404,282595,273557]⟩,(47066,137874,245219),(214880,91386,464091),254523,[5,0,1,2,3,1,0,0,2,4,4,3],7⟩
def W10_7_3 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,93626,0),(0,0,1),(1,0,1),(1,1,1),(256187,256187,162562),(256187,433113,162562),(99569,349781,370120),(162594,176958,433146),(0,349781,370120),(1,93626,93626)]
def C10_7_4 : XC := ⟨⟨526739,[300615,331091,514391,245373,422769,296450],[[0,236597,358649,249658,385531,507010],[290142,0,32590,98941,179117,155493],[168090,494149,0,337762,236280,446682],[277081,427798,188977,0,225621,367388],[141208,347622,290459,301118,0,54409],[19729,371246,80057,159351,472330,0]],5,6,[[1,6],[2,5],[3,8],[4,11],[9,10],[0]],[352202,123459,297299,291421,116884,240343,54231,0,270362,148060,12621,260934]⟩,(352202,123459,291421),(78320,124084,214340),184962,[5,0,1,2,3,1,0,0,2,4,4,3],7⟩
def W10_7_4 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,58519,0),(0,0,1),(1,0,1),(1,1,1),(442135,442135,383617),(442135,468220,383617),(507284,121615,65148),(235917,405124,320521),(0,121615,65148),(1,58519,58519)]
def Gs10_8 : List Pg := [G0, G2, G7, G9]
def C10_8_0 : XC := ⟨⟨526739,[149856,512734,417695,363699,426187,452503,427275],[[0,422443,262574,388770,452045,256292,462722],[104296,0,72771,501465,236916,387706,466890],[264165,453968,0,209843,477427,456720,520196],[137969,25274,316896,0,134104,79725,29139],[74694,289823,49312,392635,0,188570,17913],[270447,139033,70019,447014,338169,0,516028],[64017,59849,6543,497600,508826,10711,0]],4,7,[[0,10],[3,7],[4,6],[5,9],[1],[2],[11]],[28682,56749,112634,485373,514055,44065,272998,499429,0,9660,447684,439729]⟩,(28682,56749,485373),(506291,464878,444669),305952,[0,4,5,1,2,3,2,1,0,3,0,6],8⟩
def W10_8_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,404934,0),(0,0,1),(1,0,1),(1,1,1),(77582,77582,199388),(77582,121805,199388),(446910,177850,369327),(504054,348889,426472),(0,177850,369327),(1,404934,404934)]
def C10_8_1 : XC := ⟨⟨526739,[235210,86213,467742,146464,247869,514829,383011],[[0,40337,416506,120185,222363,418584,458381],[486402,0,117779,486996,297625,399487,306556],[110233,408960,0,107147,387590,84391,226676],[406554,39743,419592,0,369925,359881,76372],[304376,229114,139149,156814,0,256071,460311],[108155,127252,442348,166858,270668,0,378501],[68358,220183,300063,450367,66428,148238,0]],4,7,[[0,10],[3,7],[4,6],[5,9],[1],[2],[11]],[41194,265199,441430,164516,205710,470909,327330,187302,0,27108,469326,275998]⟩,(41194,265199,164516),(403574,217426,443594),432455,[0,4,5,1,2,3,2,1,0,3,0,6],8⟩
def W10_8_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,355073,0),(0,0,1),(1,0,1),(1,1,1),(79610,79610,251277),(79610,171666,251277),(28452,86905,475580),(72316,439834,519445),(0,86905,475580),(1,355073,355073)]
def C10_8_2 : XC := ⟨⟨526739,[123043,56042,147211,399580,266864,522120,25122],[[0,119623,200622,108048,160577,479797,352592],[407116,0,7690,63792,247534,513879,167272],[326117,519049,0,398436,147043,420680,97682],[418691,462947,128303,0,49290,150538,305609],[366162,279205,379696,477449,0,98583,104264],[46942,12860,106059,376201,428156,0,283002],[174147,359467,429057,221130,422475,243737,0]],4,7,[[0,10],[3,7],[4,6],[5,9],[1],[2],[11]],[501256,204150,161142,320572,295089,499239,357056,310634,0,318425,91586,406462]⟩,(501256,204150,320572),(172498,197569,8951),476515,[0,4,5,1,2,3,2,1,0,3,0,6],8⟩
def W10_8_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,141329,0),(0,0,1),(1,0,1),(1,1,1),(197967,197967,56639),(197967,385410,56639),(498011,317320,300043),(78615,209419,407387),(0,317320,300043),(1,141329,141329)]
def C10_8_3 : XC := ⟨⟨526739,[192516,355216,272241,352331,40222,486602,486659],[[0,406761,88804,47613,427630,323196,497170],[119978,0,102580,504647,214932,24684,7626],[437935,424159,0,308263,501755,492652,295944],[479126,22092,218476,0,383246,209219,117972],[99109,311807,24984,143493,0,259394,344156],[203543,502055,34087,317520,267345,0,258749],[29569,519113,230795,408767,182583,267990,0]],4,7,[[0,10],[3,7],[4,6],[5,9],[1],[2],[11]],[358270,227864,370156,393118,224649,452513,283252,326473,0,73069,286406,21660]⟩,(358270,227864,393118),(449182,413947,134154),491959,[0,4,5,1,2,3,2,1,0,3,0,6],8⟩
def W10_8_3 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,93626,0),(0,0,1),(1,0,1),(1,1,1),(256187,256187,162562),(256187,433113,162562),(99569,349781,370120),(162594,176958,433146),(0,349781,370120),(1,93626,93626)]
def C10_8_4 : XC := ⟨⟨526739,[95697,514391,474659,147440,335666,186073,254012],[[0,362343,26366,231145,43365,176417,212276],[164396,0,196619,320791,275148,218916,85867],[500373,330120,0,47576,320876,320171,444484],[295594,205948,479163,0,95021,57101,406521],[483374,251591,205863,431718,0,153934,30919],[350322,307823,206568,469638,372805,0,44154],[314463,440872,82255,120218,495820,482585,0]],4,7,[[0,10],[3,7],[4,6],[5,9],[1],[2],[11]],[124044,299502,494835,216828,340872,113635,339555,256377,0,99573,284661,436796]⟩,(124044,299502,216828),(48564,286270,22193),402627,[0,4,5,1,2,3,2,1,0,3,0,6],8⟩
def W10_8_4 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,58519,0),(0,0,1),(1,0,1),(1,1,1),(442135,442135,383617),(442135,468220,383617),(507284,121615,65148),(235917,405124,320521),(0,121615,65148),(1,58519,58519)]
def Gs10_9 : List Pg := [G0, G2, G7, G9]
def C10_9_0 : XC := ⟨⟨526739,[145978,353217,363699,94495,269158,126158,171760],[[0,446218,364910,356408,489284,341211,420480],[80521,0,505382,172954,268511,109575,491876],[161829,21357,0,310112,35591,304886,290652],[170331,353785,216627,0,187136,7902,199822],[37455,258228,491148,339603,0,149767,345735],[185528,417164,221853,518837,376972,0,323526],[106259,34863,236087,326917,181004,203213,0]],4,7,[[0,6],[2,4],[5,8],[7,10],[1],[3],[11]],[395628,171041,327551,303070,171959,343000,66803,40906,517079,0,360990,335538]⟩,(395628,171041,303070),(266746,64878,301267),323112,[0,4,1,5,1,2,0,3,2,0,3,6],9⟩
def W10_9_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,404934,0),(0,0,1),(1,0,1),(1,1,1),(77582,77582,199388),(77582,121805,199388),(446910,177850,369327),(504054,348889,426472),(0,177850,369327),(1,404934,404934)]
def C10_9_1 : XC := ⟨⟨526739,[53710,419625,146464,34679,369410,279145,345396],[[0,369956,313037,359066,339604,481389,418560],[156783,0,141025,359701,304767,304386,144307],[213702,385714,0,129860,7473,86446,464687],[167673,167038,396879,0,88782,313491,475770],[187135,221972,519266,437957,0,99985,139658],[45350,222353,440293,213248,426754,0,431188],[108179,382432,62052,50969,387081,95551,0]],4,7,[[0,6],[2,4],[5,8],[7,10],[1],[3],[11]],[484221,352931,277694,69091,26573,379504,207251,361867,499631,0,302284,284151]⟩,(484221,352931,69091),(298524,437125,385449),174797,[0,4,1,5,1,2,0,3,2,0,3,6],9⟩
def W10_9_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,355073,0),(0,0,1),(1,0,1),(1,1,1),(79610,79610,251277),(79610,171666,251277),(28452,86905,475580),(72316,439834,519445),(0,86905,475580),(1,355073,355073)]
def C10_9_2 : XC := ⟨⟨526739,[80612,439096,399580,218498,185542,135496,58418],[[0,211688,440360,50200,77914,117212,125431],[315051,0,122034,262295,520031,478956,297458],[86379,404705,0,125566,141424,153709,416990],[476539,264444,401173,0,5674,358726,345299],[448825,6708,385315,521065,0,105893,42906],[409527,47783,373030,168013,420846,0,493260],[401308,229281,109749,181440,483833,33479,0]],4,7,[[0,6],[2,4],[5,8],[7,10],[1],[3],[11]],[460218,418840,296497,50655,510873,402974,345478,103865,208314,0,202118,407243]⟩,(460218,418840,50655),(338907,499654,140710),430699,[0,4,1,5,1,2,0,3,2,0,3,6],9⟩
def W10_9_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,141329,0),(0,0,1),(1,0,1),(1,1,1),(197967,197967,56639),(197967,385410,56639),(498011,317320,300043),(78615,209419,407387),(0,317320,300043),(1,141329,141329)]
def C10_9_3 : XC := ⟨⟨526739,[73899,175654,352331,207839,414202,471065,520173],[[0,265510,289501,189243,219015,288531,431780],[261229,0,332652,234459,388611,35328,64517],[237238,194087,0,263169,23957,391259,34650],[337496,292280,263570,0,99376,313841,501690],[307724,138128,502782,427363,0,406242,97538],[238208,491411,135480,212898,120497,0,383706],[94959,462222,492089,25049,429201,143033,0]],4,7,[[0,6],[2,4],[5,8],[7,10],[1],[3],[11]],[458373,353918,288029,111904,43538,397456,24370,168335,453670,0,13088,46484]⟩,(458373,353918,111904),(301454,499519,125596),86430,[0,4,1,5,1,2,0,3,2,0,3,6],9⟩
def W10_9_3 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,93626,0),(0,0,1),(1,0,1),(1,1,1),(256187,256187,162562),(256187,433113,162562),(99569,349781,370120),(162594,176958,433146),(0,349781,370120),(1,93626,93626)]
def C10_9_4 : XC := ⟨⟨526739,[417288,153778,147440,422769,483723,7595,281699],[[0,410519,213834,31810,371306,419745,374893],[116220,0,225306,171613,81548,422532,334167],[312905,301433,0,268930,386937,137119,51615],[494929,355126,257809,0,60517,519402,165482],[155433,445191,139802,466222,0,106553,388330],[106994,104207,389620,7337,420186,0,292750],[151846,192572,475124,361257,138409,233989,0]],4,7,[[0,6],[2,4],[5,8],[7,10],[1],[3],[11]],[308260,283511,390186,519054,300575,57347,409804,378679,427166,0,175212,506777]⟩,(308260,283511,519054),(374646,78891,100454),40904,[0,4,1,5,1,2,0,3,2,0,3,6],9⟩
def W10_9_4 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,58519,0),(0,0,1),(1,0,1),(1,1,1),(442135,442135,383617),(442135,468220,383617),(507284,121615,65148),(235917,405124,320521),(0,121615,65148),(1,58519,58519)]
def Gs10_10 : List Pg := [G0, G2, G7, G9]
def C10_10_0 : XC := ⟨⟨526739,[149856,2,398792,94495,373970,203440,490947],[[0,513512,462272,71902,171505,374696,280538],[13227,0,75329,105835,174212,211912,210157],[64467,451410,0,100277,303137,250338,487220],[454837,420904,426462,0,144166,342969,66231],[355234,352527,223602,382573,0,178964,19993],[152043,314827,276401,183770,347775,0,476351],[246201,316582,39519,460508,506746,50388,0]],4,7,[[0,8],[1,3],[2,6],[7,9],[4],[5],[11]],[28682,423830,51444,342078,370760,267851,27005,107258,79055,165749,0,402510]⟩,(28682,423830,342078),(506291,320921,157417),311248,[0,1,2,1,4,5,2,3,0,3,0,6],10⟩
def W10_10_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,404934,0),(0,0,1),(1,0,1),(1,1,1),(77582,77582,199388),(77582,121805,199388),(446910,177850,369327),(504054,348889,426472),(0,177850,369327),(1,404934,404934)]
def C10_10_1 : XC := ⟨⟨526739,[235210,2,445488,34679,88236,121283,215470],[[0,351602,504287,260794,105241,292042,299366],[175137,0,146535,221848,255167,265882,123153],[22452,380204,0,522518,317,68553,353531],[265945,304891,4221,0,148520,460036,303665],[421498,271572,526422,378219,0,174533,322736],[234697,260857,458186,66703,352206,0,146523],[227373,403586,173208,223074,204003,380216,0]],4,7,[[0,8],[1,3],[2,6],[7,9],[4],[5],[11]],[41194,322103,334121,179119,220313,15677,106788,428768,57413,224455,0,80992]⟩,(41194,322103,179119),(403574,117467,358238),295473,[0,1,2,1,4,5,2,3,0,3,0,6],10⟩
def W10_10_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,355073,0),(0,0,1),(1,0,1),(1,1,1),(79610,79610,251277),(79610,171666,251277),(28452,86905,475580),(72316,439834,519445),(0,86905,475580),(1,355073,355073)]
def C10_10_2 : XC := ⟨⟨526739,[123043,2,500940,218498,367259,436739,396201],[[0,238636,337715,265872,81609,502729,141418],[288103,0,268259,85719,311650,479117,205220],[189024,258480,0,320407,359581,339446,389863],[260867,441020,206332,0,338299,121161,18440],[445130,215089,167158,188440,0,333427,312145],[24010,47622,187293,405578,193312,0,375947],[385321,321519,136876,508299,214594,150792,0]],4,7,[[0,8],[1,3],[2,6],[7,9],[4],[5],[11]],[501256,146694,170542,310937,285454,432148,351909,286073,435153,324621,0,331262]⟩,(501256,146694,310937),(172498,293388,95135),159622,[0,1,2,1,4,5,2,3,0,3,0,6],10⟩
def W10_10_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,141329,0),(0,0,1),(1,0,1),(1,1,1),(197967,197967,56639),(197967,385410,56639),(498011,317320,300043),(78615,209419,407387),(0,317320,300043),(1,141329,141329)]
def C10_10_3 : XC := ⟨⟨526739,[192516,2,268719,207839,471726,246828,309127],[[0,242296,287649,387483,253269,182611,432617],[284443,0,334020,349071,309820,477897,161393],[239090,192719,0,85647,18840,366968,39276],[139256,177668,441092,0,291106,454015,40714],[273470,216919,507899,235633,0,95472,367738],[344128,48842,159771,72724,431267,0,96514],[94122,365346,487463,486025,159001,430225,0]],4,7,[[0,8],[1,3],[2,6],[7,9],[4],[5],[11]],[358270,427002,410900,181093,12624,439626,29367,244144,240333,513651,0,222447]⟩,(358270,427002,181093),(449182,327265,362186),15954,[0,1,2,1,4,5,2,3,0,3,0,6],10⟩
def W10_10_3 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,93626,0),(0,0,1),(1,0,1),(1,1,1),(256187,256187,162562),(256187,433113,162562),(99569,349781,370120),(162594,176958,433146),(0,349781,370120),(1,93626,93626)]
def C10_10_4 : XC := ⟨⟨526739,[95697,2,128209,422769,295318,152236,467742],[[0,31617,217309,150954,357092,329418,511195],[495122,0,329387,18071,151790,196964,289756],[309430,197352,0,461113,256550,149645,349035],[375785,508668,65626,0,414424,308205,213961],[169647,374949,270189,112315,0,329973,487847],[197321,329775,377094,218534,196766,0,266408],[15544,236983,177704,312778,38892,260331,0]],4,7,[[0,8],[1,3],[2,6],[7,9],[4],[5],[11]],[124044,260592,86503,40279,164323,424915,11854,514118,242078,351527,0,16279]⟩,(124044,260592,40279),(48564,521184,80558),271357,[0,1,2,1,4,5,2,3,0,3,0,6],10⟩
def W10_10_4 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,58519,0),(0,0,1),(1,0,1),(1,1,1),(442135,442135,383617),(442135,468220,383617),(507284,121615,65148),(235917,405124,320521),(0,121615,65148),(1,58519,58519)]
def Gs10_11 : List Pg := [G4]
def C10_11_0 : XC := ⟨⟨526739,[131684,62489,110100,302620,14968,427275,171760,490947],[[0,523420,242748,288419,353995,519399,372500,263272],[3319,0,147829,526671,185962,118323,244707,453469],[283991,378910,0,386931,267118,473581,287212,481850],[238320,68,139808,0,345100,479121,479,211938],[172744,340777,259621,181639,0,407257,326101,526106],[7340,408416,53158,47618,119482,0,178821,297726],[154239,282032,239527,526260,200638,347918,0,409213],[263467,73270,44889,314801,633,229013,117526,0]],3,8,[[0,5],[2,3],[4,7],[1],[6],[8],[9],[10]],[368663,39517,341460,487238,329162,368679,174959,15248,87010,191201,124229,0]⟩,(368663,39517,487238),(118557,79023,447704),368384,[0,3,1,1,2,0,4,2,5,6,7,0],11⟩
def W10_11_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,404934,0),(0,0,1),(1,0,1),(1,1,1),(77582,77582,199388),(77582,121805,199388),(446910,177850,369327),(504054,348889,426472),(0,177850,369327),(1,404934,404934)]
def C10_11_1 : XC := ⟨⟨526739,[131684,387606,404519,450991,123609,383011,345396,215470],[[0,202562,36867,219792,150618,422266,437785,359506],[324177,0,151578,108622,30639,466442,11593,241114],[489872,375161,0,523622,331725,342253,477578,408911],[306947,418117,3117,0,65595,523012,28553,380048],[376121,496100,195014,461144,0,236850,462503,401518],[104473,60297,184486,3727,289889,0,228662,494828],[88954,515146,49161,498186,64236,298077,0,248507],[167233,285625,117828,146691,125221,31911,278232,0]],3,8,[[0,5],[2,3],[4,7],[1],[6],[8],[9],[10]],[112961,366812,504663,159943,272904,112977,168412,283550,250741,242588,445747,0]⟩,(112961,366812,159943),(46964,206874,319853),189357,[0,3,1,1,2,0,4,2,5,6,7,0],11⟩
def W10_11_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,355073,0),(0,0,1),(1,0,1),(1,1,1),(79610,79610,251277),(79610,171666,251277),(28452,86905,475580),(72316,439834,519445),(0,86905,475580),(1,355073,355073)]
def C10_11_2 : XC := ⟨⟨526739,[131684,218353,323037,244753,115432,25122,58418,396201],[[0,480057,286111,478453,395508,523442,309583,461786],[46682,0,180764,286135,462709,512823,265861,62543],[240628,345975,0,232371,254899,60175,285396,337718],[48286,240604,294368,0,254818,359204,286257,496122],[131231,64030,271840,271921,0,305154,512964,74457],[3297,13916,466564,167535,221585,0,455945,363902],[217156,260878,241343,240482,13775,70794,0,325804],[64953,464196,189021,30617,452282,162837,200935,0]],3,8,[[0,5],[2,3],[4,7],[1],[6],[8],[9],[10]],[372431,38575,389956,488180,333872,372447,168165,235637,120277,119496,195477,0]⟩,(372431,38575,488180),(115731,77139,449588),409832,[0,3,1,1,2,0,4,2,5,6,7,0],11⟩
def W10_11_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,141329,0),(0,0,1),(1,0,1),(1,1,1),(197967,197967,56639),(197967,385410,56639),(498011,317320,300043),(78615,209419,407387),(0,317320,300043),(1,141329,141329)]
def C10_11_3 : XC := ⟨⟨526739,[131684,245525,208575,320214,127727,486659,520173,309127],[[0,11151,228278,108016,185164,8927,300647,70012],[515588,0,305195,192214,350976,273313,260579,331214],[298461,221544,0,486969,463848,53857,239541,410052],[418723,334525,39770,0,242226,277574,357197,286863],[341575,175763,62891,284513,0,207890,95018,75326],[517812,253426,472882,249165,318849,0,210529,328706],[226092,266160,287198,169542,431721,316210,0,139201],[456727,195525,116687,239876,451413,198033,387538,0]],3,8,[[0,5],[2,3],[4,7],[1],[6],[8],[9],[10]],[82201,374502,298179,152253,234454,82217,137879,253182,505079,480255,304292,0]⟩,(82201,374502,152253),(70034,222254,304473),377736,[0,3,1,1,2,0,4,2,5,6,7,0],11⟩
def W10_11_3 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,93626,0),(0,0,1),(1,0,1),(1,1,1),(256187,256187,162562),(256187,433113,162562),(99569,349781,370120),(162594,176958,433146),(0,349781,370120),(1,93626,93626)]
def C10_11_4 : XC := ⟨⟨526739,[131684,1215,245373,524925,401105,254012,281699,467742],[[0,81670,157759,435669,487004,519871,495194,15638],[445069,0,336966,501002,139507,14523,273426,346240],[368980,189773,0,306490,477969,2195,153631,127283],[91070,25737,220249,0,515504,488020,380695,163310],[39735,387232,48770,11235,0,512458,173996,172431],[6868,512216,524544,38719,14281,0,19196,212369],[31545,253313,373108,146044,352743,507543,0,301092],[511101,180499,399456,363429,354308,314370,225647,0]],3,8,[[0,5],[2,3],[4,7],[1],[6],[8],[9],[10]],[117174,234074,45885,292681,409855,117190,404003,265805,89943,19962,510460,0]⟩,(117174,234074,292681),(175489,468137,58590),235700,[0,3,1,1,2,0,4,2,5,6,7,0],11⟩
def W10_11_4 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,58519,0),(0,0,1),(1,0,1),(1,1,1),(442135,442135,383617),(442135,468220,383617),(507284,121615,65148),(235917,405124,320521),(0,121615,65148),(1,58519,58519)]
def rp10 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11]
def Ls10 : List (List ℕ) := [[0,1,2,3,4,5,6,7,8,9,10,11]]
def Y11 : YC where
  p := 524309
  T := [(0,1,2),(0,3,4),(0,5,11),(0,6,8),(0,9,10),(1,3,5),(1,4,6),(1,7,10),(2,3,11),(2,4,5),(2,6,10),(2,7,9),(3,6,7),(3,8,10),(4,7,11),(4,8,9),(5,6,9),(5,7,8)]
  fr := (0,1,3,6)
  W := [([(0,0,1)],[],[]),([],[(0,0,1)],[]),([(0,0,1)],[(0,1,1)],[]),([],[],[(0,0,1)]),([(0,0,1)],[],[(0,0,1)]),([],[(0,1,1)],[(0,0,-1)]),([(0,0,1)],[(0,0,1)],[(0,0,1)]),([(0,1,1)],[(0,1,1)],[(0,1,1),(0,0,-2)]),([(0,1,1),(0,0,1)],[(0,1,1),(0,0,-1)],[(0,1,1),(0,0,-1)]),([(0,2,1),(0,1,1),(0,0,-2)],[(0,2,1),(0,1,-1)],[(0,2,1),(0,1,-1),(0,0,-2)]),([(0,2,1),(0,1,1)],[(0,2,1),(0,1,-1)],[(0,2,1),(0,1,-1),(0,0,-2)]),([(0,0,1)],[(0,1,1)],[(0,0,-1)])]
  S0 := [(4,0,3,1,6,[(0,0,1)])]
  ps := none
  S1 := []
  pt := (2,0,1,3)
  S2 := [(5,1,3,2,4,[(0,0,1)]),(11,0,5,2,3,[(0,1,1)]),(7,3,6,4,11,[(0,0,1)]),(8,0,6,5,7,[(0,1,1)]),(9,2,7,4,8,[(0,0,1)]),(10,0,9,1,7,[(0,1,1),(0,0,-2)])]
  main := ⟨[([(0,0,1)],2,6,10)],[(0,2,2),(0,1,2),(0,0,-2)],[]⟩
  dg := 3
  lc := 2
  c4 := -2
  c3 := 2
  c2 := 0
  c1 := 0
  c0 := 0
  a := 1
  g := []
  rel := ⟨[],[],[]⟩
  exs := []
  sols := [((0,312031),[(1,0,0),(0,1,0),(1,312031,0),(0,0,1),(1,0,1),(0,312031,524308),(1,1,1),(312031,312031,312029),(312032,312030,312030),(524308,424557,424555),(1,424557,424555),(1,312031,524308)]),((0,212277),[(1,0,0),(0,1,0),(1,212277,0),(0,0,1),(1,0,1),(0,212277,524308),(1,1,1),(212277,212277,212275),(212278,212276,212276),(524308,99756,99754),(1,99756,99754),(1,212277,524308)])]
def HL11 : List HD := [⟨1,7,0,[12,6,8,3,5,2,4,11,1,0,10,9],[([(0,1,-2),(0,0,4)],1,2,5),([(0,1,4),(0,0,2)],1,4,11),([(0,1,4),(0,0,-8)],1,6,8),([(0,1,-4),(0,0,-2)],2,3,11),([(0,1,8),(0,0,-16)],3,4,8),([(0,1,-16),(0,0,-8)],3,6,9)],(0,1,2,7),8,[[(0,0,8)],[(0,1,4),(0,0,-8)],[],[(0,0,4)],[(0,0,-8)],[(0,0,4)],[(0,0,4)],[(0,1,-4)],[(0,1,4),(0,0,-4)],[],[],[]],[[],[],[],[],[],[],[],[],[],[],[],[]]⟩, ⟨1,7,0,[12,8,6,5,3,2,11,4,1,0,10,9],[([(0,1,2),(0,0,-4)],1,2,5),([(0,1,4),(0,0,2)],1,4,11),([(0,1,4),(0,0,-8)],1,6,8),([(0,1,-4),(0,0,-2)],2,3,11),([(0,1,-8),(0,0,-24)],3,4,8),([(0,1,-24),(0,0,-32)],3,6,9)],(0,1,2,7),8,[[(0,1,-12),(0,0,8)],[(0,1,4),(0,0,8)],[],[(0,0,-4)],[],[(0,1,-12),(0,0,-4)],[(0,0,-4)],[(0,1,4)],[(0,1,-4),(0,0,4)],[],[],[(0,1,12),(0,0,-8)]],[[],[],[],[],[],[],[],[],[],[],[],[]]⟩]
def Gs11_0 : List Pg := [G1, G3, G5, G6, G8]
def C11_0_0 : XC := ⟨⟨524309,[262162,87385,301134,393231,117992,348532],[[0,119161,297147,222434,113790,64839],[405148,0,120794,428979,41130,384580],[227162,403515,0,78740,500825,32378],[301875,95330,445569,0,80142,23483],[410519,483179,23484,444167,0,445508],[459470,139729,491931,500826,78801,0]],5,6,[[1,2],[3,4],[5,11],[6,8],[9,10],[7]],[0,524307,424556,18,18,424538,16,273679,273699,501168,501168,424538]⟩,(0,524307,18),(0,524294,3),264,[0,0,0,1,1,2,3,5,3,4,4,2],0⟩
def W11_0_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,312031,0),(0,0,1),(1,0,1),(0,312031,524308),(1,1,1),(312031,312031,312029),(312032,312030,312030),(524308,424557,424555),(1,424557,424555),(1,312031,524308)]
def C11_0_1 : XC := ⟨⟨524309,[262162,87385,267482,393231,379768,341895],[[0,119161,44448,222434,331078,173483],[405148,0,141362,428979,483167,425716],[479861,382947,0,159583,198249,412483],[301875,95330,364726,0,523608,326059],[193231,41142,326060,701,0,190021],[350826,98593,111826,198250,334288,0]],5,6,[[1,2],[3,4],[5,11],[6,8],[9,10],[7]],[0,524307,99755,18,18,99737,16,250542,250562,23133,23133,99737]⟩,(0,524307,18),(0,524294,3),264,[0,0,0,1,1,2,3,5,3,4,4,2],0⟩
def W11_0_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,212277,0),(0,0,1),(1,0,1),(0,212277,524308),(1,1,1),(212277,212277,212275),(212278,212276,212276),(524308,99756,99754),(1,99756,99754),(1,212277,524308)]
def Gs11_1 : List Pg := [G0, G2, G7, G9]
def C11_1_0 : XC := ⟨⟨524309,[262162,2,262151,513075,361912,480356,436928],[[0,333651,428980,7719,86260,135274,238322],[190658,0,333651,417590,179267,488035,47665],[95329,190658,0,200307,414797,490828,405148],[516590,106719,324002,0,434676,49500,127650],[438049,345042,109512,89633,0,227277,325163],[389035,36274,33481,474809,297032,0,134506],[285987,476644,119161,396659,199146,389803,0]],4,7,[[0,2],[3,5],[4,6],[7,10],[8],[9],[11]],[2,0,2,524305,524307,4,524307,424564,424562,399014,399018,6]⟩,(2,0,524305),(15,0,524301),524265,[0,0,0,1,2,1,2,3,4,5,3,6],1⟩
def W11_1_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,312031,0),(0,0,1),(1,0,1),(0,312031,524308),(1,1,1),(312031,312031,312029),(312032,312030,312030),(524308,424557,424555),(1,424557,424555),(1,312031,524308)]
def C11_1_1 : XC := ⟨⟨524309,[262162,2,262151,480356,162404,513075,436928],[[0,333651,428980,135274,199726,7719,238322],[190658,0,333651,488035,249712,417590,47665],[95329,190658,0,490828,181009,200307,405148],[389035,36274,33481,0,137299,474809,134506],[324583,274597,343300,387010,0,46794,318307],[516590,106719,324002,49500,477515,0,127650],[285987,476644,119161,389803,206002,396659,0]],4,7,[[0,2],[3,5],[4,6],[7,10],[8],[9],[11]],[2,0,2,524305,524307,4,524307,99763,99761,125291,125295,6]⟩,(2,0,524305),(15,0,524301),524265,[0,0,0,1,2,1,2,3,4,5,3,6],1⟩
def W11_1_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,212277,0),(0,0,1),(1,0,1),(0,212277,524308),(1,1,1),(212277,212277,212275),(212278,212276,212276),(524308,99756,99754),(1,99756,99754),(1,212277,524308)]
def Gs11_2 : List Pg := [G1, G3, G5, G6, G8]
def C11_2_0 : XC := ⟨⟨524309,[262162,170322,189336,85608,161942,185753],[[0,381066,381565,397370,69941,427982],[143243,0,287744,208284,367204,507592],[142744,236565,0,410180,62950,52387],[126939,316025,114129,0,215077,19586],[454368,157105,461359,309232,0,436737],[96327,16717,471922,504723,87572,0]],5,6,[[0,1],[3,11],[4,5],[6,10],[7,9],[8]],[99753,524307,0,324821,424574,99735,424572,248133,148400,201917,401423,199488]⟩,(99753,524307,324821),(485993,524294,125300),427243,[0,0,0,1,2,2,3,4,5,4,3,1],2⟩
def W11_2_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,312031,0),(0,0,1),(1,0,1),(0,312031,524308),(1,1,1),(312031,312031,312029),(312032,312030,312030),(524308,424557,424555),(1,424557,424555),(1,312031,524308)]
def C11_2_1 : XC := ⟨⟨524309,[262162,22845,122893,423930,94838,338549],[[0,479219,283412,157165,21900,296285],[45090,0,521390,305559,212912,267826],[240897,2919,0,157141,373006,16209],[367144,218750,367168,0,292959,441365],[502409,311397,151303,231350,0,482250],[228024,256483,508100,82944,42059,0]],5,6,[[0,1],[3,11],[4,5],[6,10],[7,9],[8]],[424554,524307,0,199528,99773,424536,99771,276074,375849,322406,122896,324781]⟩,(424554,524307,199528),(38301,524294,399023),97638,[0,0,0,1,2,2,3,4,5,4,3,1],2⟩
def W11_2_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,212277,0),(0,0,1),(1,0,1),(0,212277,524308),(1,1,1),(212277,212277,212275),(212278,212276,212276),(524308,99756,99754),(1,99756,99754),(1,212277,524308)]
def Gs11_3 : List Pg := [G1, G3, G5, G6, G8]
def C11_3_0 : XC := ⟨⟨524309,[87385,2,170322,486858,81622,475825],[[0,47665,92064,95327,435514,184125],[476644,0,101374,254210,480441,472847],[432245,422935,0,76875,495871,244686],[428982,270099,447434,0,279325,96612],[88795,43868,28438,244984,0,328486],[340184,51462,279623,427697,195823,0]],5,6,[[0,4],[1,5],[2,11],[6,7],[8,10],[9]],[524291,4,199488,0,524291,199506,524295,350347,350325,125319,125283,199488]⟩,(524291,4,0),(524306,8,0),524177,[0,1,2,0,0,1,3,3,4,5,4,2],3⟩
def W11_3_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,312031,0),(0,0,1),(1,0,1),(0,312031,524308),(1,1,1),(312031,312031,312029),(312032,312030,312030),(524308,424557,424555),(1,424557,424555),(1,312031,524308)]
def C11_3_1 : XC := ⟨⟨524309,[87385,2,22845,486858,442658,242022],[[0,47665,50928,95327,517786,101853],[476644,0,25730,254210,107420,321559],[473381,498579,0,479205,282651,517953],[428982,270099,45104,0,78160,419756],[6523,416889,241658,446149,0,211706],[422456,202750,6356,104553,312603,0]],5,6,[[0,4],[1,5],[2,11],[6,7],[8,10],[9]],[524291,4,324781,0,524291,324799,524295,173976,173954,399042,399006,324781]⟩,(524291,4,0),(524306,8,0),524177,[0,1,2,0,0,1,3,3,4,5,4,2],3⟩
def W11_3_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,212277,0),(0,0,1),(1,0,1),(0,212277,524308),(1,1,1),(212277,212277,212275),(212278,212276,212276),(524308,99756,99754),(1,99756,99754),(1,212277,524308)]
def Gs11_4 : List Pg := [G1, G3, G5, G6, G8]
def C11_4_0 : XC := ⟨⟨524309,[87385,262151,189336,254895,139417,92231],[[0,238322,193923,149524,422444,171055],[285987,0,117650,463973,42937,502182],[330386,406659,0,254113,466783,186220],[374785,60336,270196,0,282922,66699],[101865,481372,57526,241387,0,486652],[353254,22127,338089,457610,37657,0]],5,6,[[0,3],[1,6],[2,5],[7,11],[8,9],[10]],[524291,2,99735,18,0,99735,2,99717,99715,102178,102142,99717]⟩,(524291,2,18),(524306,524302,3),132,[0,1,2,0,0,2,1,3,4,4,5,3],4⟩
def W11_4_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,312031,0),(0,0,1),(1,0,1),(0,312031,524308),(1,1,1),(312031,312031,312029),(312032,312030,312030),(524308,424557,424555),(1,424557,424555),(1,312031,524308)]
def C11_4_1 : XC := ⟨⟨524309,[87385,262151,122893,167935,395959,278621],[[0,238322,235059,231796,340172,448548],[285987,0,136561,211274,314547,268394],[289250,387748,0,190752,73422,290419],[292513,313035,333557,0,447922,108063],[184137,209762,450887,76387,0,291887],[75761,255915,233890,416246,232422,0]],5,6,[[0,3],[1,6],[2,5],[7,11],[8,9],[10]],[524291,2,424536,18,0,424536,2,424518,424516,422175,422139,424518]⟩,(524291,2,18),(524306,524302,3),132,[0,1,2,0,0,2,1,3,4,4,5,3],4⟩
def W11_4_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,212277,0),(0,0,1),(1,0,1),(0,212277,524308),(1,1,1),(212277,212277,212275),(212278,212276,212276),(524308,99756,99754),(1,99756,99754),(1,212277,524308)]
def Gs11_5 : List Pg := [G1, G3, G5, G6, G8]
def C11_5_0 : XC := ⟨⟨524309,[301134,2,189336,177243,418990,66130],[[0,27226,255495,104497,172268,474264],[497083,0,224709,261023,188395,208834],[268814,299600,0,96468,502732,351521],[419812,263286,427841,0,83409,341549],[352041,335914,21577,440900,0,170682],[50045,315475,172788,182760,353627,0]],5,6,[[0,11],[1,3],[2,4],[6,9],[7,8],[10]],[99771,524305,424574,324803,424574,0,424570,148416,48685,99739,299281,99771]⟩,(99771,524305,324803),(485996,524301,125297),427111,[0,1,2,1,2,0,3,4,4,3,5,0],5⟩
def W11_5_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,312031,0),(0,0,1),(1,0,1),(0,312031,524308),(1,1,1),(312031,312031,312029),(312032,312030,312030),(524308,424557,424555),(1,424557,424555),(1,312031,524308)]
def C11_5_1 : XC := ⟨⟨524309,[267482,2,122893,347065,253407,152884],[[0,332425,433469,73162,395383,67379],[191884,0,334264,159290,509238,224478],[90840,190045,0,258845,121245,164123],[451147,365019,265464,0,53087,408083],[128926,15071,403064,471222,0,152140],[456930,299831,360186,116226,372169,0]],5,6,[[0,11],[1,3],[2,4],[6,9],[7,8],[10]],[424572,524305,99773,199510,99773,0,99769,375865,475642,424540,225066,424572]⟩,(424572,524305,199510),(38304,524301,399020),97506,[0,1,2,1,2,0,3,4,4,3,5,0],5⟩
def W11_5_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,212277,0),(0,0,1),(1,0,1),(0,212277,524308),(1,1,1),(212277,212277,212275),(212278,212276,212276),(524308,99756,99754),(1,99756,99754),(1,212277,524308)]
def Gs11_6 : List Pg := [G1, G3, G5, G6, G8]
def C11_6_0 : XC := ⟨⟨524309,[393231,262151,85608,486858,177243,227461],[[0,142993,478749,47667,49766,480848],[381316,0,390965,71497,81146,231231],[45560,133344,0,75345,511870,17346],[476642,452812,448964,0,480490,445116],[474543,443163,12439,43819,0,505923],[43461,293078,506963,79193,18386,0]],5,6,[[0,8],[1,4],[2,10],[3,7],[5,9],[11]],[524293,2,99737,14,524307,99739,0,524281,524277,501192,501160,99723]⟩,(524293,2,14),(12,524302,524304),88,[0,1,2,3,1,4,0,3,0,4,2,5],6⟩
def W11_6_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,312031,0),(0,0,1),(1,0,1),(0,312031,524308),(1,1,1),(312031,312031,312029),(312032,312030,312030),(524308,424557,424555),(1,424557,424555),(1,312031,524308)]
def C11_6_1 : XC := ⟨⟨524309,[393231,262151,423930,486858,347065,257359],[[0,142993,236220,47667,331546,520099],[381316,0,157177,71497,371667,114337],[288089,367132,0,520468,441425,149495],[476642,452812,3841,0,401304,79179],[192763,152642,82884,123005,0,232884],[4210,409972,374814,445130,291425,0]],5,6,[[0,8],[1,4],[2,10],[3,7],[5,9],[11]],[524293,2,424538,14,524307,424540,0,524281,524277,23157,23125,424524]⟩,(524293,2,14),(12,524302,524304),88,[0,1,2,3,1,4,0,3,0,4,2,5],6⟩
def W11_6_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,212277,0),(0,0,1),(1,0,1),(0,212277,524308),(1,1,1),(212277,212277,212275),(212278,212276,212276),(524308,99756,99754),(1,99756,99754),(1,212277,524308)]
def Gs11_7 : List Pg := [G1, G3, G5, G6, G8]
def C11_7_0 : XC := ⟨⟨524309,[513075,161942,486858,254895,418990,348532],[[0,405103,405916,446873,487830,488643],[119206,0,429746,46924,369116,83065],[118393,94563,0,498173,308283,43055],[77436,477385,26136,0,128736,201796],[36479,155193,216026,395573,0,291191],[35666,441244,481254,322513,233118,0]],5,6,[[1,10],[2,9],[3,6],[4,11],[5,8],[0]],[250630,99745,276176,173962,424592,375893,28,0,324847,496266,473217,102214]⟩,(250630,99745,173962),(74215,437312,12772),194924,[5,0,1,2,3,4,2,0,4,1,0,3],7⟩
def W11_7_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,312031,0),(0,0,1),(1,0,1),(0,312031,524308),(1,1,1),(312031,312031,312029),(312032,312030,312030),(524308,424557,424555),(1,424557,424555),(1,312031,524308)]
def C11_7_1 : XC := ⟨⟨524309,[480356,94838,486858,167935,253407,341895],[[0,347993,285217,411085,12644,474177],[176316,0,309047,382044,465030,279180],[239092,215262,0,335961,25372,242940],[113224,142265,188348,0,38100,84183],[511665,59279,498937,486209,0,376102],[50132,245129,281369,440126,148207,0]],5,6,[[1,10],[2,9],[3,6],[4,11],[5,8],[0]],[273767,424546,248235,350333,99791,148444,28,0,199554,27839,51064,422211]⟩,(273767,424546,350333),(450094,86972,511542),329825,[5,0,1,2,3,4,2,0,4,1,0,3],7⟩
def W11_7_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,212277,0),(0,0,1),(1,0,1),(0,212277,524308),(1,1,1),(212277,212277,212275),(212278,212276,212276),(524308,99756,99754),(1,99756,99754),(1,212277,524308)]
def Gs11_8 : List Pg := [G0, G2, G7, G9]
def C11_8_0 : XC := ⟨⟨524309,[393231,81622,139417,418990,361912,185753,486754],[[0,507081,207888,361026,514164,368109,440087],[17228,0,315166,402558,37208,98290,321496],[316421,209143,0,286965,301693,335331,277510],[163283,121751,237344,0,89222,278876,172286],[10145,487101,222616,435087,0,156865,149256],[156200,426019,188978,245433,367444,0,352115],[84222,202813,246799,352023,375053,172194,0]],4,7,[[0,6],[3,10],[4,9],[5,7],[1],[2],[11]],[250610,99747,375909,173984,424594,475624,32,199462,0,199430,176341,201925]⟩,(250610,99747,173984),(74197,437305,12783),195100,[0,4,5,1,2,3,0,3,0,2,1,6],8⟩
def W11_8_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,312031,0),(0,0,1),(1,0,1),(0,312031,524308),(1,1,1),(312031,312031,312029),(312032,312030,312030),(524308,424557,424555),(1,424557,424555),(1,312031,524308)]
def C11_8_1 : XC := ⟨⟨524309,[393231,442658,395959,253407,162404,338549,468949],[[0,82454,108206,469341,306167,168745,357671],[441855,0,224189,148094,160976,326927,263022],[416103,300120,0,321389,368746,247944,143314],[54968,376215,202920,0,431325,405982,313140],[218142,363333,155563,92984,0,198109,427734],[355564,197382,276365,118327,326200,0,118255],[166638,261287,380995,211169,96575,406054,0]],4,7,[[0,6],[3,10],[4,9],[5,7],[1],[2],[11]],[273747,424548,148460,350355,99793,48667,32,324755,0,324723,347908,322414]⟩,(273747,424548,350355),(450076,86965,511553),330001,[0,4,5,1,2,3,0,3,0,2,1,6],8⟩
def W11_8_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,212277,0),(0,0,1),(1,0,1),(0,212277,524308),(1,1,1),(212277,212277,212275),(212278,212276,212276),(524308,99756,99754),(1,99756,99754),(1,212277,524308)]
def Gs11_9 : List Pg := [G0, G2, G7, G9]
def C11_9_0 : XC := ⟨⟨524309,[117992,161942,139417,177243,480356,475825,322603],[[0,315671,348381,424661,428684,93668,210704],[208638,0,430364,318574,208020,98084,513693],[175928,93945,0,408971,255418,401051,405011],[99648,205735,115338,0,333888,315010,514682],[95625,316289,268891,190421,0,138512,32691],[430641,426225,123258,209299,385797,0,295340],[313605,10616,119298,9627,491618,228969,0]],4,7,[[0,10],[2,7],[4,8],[5,6],[1],[3],[11]],[23141,125295,322392,398990,422131,424570,23117,28043,324879,0,46282,447711]⟩,(23141,125295,398990),(375909,250601,273704),254155,[0,4,1,5,2,3,3,1,2,0,0,6],9⟩
def W11_9_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,312031,0),(0,0,1),(1,0,1),(0,312031,524308),(1,1,1),(312031,312031,312029),(312032,312030,312030),(524308,424557,424555),(1,424557,424555),(1,312031,524308)]
def C11_9_1 : XC := ⟨⟨524309,[379768,94838,395959,347065,513075,242022,341702],[[0,208614,509672,242635,286286,96921,218244],[315695,0,201205,420213,423537,319019,523126],[14637,323104,0,484729,334433,99387,292058],[281674,104096,39580,0,464494,316553,69217],[238023,100772,189876,59815,0,4478,479699],[427388,205290,424922,207756,519831,0,514899],[306065,1183,232251,455092,44610,9410,0]],4,7,[[0,10],[2,7],[4,8],[5,6],[1],[3],[11]],[501176,399018,201903,125267,102134,99769,501152,496470,199586,0,478043,76636]⟩,(501176,399018,125267),(148460,273738,250567),269450,[0,4,1,5,2,3,3,1,2,0,0,6],9⟩
def W11_9_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,212277,0),(0,0,1),(1,0,1),(0,212277,524308),(1,1,1),(212277,212277,212275),(212278,212276,212276),(524308,99756,99754),(1,99756,99754),(1,212277,524308)]
def Gs11_10 : List Pg := [G0, G2, G7, G9]
def C11_10_0 : XC := ⟨⟨524309,[117992,513075,85608,81622,92231,66130,401155],[[0,296601,347073,36458,405591,405328,308144],[227708,0,34179,138604,151422,373090,441245],[177236,490130,0,512076,155084,155290,300867],[487851,385705,12233,0,288323,211761,436797],[118718,372887,369225,235986,0,344042,371056],[118981,151219,369019,312548,180267,0,175452],[216165,83064,223442,87512,153253,348857,0]],4,7,[[0,9],[1,7],[2,6],[3,8],[4],[5],[11]],[23141,125291,122886,399026,422167,225028,23149,51092,347968,478027,0,248169]⟩,(23141,125291,399026),(375909,250571,273710),254683,[0,1,2,3,4,5,2,1,3,0,0,6],10⟩
def W11_10_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,312031,0),(0,0,1),(1,0,1),(0,312031,524308),(1,1,1),(312031,312031,312029),(312032,312030,312030),(524308,424557,424555),(1,424557,424555),(1,312031,524308)]
def C11_10_1 : XC := ⟨⟨524309,[379768,480356,423930,442658,278621,152884,512154],[[0,144296,379810,428276,178317,202392,323399],[380013,0,269681,427411,387781,139302,151581],[144499,254628,0,405466,29620,517970,479636],[96033,96898,118843,0,51278,163598,141134],[345992,136528,494689,473031,0,347093,53454],[321917,385007,6339,360711,177216,0,491854],[200910,372728,44673,383175,470855,32455,0]],4,7,[[0,9],[1,7],[2,6],[3,8],[4],[5],[11]],[501176,399014,401413,125303,102170,299243,501184,473245,176401,46266,0,276110]⟩,(501176,399014,125303),(148460,273708,250573),269978,[0,1,2,3,4,5,2,1,3,0,0,6],10⟩
def W11_10_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,212277,0),(0,0,1),(1,0,1),(0,212277,524308),(1,1,1),(212277,212277,212275),(212278,212276,212276),(524308,99756,99754),(1,99756,99754),(1,212277,524308)]
def Gs11_11 : List Pg := [G4]
def C11_11_0 : XC := ⟨⟨524309,[301134,170322,254895,436928,227461,486754,322603,401155],[[0,191736,90985,292487,350576,27769,32896,499116],[332573,0,382409,282737,390495,259230,274651,136051],[433324,141900,0,287612,130093,275805,508690,471007],[231822,241572,236697,0,372288,96231,367413,507879],[173733,133814,394216,152021,0,372504,415928,434135],[496540,265079,248504,428078,151805,0,462309,281654],[491413,249658,15619,156896,108381,62000,0,442898],[25193,388258,53302,16430,90174,242655,81411,0]],3,8,[[0,5],[2,3],[4,7],[1],[6],[8],[9],[10]],[99771,524303,324821,324821,424592,424538,424586,422095,322384,76598,276140,0]⟩,(99771,524303,324821),(485996,524286,125300),427375,[0,3,1,1,2,0,4,2,5,6,7,0],11⟩
def W11_11_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,312031,0),(0,0,1),(1,0,1),(0,312031,524308),(1,1,1),(312031,312031,312029),(312032,312030,312030),(524308,424557,424555),(1,424557,424555),(1,312031,524308)]
def C11_11_1 : XC := ⟨⟨524309,[267482,22845,167935,436928,257359,468949,341702,512154],[[0,66401,175184,481927,199976,506719,457135,214777],[457908,0,203490,188017,406408,240979,509408,278468],[349125,320819,0,334972,269161,283314,255008,39912],[42382,336292,189337,0,165945,65774,18990,142553],[324333,117901,255148,358364,0,289179,221117,461580],[17590,283330,240995,458535,235130,0,500217,325665],[67174,14901,269301,505319,303192,24092,0,389356],[309532,245841,484397,381756,62729,198644,134953,0]],3,8,[[0,5],[2,3],[4,7],[1],[6],[8],[9],[10]],[424572,524303,199528,199528,99791,99737,99785,102098,201895,447673,248199,0]⟩,(424572,524303,199528),(38304,524286,399023),97770,[0,3,1,1,2,0,4,2,5,6,7,0],11⟩
def W11_11_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,212277,0),(0,0,1),(1,0,1),(0,212277,524308),(1,1,1),(212277,212277,212275),(212278,212276,212276),(524308,99756,99754),(1,99756,99754),(1,212277,524308)]
def rp11 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11]
def Ls11 : List (List ℕ) := [[0,1,2,3,4,5,6,7,8,9,10,11]]
def Y12 : YC where
  p := 524351
  T := [(0,1,6),(0,2,9),(0,3,10),(0,4,8),(0,5,11),(1,2,4),(1,3,5),(1,7,10),(2,3,11),(2,5,7),(2,6,10),(3,4,6),(3,7,8),(4,5,9),(4,7,11),(5,6,8),(6,7,9),(8,9,10)]
  fr := (0,1,2,3)
  W := [([(0,0,1)],[],[]),([],[(0,0,1)],[]),([],[],[(0,0,1)]),([(0,0,1)],[(0,0,1)],[(0,0,1)]),([],[(0,0,1)],[(1,0,1)]),([(0,1,1)],[(0,1,1),(0,0,1)],[(0,1,1)]),([(1,0,1)],[(1,0,1),(0,0,-1)],[]),([(1,1,-1)],[(1,1,-1),(1,0,-1)],[(1,1,-1),(0,1,1)]),([(2,0,1),(0,1,1)],[(1,0,1),(0,1,1)],[(2,0,1),(1,1,1)]),([(0,1,1)],[],[(1,1,-1),(1,0,-1),(0,1,1)]),([(1,0,-1)],[(1,0,-1),(0,0,1)],[(1,0,-1),(0,0,1)]),([(0,1,-1),(0,0,-1)],[(0,1,-1),(0,0,-1)],[(0,1,-1)])]
  S0 := []
  ps := some (4,1,2,0)
  S1 := [(6,0,1,3,4,[(0,0,1)]),(10,0,3,2,6,[(0,0,1)])]
  pt := (5,1,3,0)
  S2 := [(7,1,10,2,5,[(0,0,1)]),(8,0,4,3,7,[(0,0,1)]),(9,0,2,4,5,[(0,0,1)]),(11,0,5,2,3,[(0,0,1)])]
  main := ⟨[([(1,1,1),(1,0,1),(0,3,-2),(0,2,-4),(0,1,-3)],6,7,9),([(2,1,1),(2,0,1),(1,3,-2),(1,2,-4),(1,1,-2),(0,3,-2),(0,2,-2),(0,1,-1)],4,7,11)],[(0,3,4),(0,2,8),(0,1,6),(0,0,1)],[((0,1,5),[(0,1,1)],[(0,0,1)]),((0,1,5),[(0,1,1)],[(0,0,1)])]⟩
  dg := 2
  lc := 4
  c4 := -8
  c3 := -6
  c2 := -1
  c1 := 0
  c0 := 0
  a := 1
  g := [(0,2,-2),(0,1,-2)]
  rel := ⟨[([(0,1,-1),(0,0,-1)],6,7,9),([(1,1,-1),(1,0,-1),(0,1,-1)],4,7,11)],[(1,0,1),(0,2,2),(0,1,2)],[((0,1,5),[(0,1,1)],[(0,0,1)])]⟩
  exs := []
  sols := [((170725,280214),[(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,170725),(280214,280215,280214),(170725,170724,0),(152686,506312,432900),(206802,450939,298253),(280214,0,262175),(353626,353627,353627),(244136,244136,244137)]),((172325,163117),[(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,172325),(163117,163118,163117),(172325,172324,0),(271383,99058,434500),(498559,335442,64059),(163117,0,262175),(352026,352027,352027),(361233,361233,361234)]),((181303,81018),[(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,181303),(81018,81019,81018),(181303,181302,0),(362460,181157,443478),(343339,262321,424212),(81018,0,262175),(343048,343049,343049),(443332,443332,443333)])]
def HL12 : List HD := []
def Gs12_0 : List Pg := [G1, G3, G5, G6, G8]
def C12_0_0 : XC := ⟨⟨524351,[262183,87392,131087,50707,356775,452348],[[0,23834,79447,217825,115306,162212],[500517,0,190672,314825,438978,27225],[444904,333679,0,362251,347965,432465],[306526,209526,162100,0,256952,511536],[409045,85373,176386,267399,0,257438],[362139,497126,91886,12815,266913,0]],5,6,[[1,6],[2,9],[3,10],[4,8],[5,11],[7]],[0,524349,18,16,451293,288614,182903,487364,271868,524342,414522,235737]⟩,(0,524349,18),(0,524336,3),264,[0,0,1,2,3,4,0,5,3,1,2,4],0⟩
def W12_0_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,170725),(280214,280215,280214),(170725,170724,0),(152686,506312,432900),(206802,450939,298253),(280214,0,262175),(353626,353627,353627),(244136,244136,244137)]
def C12_0_1 : XC := ⟨⟨524351,[262183,87392,131087,224524,290510,444462],[[0,23834,79447,134781,74783,79168],[500517,0,190672,74520,482719,505318],[444904,333679,0,319228,64278,184431],[389570,449831,205123,0,170188,390754],[449568,41632,460073,354163,0,496017],[445183,19033,339920,133597,28334,0]],5,6,[[1,6],[2,9],[3,10],[4,8],[5,11],[7]],[0,524349,18,16,480093,512466,179703,281970,482178,524342,388922,11885]⟩,(0,524349,18),(0,524336,3),264,[0,0,1,2,3,4,0,5,3,1,2,4],0⟩
def W12_0_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,172325),(163117,163118,163117),(172325,172324,0),(271383,99058,434500),(498559,335442,64059),(163117,0,262175),(352026,352027,352027),(361233,361233,361234)]
def C12_0_2 : XC := ⟨⟨524351,[262183,87392,131087,316601,330708,197094],[[0,23834,79447,465699,238925,410086],[500517,0,190672,492516,270009,230151],[444904,333679,0,17657,175668,193465],[58652,31835,506694,0,81327,368867],[285426,254342,348683,443024,0,152246],[114265,294200,330886,155484,372105,0]],5,6,[[1,6],[2,9],[3,10],[4,8],[5,11],[7]],[0,524349,18,16,117346,247584,161747,279376,294611,524342,245274,276767]⟩,(0,524349,18),(0,524336,3),264,[0,0,1,2,3,4,0,5,3,1,2,4],0⟩
def W12_0_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,181303),(81018,81019,81018),(181303,181302,0),(362460,181157,443478),(343339,262321,424212),(81018,0,262175),(343048,343049,343049),(443332,443332,443333)]
def Gs12_1 : List Pg := [G0, G2, G7, G9]
def C12_1_0 : XC := ⟨⟨524351,[262183,2,262172,331084,198431,42743,175645],[[0,381346,190673,521071,215154,330398,405827],[143005,0,381346,317971,87483,48962,66510],[333678,143005,0,32148,445642,115244,308204],[3280,206380,492203,0,253675,164206,331277],[309197,436868,78709,270676,0,358159,441761],[193953,475389,409107,360145,166192,0,364235],[118524,457841,216147,193074,82590,160116,0]],4,7,[[0,6],[2,4],[3,5],[7,10],[8],[9],[11]],[2,0,524347,524349,365802,488274,341450,146825,269294,36079,341446,36075]⟩,(2,0,524347),(15,0,524343),524307,[0,0,1,2,1,2,0,3,4,5,3,6],1⟩
def W12_1_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,170725),(280214,280215,280214),(170725,170724,0),(152686,506312,432900),(206802,450939,298253),(280214,0,262175),(353626,353627,353627),(244136,244136,244137)]
def C12_1_1 : XC := ⟨⟨524351,[262183,2,262172,117908,483417,60343,459371],[[0,381346,190673,304020,496367,113347,162689],[143005,0,381346,422319,139657,87037,351356],[333678,143005,0,461017,254678,141331,461854],[220331,102032,63334,0,24636,228368,55297],[27984,384694,269673,499715,0,115021,136572],[411004,437314,383020,295983,409330,0,223325],[361662,172995,62497,469054,387779,301026,0]],4,7,[[0,6],[2,4],[3,5],[7,10],[8],[9],[11]],[2,0,524347,524349,359402,198117,344650,377819,216531,326236,344646,326232]⟩,(2,0,524347),(15,0,524343),524307,[0,0,1,2,1,2,0,3,4,5,3,6],1⟩
def W12_1_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,172325),(163117,163118,163117),(172325,172324,0),(271383,99058,434500),(498559,335442,64059),(163117,0,262175),(352026,352027,352027),(361233,361233,361234)]
def C12_1_2 : XC := ⟨⟨524351,[262183,2,262172,112821,104679,159101,41130],[[0,381346,190673,128274,432517,461952,98839],[143005,0,381346,499086,440216,483688,249490],[333678,143005,0,317196,491387,29435,373981],[396077,25265,207155,0,389045,513123,90109],[91834,84135,32964,135306,0,51171,232030],[62399,40663,494916,11228,473180,0,62462],[425512,274861,150370,434242,292321,461889,0]],4,7,[[0,6],[2,4],[3,5],[7,10],[8],[9],[11]],[2,0,524347,524349,323490,362315,362606,524061,38532,162038,362602,162034]⟩,(2,0,524347),(15,0,524343),524307,[0,0,1,2,1,2,0,3,4,5,3,6],1⟩
def W12_1_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,181303),(81018,81019,81018),(181303,181302,0),(362460,181157,443478),(343339,262321,424212),(81018,0,262175),(343048,343049,343049),(443332,443332,443333)]
def Gs12_2 : List Pg := [G1, G3, G5, G6, G8]
def C12_2_0 : XC := ⟨⟨524351,[87392,2,486897,257956,455689,329847],[[0,429015,333676,305937,326897,203819],[95336,0,15889,302761,37014,159325],[190675,508462,0,441954,396506,375446],[218414,221590,82397,0,508045,467555],[197454,487337,127845,16306,0,308993],[320532,365026,148905,56796,215358,0]],5,6,[[0,9],[1,4],[3,11],[5,7],[6,10],[8]],[524333,4,0,524337,4,271816,231601,325602,178724,199658,292750,252553]⟩,(524333,4,0),(524348,8,0),524219,[0,1,0,2,1,3,4,3,5,0,4,2],2⟩
def W12_2_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,170725),(280214,280215,280214),(170725,170724,0),(152686,506312,432900),(206802,450939,298253),(280214,0,262175),(353626,353627,353627),(244136,244136,244137)]
def C12_2_1 : XC := ⟨⟨524351,[87392,2,486897,421529,42536,233089],[[0,429015,333676,393419,419413,383817],[95336,0,15889,502928,177015,521584],[190675,508462,0,155032,33425,325953],[130932,21423,369319,0,32087,192864],[104938,347336,490926,492264,0,103600],[140534,2767,198398,331487,420751,0]],5,6,[[0,9],[1,4],[3,11],[5,7],[6,10],[8]],[524333,4,0,524337,4,338121,209201,230497,232971,210000,315150,186248]⟩,(524333,4,0),(524348,8,0),524219,[0,1,0,2,1,3,4,3,5,0,4,2],2⟩
def W12_2_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,172325),(163117,163118,163117),(172325,172324,0),(271383,99058,434500),(498559,335442,64059),(163117,0,262175),(352026,352027,352027),(361233,361233,361234)]
def C12_2_2 : XC := ⟨⟨524351,[87392,2,486897,142824,116354,234123],[[0,429015,333676,492350,445396,508731],[95336,0,15889,243011,151426,129450],[190675,508462,0,292826,459881,77190],[32001,281340,231525,0,492676,181710],[78955,372925,64470,31675,0,111750],[15620,394901,447161,342641,412601,0]],5,6,[[0,9],[1,4],[3,11],[5,7],[6,10],[8]],[524333,4,0,524337,4,438805,83509,492560,112692,114729,440842,85564]⟩,(524333,4,0),(524348,8,0),524219,[0,1,0,2,1,3,4,3,5,0,4,2],2⟩
def W12_2_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,181303),(81018,81019,81018),(181303,181302,0),(362460,181157,443478),(343339,262321,424212),(81018,0,262175),(343048,343049,343049),(443332,443332,443333)]
def Gs12_3 : List Pg := [G1, G3, G5, G6, G8]
def C12_3_0 : XC := ⟨⟨524351,[131087,262172,486897,40097,87863,332664],[[0,238341,429017,514733,411666,486300],[286010,0,119171,176793,478323,395227],[95334,405180,0,48763,451751,343628],[9618,347558,475588,0,311684,178588],[112685,46028,72600,212667,0,252752],[38051,129124,180723,345763,271599,0]],5,6,[[0,10],[1,5],[2,11],[4,6],[7,8],[9]],[524335,2,14,0,292748,2,231603,435440,195535,235728,16,14]⟩,(524335,2,14),(12,524344,524346),88,[0,1,2,0,3,1,3,4,4,5,0,2],3⟩
def W12_3_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,170725),(280214,280215,280214),(170725,170724,0),(152686,506312,432900),(206802,450939,298253),(280214,0,262175),(353626,353627,353627),(244136,244136,244137)]
def C12_3_1 : XC := ⟨⟨524351,[131087,262172,486897,464790,298576,274725],[[0,238341,429017,385664,101233,91018],[286010,0,119171,452012,324673,120008],[95334,405180,0,331209,169305,438138],[138687,72339,193142,0,141566,105513],[423118,199678,355046,382785,0,450857],[433333,404343,86213,418838,73494,0]],5,6,[[0,10],[1,5],[2,11],[4,6],[7,8],[9]],[524335,2,14,0,315148,2,209203,365935,407329,11876,16,14]⟩,(524335,2,14),(12,524344,524346),88,[0,1,2,0,3,1,3,4,4,5,0,2],3⟩
def W12_3_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,172325),(163117,163118,163117),(172325,172324,0),(271383,99058,434500),(498559,335442,64059),(163117,0,262175),(352026,352027,352027),(361233,361233,361234)]
def C12_3_2 : XC := ⟨⟨524351,[131087,262172,486897,521235,172905,69249],[[0,238341,429017,5302,11448,471380],[286010,0,119171,396064,412546,175956],[95334,405180,0,215876,284638,433774],[519049,128287,308475,0,190275,323668],[512903,111805,239713,334076,0,82915],[52971,348395,90577,200683,441436,0]],5,6,[[0,10],[1,5],[2,11],[4,6],[7,8],[9]],[524335,2,14,0,440840,2,83511,247295,445835,276758,16,14]⟩,(524335,2,14),(12,524344,524346),88,[0,1,2,0,3,1,3,4,4,5,0,2],3⟩
def W12_3_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,181303),(81018,81019,81018),(181303,181302,0),(362460,181157,443478),(343339,262321,424212),(81018,0,262175),(343048,343049,343049),(443332,443332,443333)]
def Gs12_4 : List Pg := [G1, G3, G5, G6, G8]
def C12_4_0 : XC := ⟨⟨524351,[50707,2,40097,73805,218958,197662],[[0,490649,260001,121156,196946,358823],[33702,0,170128,392551,421627,230021],[264350,354223,0,53776,47111,345260],[403195,131800,470575,0,358791,243584],[327405,102724,477240,165560,0,69705],[165528,294330,179091,280767,454646,0]],5,6,[[0,8],[1,2],[3,6],[5,9],[7,11],[10]],[73058,158549,524347,231603,0,162672,161967,1361,415153,162672,520929,288621]⟩,(73058,158549,524347),(12191,317098,524343),11349,[0,1,1,2,0,3,2,4,0,3,5,4],4⟩
def W12_4_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,170725),(280214,280215,280214),(170725,170724,0),(152686,506312,432900),(206802,450939,298253),(280214,0,262175),(353626,353627,353627),(244136,244136,244137)]
def C12_4_1 : XC := ⟨⟨524351,[224524,2,464790,367949,405921,335982],[[0,89953,262708,308008,441549,181061],[434398,0,478477,333588,390319,365677],[261643,45874,0,389469,415934,185038],[216343,190763,134882,0,488296,361700],[82802,134032,108417,36055,0,328575],[343290,158674,339313,162651,195776,0]],5,6,[[0,8],[1,2],[3,6],[5,9],[7,11],[10]],[44258,164949,524347,209203,0,491971,202672,136392,9791,491971,486624,512473]⟩,(44258,164949,524347),(7391,329898,524343),324500,[0,1,1,2,0,3,2,4,0,3,5,4],4⟩
def W12_4_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,172325),(163117,163118,163117),(172325,172324,0),(271383,99058,434500),(498559,335442,64059),(163117,0,262175),(352026,352027,352027),(361233,361233,361234)]
def C12_4_2 : XC := ⟨⟨524351,[316601,2,521235,6621,325348,85591],[[0,440862,15259,279059,342114,181951],[83489,0,11940,281703,155038,153374],[509092,512411,0,108349,248576,198351],[245292,242648,416002,0,521676,136974],[182237,369313,275775,2675,0,214596],[342400,370977,326000,387377,309755,0]],5,6,[[0,8],[1,2],[3,6],[5,9],[7,11],[10]],[407005,200861,524347,83511,0,394106,159708,386580,99493,394106,41149,247591]⟩,(407005,200861,524347),(504808,401722,524343),188106,[0,1,1,2,0,3,2,4,0,3,5,4],4⟩
def W12_4_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,181303),(81018,81019,81018),(181303,181302,0),(362460,181157,443478),(343339,262321,424212),(81018,0,262175),(343048,343049,343049),(443332,443332,443333)]
def Gs12_5 : List Pg := [G1, G3, G5, G6, G8]
def C12_5_0 : XC := ⟨⟨524351,[356775,262172,257956,73805,244322,252140],[[0,504791,190306,421899,427942,162745],[19560,0,510297,31564,117531,65178],[334045,14054,0,124921,223178,211237],[102452,492787,399430,0,75908,49364],[96409,406820,301173,448443,0,276126],[361606,459173,313114,474987,248225,0]],5,6,[[0,11],[1,3],[2,7],[4,9],[6,8],[10]],[235737,36077,252535,524349,361679,0,345573,53285,380390,253348,105711,288614]⟩,(235737,36077,252535),(216477,135906,171975),14291,[0,1,2,1,3,0,4,2,4,3,5,0],5⟩
def W12_5_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,170725),(280214,280215,280214),(170725,170724,0),(152686,506312,432900),(206802,450939,298253),(280214,0,262175),(353626,353627,353627),(244136,244136,244137)]
def C12_5_1 : XC := ⟨⟨524351,[290510,262172,421529,367949,267849,305908],[[0,409315,198300,400527,387600,131888],[115036,0,33684,502956,271181,59957],[326051,490667,0,63523,228844,292649],[123824,21395,460828,0,367470,86765],[136751,253170,295507,156881,0,177011],[392463,464394,231702,437586,347340,0]],5,6,[[0,11],[1,3],[2,7],[4,9],[6,8],[10]],[11885,326234,186230,524349,32380,0,147321,52427,412761,26783,332763,512466]⟩,(11885,326234,186230),(384366,431234,233109),196775,[0,1,2,1,3,0,4,2,4,3,5,0],5⟩
def W12_5_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,172325),(163117,163118,163117),(172325,172324,0),(271383,99058,434500),(498559,335442,64059),(163117,0,262175),(352026,352027,352027),(361233,361233,361234)]
def C12_5_2 : XC := ⟨⟨524351,[330708,262172,142824,6621,199450,142520],[[0,383937,124747,431603,137825,284714],[140414,0,46373,231840,183308,325881],[399604,477978,0,209397,143834,53470],[92748,292511,314954,0,295485,498222],[386526,341043,380517,228866,0,71206],[239637,198470,470881,26129,453145,0]],5,6,[[0,11],[1,3],[2,7],[4,9],[6,8],[10]],[276767,162036,85546,524349,130245,0,31500,418661,255576,244220,85837,247584]⟩,(276767,162036,85546),(447880,481576,119253),312977,[0,1,2,1,3,0,4,2,4,3,5,0],5⟩
def W12_5_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,181303),(81018,81019,81018),(181303,181302,0),(362460,181157,443478),(343339,262321,424212),(81018,0,262175),(343048,343049,343049),(443332,443332,443333)]
def Gs12_6 : List Pg := [G1, G3, G5, G6, G8]
def C12_6_0 : XC := ⟨⟨524351,[262183,455689,40097,244322,415624,234437],[[0,260089,271511,317059,352349,258925],[264262,0,287282,432156,62964,398752],[252840,237069,0,198659,158122,277606],[207292,92195,325692,0,498146,459689],[172002,461387,366229,26205,0,248746],[265426,125599,246745,64662,275605,0]],5,6,[[0,1],[2,10],[3,4],[5,8],[7,9],[11]],[341448,182901,292750,292748,362384,178778,0,105263,15658,36527,113267,4125]⟩,(341448,182901,292750),(463456,60880,195085),330623,[0,0,1,2,2,3,0,4,3,4,1,5],6⟩
def W12_6_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,170725),(280214,280215,280214),(170725,170724,0),(152686,506312,432900),(206802,450939,298253),(280214,0,262175),(353626,353627,353627),(244136,244136,244137)]
def C12_6_1 : XC := ⟨⟨524351,[262183,42536,464790,267849,466835,338880],[[0,158926,338953,33038,487233,267491],[365425,0,126115,71848,266583,203780],[185398,398236,0,393634,298457,493413],[491313,452503,130717,0,288748,331821],[37118,257768,225894,235603,0,336219],[256860,320571,30938,192530,188132,0]],5,6,[[0,1],[2,10],[3,4],[5,8],[7,9],[11]],[344648,179701,315150,315148,321679,377030,0,112521,189168,22127,173172,327024]⟩,(344648,179701,315150),(487456,36880,187085),158272,[0,0,1,2,2,3,0,4,3,4,1,5],6⟩
def W12_6_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,172325),(163117,163118,163117),(172325,172324,0),(271383,99058,434500),(498559,335442,64059),(163117,0,262175),(352026,352027,352027),(361233,361233,361234)]
def C12_6_2 : XC := ⟨⟨524351,[262183,116354,521235,199450,349600,170491],[[0,360274,204721,149165,218769,390667],[164077,0,209183,311376,498568,268815],[319630,315168,0,215561,510973,19756],[375186,212975,308790,0,279371,350020],[305582,25783,13378,244980,0,135654],[133684,255536,504595,174331,388697,0]],5,6,[[0,1],[2,10],[3,4],[5,8],[7,9],[11]],[362604,161745,440842,440840,364643,492851,0,306550,319458,465676,237944,193247]⟩,(362604,161745,440842),(97775,426561,142195),36028,[0,0,1,2,2,3,0,4,3,4,1,5],6⟩
def W12_6_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,181303),(81018,81019,81018),(181303,181302,0),(362460,181157,443478),(343339,262321,424212),(81018,0,262175),(343048,343049,343049),(443332,443332,443333)]
def Gs12_7 : List Pg := [G1, G3, G5, G6, G8]
def C12_7_0 : XC := ⟨⟨524351,[331084,257956,87863,218958,415624,452348],[[0,501112,433628,47190,375053,473297],[23239,0,515818,508660,172326,204098],[90723,8533,0,488189,135418,143809],[477161,15691,36162,0,127751,302692],[149298,352025,388933,396600,0,119551],[51054,320253,380542,221659,404800,0]],5,6,[[1,10],[2,5],[3,8],[4,11],[6,9],[0]],[36987,377526,198749,88911,522990,471066,419088,0,40228,116153,158548,16298]⟩,(36987,377526,198749),(3768,124208,78019),214901,[5,0,1,2,3,1,4,0,2,4,0,3],7⟩
def W12_7_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,170725),(280214,280215,280214),(170725,170724,0),(152686,506312,432900),(206802,450939,298253),(280214,0,262175),(353626,353627,353627),(244136,244136,244137)]
def C12_7_1 : XC := ⟨⟨524351,[117908,421529,298576,405921,466835,444462],[[0,290126,226695,515452,390056,452754],[234225,0,68938,513567,330552,495839],[297656,455413,0,357435,395634,134558],[8899,10784,166916,0,483523,433796],[134295,193799,128717,40828,0,471712],[71597,28512,389793,90555,52639,0]],5,6,[[1,10],[2,5],[3,8],[4,11],[6,9],[0]],[242381,146532,293854,158416,387959,471924,411830,0,463111,249250,164948,334397]⟩,(242381,146532,293854),(182370,453957,21685),494242,[5,0,1,2,3,1,4,0,2,4,0,3],7⟩
def W12_7_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,172325),(163117,163118,163117),(172325,172324,0),(271383,99058,434500),(498559,335442,64059),(163117,0,262175),(352026,352027,352027),(361233,361233,361234)]
def C12_7_2 : XC := ⟨⟨524351,[112821,142824,172905,325348,349600,197094],[[0,207797,400367,190916,69228,130072],[316554,0,179647,34752,129655,266562],[123984,344704,0,332525,136163,86709],[333435,489599,191826,0,5989,202894],[455123,394696,388188,518362,0,57250],[394279,257789,437642,321457,467101,0]],5,6,[[1,10],[2,5],[3,8],[4,11],[6,9],[0]],[244975,290,31791,277056,137771,105690,217801,0,283186,421129,200860,173686]⟩,(244975,290,31791),(338219,208328,162475),340131,[5,0,1,2,3,1,4,0,2,4,0,3],7⟩
def W12_7_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,181303),(81018,81019,81018),(181303,181302,0),(362460,181157,443478),(343339,262321,424212),(81018,0,262175),(343048,343049,343049),(443332,443332,443333)]
def Gs12_8 : List Pg := [G0, G2, G7, G9]
def C12_8_0 : XC := ⟨⟨524351,[50707,87863,244322,437049,198431,329847,425976],[[0,175287,396832,137390,357271,395168,90698],[349064,0,450497,504642,214662,161981,517698],[127519,73854,0,213101,210250,461809,512623],[386961,19709,311250,0,468349,495028,511376],[167080,309689,314101,56002,0,311895,476936],[129183,362370,62542,29323,212456,0,420347],[433653,6653,11728,12975,47415,104004,0]],4,7,[[0,4],[3,7],[5,6],[9,10],[1],[2],[11]],[252483,255057,345627,328816,109198,143961,508693,484123,0,253347,507144,127907]⟩,(252483,255057,345627),(101465,332696,159000),104175,[0,4,5,1,0,2,2,1,0,3,3,6],8⟩
def W12_8_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,170725),(280214,280215,280214),(170725,170724,0),(152686,506312,432900),(206802,450939,298253),(280214,0,262175),(353626,353627,353627),(244136,244136,244137)]
def C12_8_1 : XC := ⟨⟨524351,[224524,298576,267849,348382,483417,233089,5871],[[0,134175,18142,328184,230986,36977,464130],[390176,0,490921,190965,155557,301934,346055],[506209,33430,0,37855,236550,354661,501784],[196167,333386,486496,0,99364,417064,383312],[293365,368794,287801,424987,0,66122,490171],[487374,222417,169690,107287,458229,0,227980],[60221,178296,22567,141039,34180,296371,0]],4,7,[[0,4],[3,7],[5,6],[9,10],[1],[2],[11]],[42173,307820,291380,117022,514560,111590,335183,61240,0,26782,273808,370588]⟩,(42173,307820,291380),(120294,375001,385194),388034,[0,4,5,1,0,2,2,1,0,3,3,6],8⟩
def W12_8_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,172325),(163117,163118,163117),(172325,172324,0),(271383,99058,434500),(498559,335442,64059),(163117,0,262175),(352026,352027,352027),(361233,361233,361234)]
def C12_8_2 : XC := ⟨⟨524351,[316601,172905,199450,73617,104679,234123,40076],[[0,149519,115956,95190,138779,193108,236697],[374832,0,274946,189481,132890,417002,395917],[408395,249405,0,515021,516428,506733,142779],[429161,334870,9330,0,439390,299470,173903],[385572,391461,7923,84961,0,199692,163150],[331243,107349,17618,224881,324659,0,30786],[287654,128434,381572,350448,361201,493565,0]],4,7,[[0,4],[3,7],[5,6],[9,10],[1],[2],[11]],[229740,485819,411659,78516,424858,268775,204893,241165,0,244219,267727,25836]⟩,(229740,485819,411659),(40424,341015,504502),31944,[0,4,5,1,0,2,2,1,0,3,3,6],8⟩
def W12_8_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,181303),(81018,81019,81018),(181303,181302,0),(362460,181157,443478),(343339,262321,424212),(81018,0,262175),(343048,343049,343049),(443332,443332,443333)]
def Gs12_9 : List Pg := [G0, G2, G7, G9]
def C12_9_0 : XC := ⟨⟨524351,[87392,73805,415624,437049,42743,332664,519130],[[0,210327,169030,426888,340184,511338,260259],[314024,0,189213,518434,84961,118894,350410],[355321,335138,0,274082,415164,123067,264597],[97463,5917,250269,0,341815,187824,67319],[184167,439390,109187,182536,0,259147,199392],[13013,405457,401284,336527,265204,0,80163],[264092,173941,259754,457032,324959,444188,0]],4,7,[[0,2],[4,5],[6,7],[8,10],[1],[3],[11]],[9,488272,324693,288623,361679,271003,487824,408198,271004,0,487813,253339]⟩,(9,488272,324693),(262177,515945,316291),43071,[0,4,0,5,1,1,2,2,3,0,3,6],9⟩
def W12_9_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,170725),(280214,280215,280214),(170725,170724,0),(152686,506312,432900),(206802,450939,298253),(280214,0,262175),(353626,353627,353627),(244136,244136,244137)]
def C12_9_1 : XC := ⟨⟨524351,[87392,367949,466835,348382,60343,274725,249656],[[0,191595,422812,84480,141454,384447,112691],[332756,0,163346,514945,177773,160004,353867],[101539,361005,0,22151,141495,121517,301333],[439871,9406,502200,0,408314,424118,330286],[382897,346578,382856,116037,0,382938,202857],[139904,364347,402834,100233,141413,0,137211],[411660,170484,223018,194065,321494,387140,0]],4,7,[[0,2],[4,5],[6,7],[8,10],[1],[3],[11]],[9,198115,314351,512475,32380,497568,502224,275101,497569,0,502213,26774]⟩,(9,198115,314351),(262177,174996,489351),66172,[0,4,0,5,1,1,2,2,3,0,3,6],9⟩
def W12_9_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,172325),(163117,163118,163117),(172325,172324,0),(271383,99058,434500),(498559,335442,64059),(163117,0,262175),(352026,352027,352027),(361233,361233,361234)]
def C12_9_2 : XC := ⟨⟨524351,[87392,6621,349600,73617,159101,69249,106558],[[0,408446,266209,203688,233391,200573,151374],[115905,0,426007,460212,484079,150110,201420],[258142,98344,0,323402,476160,367151,21965],[320663,64139,200949,0,457473,293747,312866],[290960,40272,48191,66878,0,9378,292548],[323778,374241,157200,230604,514973,0,346719],[372977,322931,502386,211485,231803,177632,0]],4,7,[[0,2],[4,5],[6,7],[8,10],[1],[3],[11]],[9,362313,409622,247593,130245,280131,58675,103222,280132,0,58664,244211]⟩,(9,362313,409622),(262177,357779,243054),414778,[0,4,0,5,1,1,2,2,3,0,3,6],9⟩
def W12_9_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,181303),(81018,81019,81018),(181303,181302,0),(362460,181157,443478),(343339,262321,424212),(81018,0,262175),(343048,343049,343049),(443332,443332,443333)]
def Gs12_10 : List Pg := [G0, G2, G7, G9]
def C12_10_0 : XC := ⟨⟨524351,[131087,331084,455689,437049,197662,252140,224076],[[0,339310,126110,230097,464091,347094,456307],[185041,0,59288,477510,361267,351757,235514],[398241,465063,0,374444,59469,150088,102494],[294254,46841,149907,0,100977,432051,253173],[60260,163084,464882,423374,0,262137,341382],[177257,172594,374263,92300,262214,0,51400],[68044,288837,421857,271178,182969,472951,0]],4,7,[[0,3],[1,7],[2,6],[8,9],[4],[5],[11]],[109829,182905,231601,524335,3422,418640,411084,365803,17207,36538,0,520233]⟩,(109829,182905,231601),(48716,146381,329266),182203,[0,1,2,0,4,5,2,1,3,3,0,6],10⟩
def W12_10_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,170725),(280214,280215,280214),(170725,170724,0),(152686,506312,432900),(206802,450939,298253),(280214,0,262175),(353626,353627,353627),(244136,244136,244137)]
def C12_10_1 : XC := ⟨⟨524351,[131087,117908,42536,348382,335982,305908,17290],[[0,405070,453181,166066,311468,238767,477771],[119281,0,508232,277223,288086,141823,152686],[71170,16119,0,37822,121402,99699,33003],[358285,247128,486529,0,183988,9691,333450],[212883,236265,402949,340363,0,467843,276860],[285584,382528,424652,514660,56508,0,337524],[46580,371665,491348,190901,247491,186827,0]],4,7,[[0,3],[1,7],[2,6],[8,9],[4],[5],[11]],[135429,179705,209201,524335,37727,191588,351179,359403,250543,22138,0,197334]⟩,(135429,179705,209201),(29516,157581,337266),41403,[0,1,2,0,4,5,2,1,3,3,0,6],10⟩
def W12_10_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,172325),(163117,163118,163117),(172325,172324,0),(271383,99058,434500),(498559,335442,64059),(163117,0,262175),(352026,352027,352027),(361233,361233,361234)]
def C12_10_2 : XC := ⟨⟨524351,[131087,112821,116354,73617,85591,142520,383818],[[0,85746,362451,28202,367320,197761,255305],[438605,0,335270,445693,345286,342358,241951],[161900,189081,0,501567,42936,254801,409784],[496149,78658,22784,0,102777,233756,355283],[157031,179065,481415,421574,0,161766,242115],[326590,181993,269550,290595,362585,0,433646],[269046,282400,114567,169068,282236,90705,0]],4,7,[[0,3],[1,7],[2,6],[8,9],[4],[5],[11]],[279077,161749,83509,524335,483202,438514,286407,323491,256624,465687,0,331111]⟩,(279077,161749,83509),(446131,220427,382156),300041,[0,1,2,0,4,5,2,1,3,3,0,6],10⟩
def W12_10_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,181303),(81018,81019,81018),(181303,181302,0),(362460,181157,443478),(343339,262321,424212),(81018,0,262175),(343048,343049,343049),(443332,443332,443333)]
def Gs12_11 : List Pg := [G4]
def C12_11_0 : XC := ⟨⟨524351,[356775,486897,218958,175645,234437,425976,519130,224076],[[0,260886,278237,19196,284506,352871,100536,488879],[263465,0,322835,345810,370346,240490,83794,429716],[246114,201516,0,278779,271,171458,74927,306230],[505155,178541,245572,0,240387,17243,480873,338672],[239845,154005,524080,283964,0,421903,42649,488318],[171480,283861,352893,507108,102448,0,70873,494617],[423815,440557,449424,43478,481702,453478,0,483141],[35472,94635,218121,185679,36033,29734,41210,0]],3,8,[[0,5],[2,3],[4,7],[1],[6],[8],[9],[10]],[288614,488276,271798,524337,235730,235737,520226,508053,396444,271012,4118,0]⟩,(288614,488276,271798),(307874,388460,352373),509796,[0,3,1,1,2,0,4,2,5,6,7,0],11⟩
def W12_11_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,170725),(280214,280215,280214),(170725,170724,0),(152686,506312,432900),(206802,450939,298253),(280214,0,262175),(353626,353627,353627),(244136,244136,244137)]
def C12_11_1 : XC := ⟨⟨524351,[290510,486897,405921,459371,338880,5871,249656,17290],[[0,499165,264613,125038,509814,225954,7534,116744],[25186,0,211661,218705,256279,18142,483933,442754],[259738,312690,0,25006,142372,352059,50051,181000],[399313,305646,499345,0,299281,37174,82575,455128],[14537,268072,381979,225070,0,416388,517387,156252],[298397,506209,172292,487177,107963,0,453413,84078],[516817,40418,474300,441776,6964,70938,0,149410],[407607,81597,343351,69223,368099,440273,374941,0]],3,8,[[0,5],[2,3],[4,7],[1],[6],[8],[9],[10]],[512466,198119,338103,524337,11878,11885,197327,189954,153763,497577,327017,0]⟩,(512466,198119,338103),(139985,93132,291239),327312,[0,3,1,1,2,0,4,2,5,6,7,0],11⟩
def W12_11_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,172325),(163117,163118,163117),(172325,172324,0),(271383,99058,434500),(498559,335442,64059),(163117,0,262175),(352026,352027,352027),(361233,361233,361234)]
def C12_11_2 : XC := ⟨⟨524351,[330708,486897,325348,41130,170491,40076,106558,383818],[[0,355204,316078,61730,331733,302580,436981,107605],[169147,0,69453,504874,429726,258077,454447,330032],[208273,454898,0,115337,161805,294487,75591,4744],[462621,19477,409014,0,516228,468135,63352,494142],[192618,94625,362546,8123,0,266170,149367,200875],[221771,266274,229864,56216,258181,0,188431,155091],[87370,69904,448760,460999,374984,335920,0,60119],[416746,194319,519607,30209,323476,369260,464232,0]],3,8,[[0,5],[2,3],[4,7],[1],[6],[8],[9],[10]],[247584,362317,438787,524337,276760,276767,331104,350665,498515,280140,193240,0]⟩,(247584,362317,438787),(76471,42790,405095),211110,[0,3,1,1,2,0,4,2,5,6,7,0],11⟩
def W12_11_2 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,181303),(81018,81019,81018),(181303,181302,0),(362460,181157,443478),(343339,262321,424212),(81018,0,262175),(343048,343049,343049),(443332,443332,443333)]
def rp12 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11]
def Ls12 : List (List ℕ) := [[0,1,2,3,4,5,6,7,8,9,10,11]]
def Y13 : YC where
  p := 524341
  T := [(0,1,4),(0,2,5),(0,3,6),(0,8,11),(1,2,6),(1,3,5),(1,7,9),(2,3,4),(2,7,8),(2,10,11),(3,7,11),(3,8,9),(4,5,7),(4,6,9),(4,8,10),(5,6,8),(5,9,10),(6,7,10)]
  fr := (0,1,2,3)
  W := [([(0,0,1)],[],[]),([],[(0,0,1)],[]),([],[],[(0,0,1)]),([(0,0,1)],[(0,0,1)],[(0,0,1)]),([(0,0,-1)],[(0,0,-1)],[]),([(0,0,1)],[],[(0,0,1)]),([],[(0,0,1)],[(0,0,1)]),([(0,1,1),(0,0,-1)],[(0,0,-1)],[(0,1,1)]),([(0,1,1),(0,0,-1)],[(0,0,-1)],[(0,1,1),(0,0,-2)]),([(0,1,1),(0,0,-1)],[(0,1,2),(0,0,-1)],[(0,1,1)]),([(0,2,1),(0,1,-2),(0,0,1)],[(0,1,-2),(0,0,1)],[(0,2,1),(0,1,-2)]),([(0,2,1),(0,1,-2),(0,0,1)],[(0,1,-2),(0,0,1)],[(0,2,2),(0,1,-5),(0,0,2)])]
  S0 := [(4,0,1,2,3,[(0,0,1)]),(5,0,2,1,3,[(0,0,1)]),(6,0,3,1,2,[(0,0,1)])]
  ps := none
  S1 := []
  pt := (7,4,5,0)
  S2 := [(8,2,7,5,6,[(0,0,1)]),(9,1,7,3,8,[(0,0,1)]),(10,4,8,5,9,[(0,0,2)]),(11,0,8,2,10,[(0,0,1)])]
  main := ⟨[([(0,0,-1)],3,7,11)],[(0,2,1),(0,1,-4),(0,0,1)],[((0,1,7),[(0,1,1)],[(0,0,1)])]⟩
  dg := 3
  lc := 1
  c4 := 4
  c3 := -1
  c2 := 0
  c1 := 0
  c0 := 0
  a := 1
  g := []
  rel := ⟨[],[],[]⟩
  exs := []
  sols := [((0,269350),[(1,0,0),(0,1,0),(0,0,1),(1,1,1),(524340,524340,0),(1,0,1),(0,1,1),(269349,524340,269350),(269349,524340,269348),(269349,14358,269350),(14359,509983,14358),(14359,509983,283709)]),((0,254995),[(1,0,0),(0,1,0),(0,0,1),(1,1,1),(524340,524340,0),(1,0,1),(0,1,1),(254994,524340,254995),(254994,524340,254993),(254994,509989,254995),(509990,14352,509989),(509990,14352,240644)])]
def HL13 : List HD := [⟨1,3,0,[12,1,2,5,4,6,9,8,7,10,11,0],[([(0,0,-1)],1,4,11)],(0,1,4,3),1,[[],[],[],[],[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[],[],[],[],[]]⟩, ⟨1,3,0,[12,1,2,5,4,6,9,8,11,10,7,0],[([(0,0,-1)],1,4,11)],(0,1,4,3),1,[[],[],[],[],[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[],[],[],[],[]]⟩, ⟨1,3,0,[12,2,1,4,5,6,8,9,7,10,11,0],[([(0,0,-1)],2,3,11)],(0,1,4,3),1,[[],[],[],[],[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[],[],[],[],[]]⟩, ⟨1,3,0,[12,2,1,4,5,6,8,9,11,10,7,0],[([(0,0,-1)],2,3,11)],(0,1,4,3),1,[[],[],[],[],[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[],[],[],[],[]]⟩, ⟨1,7,0,[12,8,9,2,1,3,5,4,6,0,10,11],[([(0,0,-2)],1,4,11),([(0,1,4),(0,0,-2)],1,6,8),([(0,1,-1),(0,0,3)],1,7,10),([(0,1,-2),(0,0,8)],2,3,11),([(0,1,1),(0,0,-3)],2,6,10),([(0,1,2),(0,0,2)],3,4,8),([(0,1,4)],3,6,9)],(0,1,4,7),4,[[],[(0,0,2)],[(0,3,-4),(0,2,20),(0,1,-20),(0,0,2)],[],[(0,1,2)],[(0,2,-2),(0,0,4)],[(0,0,2)],[(0,2,-4),(0,1,4)],[(0,1,4)],[(0,1,2)],[],[(0,1,4),(0,0,-4)]],[[],[],[],[],[],[],[],[],[],[],[],[]]⟩, ⟨1,7,0,[12,8,9,2,1,11,5,4,6,0,10,3],[([(0,1,2),(0,0,-2)],1,4,11),([(0,1,4),(0,0,-2)],1,6,8),([(0,1,-1),(0,0,3)],1,7,10),([(0,1,-2),(0,0,6)],2,3,11),([(0,1,1),(0,0,-3)],2,6,10),([(0,1,2),(0,0,2)],3,4,8),([(0,1,4)],3,6,9)],(0,1,4,7),4,[[],[(0,0,2)],[(0,0,2)],[(0,1,4),(0,0,-4)],[(0,1,2)],[(0,2,-2),(0,0,4)],[(0,0,2)],[(0,0,-2)],[(0,1,2),(0,0,2)],[],[],[]],[[],[],[],[],[],[],[],[],[],[],[],[]]⟩, ⟨1,7,0,[12,9,8,1,2,3,4,5,6,0,10,11],[([(0,0,-1)],3,6,9)],(0,1,4,7),1,[[],[],[],[],[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[],[],[],[],[]]⟩, ⟨1,7,0,[12,9,8,1,2,11,4,5,6,0,10,3],[([(0,0,-1)],3,6,9)],(0,1,4,7),1,[[],[],[],[],[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[],[],[],[],[]]⟩]
def Gs13_0 : List Pg := [G0, G2, G7, G9]
def C13_0_0 : XC := ⟨⟨524341,[262178,436951,393255,49625,467005,316598,52435],[[0,214503,15889,345552,218584,345697,413117],[309838,0,143001,449732,259065,437987,476675],[508452,381340,0,314304,446056,44187,444896],[178789,74609,210037,0,53767,152744,251721],[305757,265276,78285,470574,0,430093,188163],[178644,86354,480154,371597,94248,0,124605],[111224,47666,79445,272620,336178,399736,0]],4,7,[[1,4],[2,5],[3,6],[8,11],[7],[9],[10]],[0,524339,18,16,2,18,16,129233,129197,100515,287160,416409]⟩,(0,524339,18),(0,524326,3),264,[0,0,1,2,0,1,2,4,3,5,6,3],0⟩
def W13_0_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(524340,524340,0),(1,0,1),(0,1,1),(269349,524340,269350),(269349,524340,269348),(269349,14358,269350),(14359,509983,14358),(14359,509983,283709)]
def C13_0_1 : XC := ⟨⟨524341,[262178,436951,393255,45710,208420,86741,52435],[[0,214503,15889,83454,480537,83309,413117],[309838,0,143001,169944,503618,181689,476675],[508452,381340,0,321264,443736,51147,444896],[440887,354397,203077,0,73342,157094,240846],[43804,20723,80605,450999,0,427918,177288],[441032,342652,473194,367247,96423,0,113730],[111224,47666,79445,283495,347053,410611,0]],4,7,[[1,4],[2,5],[3,6],[8,11],[7],[9],[10]],[0,524339,18,16,2,18,16,395184,395148,423886,237301,108160]⟩,(0,524339,18),(0,524326,3),264,[0,0,1,2,0,1,2,4,3,5,6,3],0⟩
def W13_0_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(524340,524340,0),(1,0,1),(0,1,1),(254994,524340,254995),(254994,524340,254993),(254994,509989,254995),(509990,14352,509989),(509990,14352,240644)]
def Gs13_1 : List Pg := [G0, G2, G7, G9]
def C13_1_0 : XC := ⟨⟨524341,[262178,2,262167,380099,91600,176889,393255],[[0,286004,143002,167488,405390,286439,15889],[238337,0,286004,523036,48972,237032,47667],[381339,238337,0,358158,118516,284699,476674],[356853,1305,166183,0,83744,334976,386560],[118951,475369,405825,440597,0,237902,49407],[237902,287309,239642,189365,286439,0,870],[508452,476674,47667,137781,474934,523471,0]],4,7,[[0,4],[2,6],[3,5],[7,9],[8],[10],[11]],[2,0,524337,524339,524339,524339,524337,509980,509988,509980,495627,466905]⟩,(2,0,524337),(15,0,524333),524297,[0,0,1,2,0,2,1,3,4,3,5,6],1⟩
def W13_1_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(524340,524340,0),(1,0,1),(0,1,1),(269349,524340,269350),(269349,524340,269348),(269349,14358,269350),(14359,509983,14358),(14359,509983,283709)]
def C13_1_1 : XC := ⟨⟨524341,[262178,2,262167,144246,432723,85280,393255],[[0,286004,143002,166183,404955,285569,15889],[238337,0,286004,1305,46362,239642,47667],[381339,238337,0,356853,119821,287309,476674],[358158,523036,167488,0,345262,332366,376120],[119386,477979,404520,179079,0,238772,45927],[238772,284699,237032,191975,285569,0,523471],[508452,476674,47667,148221,478414,870,0]],4,7,[[0,4],[2,6],[3,5],[7,9],[8],[10],[11]],[2,0,524337,524339,524339,524339,524337,14349,14357,14349,28706,57404]⟩,(2,0,524337),(15,0,524333),524297,[0,0,1,2,0,2,1,3,4,3,5,6],1⟩
def W13_1_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(524340,524340,0),(1,0,1),(0,1,1),(254994,524340,254995),(254994,524340,254993),(254994,509989,254995),(509990,14352,509989),(509990,14352,240644)]
def Gs13_2 : List Pg := [G1, G3, G5, G6, G8]
def C13_2_0 : XC := ⟨⟨524341,[436951,2,337076,47069,87228,389666],[[0,190670,381337,279791,202415,125039],[333671,0,317782,63121,333236,48102],[143004,206559,0,18601,455365,394517],[244550,461220,505740,0,198069,483480],[321926,191105,68976,326272,0,317580],[399302,476239,129824,40861,206761,0]],5,6,[[0,5],[1,6],[3,4],[7,8],[10,11],[9]],[524323,4,0,524327,14,524323,4,395124,395124,452560,208447,208447]⟩,(524323,4,0),(524338,8,0),524209,[0,1,0,2,2,0,1,3,3,5,4,4],2⟩
def W13_2_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(524340,524340,0),(1,0,1),(0,1,1),(269349,524340,269350),(269349,524340,269348),(269349,14358,269350),(14359,509983,14358),(14359,509983,283709)]
def C13_2_1 : XC := ⟨⟨524341,[436951,2,337076,116250,13607,134673],[[0,190670,381337,244556,178925,113294],[333671,0,317782,63991,334106,47232],[143004,206559,0,521627,497995,415832],[279785,460350,2714,0,183279,231532],[345416,190235,26346,341062,0,349770],[411047,477109,108509,292809,174571,0]],5,6,[[0,5],[1,6],[3,4],[7,8],[10,11],[9]],[524323,4,0,524327,14,524323,4,129173,129173,71769,315726,315726]⟩,(524323,4,0),(524338,8,0),524209,[0,1,0,2,2,0,1,3,3,5,4,4],2⟩
def W13_2_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(524340,524340,0),(1,0,1),(0,1,1),(254994,524340,254995),(254994,524340,254993),(254994,509989,254995),(509990,14352,509989),(509990,14352,240644)]
def Gs13_3 : List Pg := [G1, G3, G5, G6, G8]
def C13_3_0 : XC := ⟨⟨524341,[393255,262167,337076,7179,320646,243730],[[0,47667,190672,377860,370900,374380],[476674,0,23834,297595,274414,48973],[333669,500507,0,424941,51732,445268],[146481,226746,99400,0,163073,179665],[153441,249927,472609,361268,0,44754],[149961,475368,79073,344676,479587,0]],5,6,[[0,6],[1,5],[2,4],[7,11],[8,9],[10]],[524325,2,14,0,14,524339,16,509996,509968,14373,466893,43079]⟩,(524325,2,14),(12,524334,524336),88,[0,1,2,0,2,1,0,3,4,4,5,3],3⟩
def W13_3_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(524340,524340,0),(1,0,1),(0,1,1),(269349,524340,269350),(269349,524340,269348),(269349,14358,269350),(14359,509983,14358),(14359,509983,283709)]
def C13_3_1 : XC := ⟨⟨524341,[393255,262167,337076,517165,244027,124723],[[0,47667,190672,384820,391780,388300],[476674,0,23834,36077,11591,46363],[333669,500507,0,194743,281930,317378],[139521,488264,329598,0,408931,154000],[132561,512750,242411,115410,0,98259],[136041,477978,206963,370341,426082,0]],5,6,[[0,6],[1,5],[2,4],[7,11],[8,9],[10]],[524325,2,14,0,14,524339,16,14365,14337,510004,57392,481290]⟩,(524325,2,14),(12,524334,524336),88,[0,1,2,0,2,1,0,3,4,4,5,3],3⟩
def W13_3_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(524340,524340,0),(1,0,1),(0,1,1),(254994,524340,254995),(254994,524340,254993),(254994,509989,254995),(509990,14352,509989),(509990,14352,240644)]
def Gs13_4 : List Pg := [G1, G3, G5, G6, G8]
def C13_4_0 : XC := ⟨⟨524341,[262178,337076,458799,349559,174332,353640],[[0,305071,123935,486207,123848,96880],[219270,0,181137,257403,346458,233459],[400406,343204,0,371805,404582,498737],[38134,266938,152536,0,470733,50494],[400493,177883,119759,53608,0,8454],[427461,290882,25604,473847,515887,0]],5,6,[[0,1],[2,3],[5,7],[6,9],[8,10],[11]],[524339,2,524327,524327,0,524325,524329,409469,409497,438187,265895,165368]⟩,(524339,2,524327),(524326,15,5),524121,[0,0,1,1,0,2,3,2,4,3,4,5],4⟩
def W13_4_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(524340,524340,0),(1,0,1),(0,1,1),(269349,524340,269350),(269349,524340,269348),(269349,14358,269350),(14359,509983,14358),(14359,509983,283709)]
def C13_4_1 : XC := ⟨⟨524341,[262178,337076,458799,349559,294229,388014],[[0,305071,123935,486207,124022,96967],[219270,0,181137,257403,320880,271826],[400406,343204,0,371805,396230,473681],[38134,266938,152536,0,473082,147110],[400319,203461,128111,51259,0,29682],[427374,252515,50660,377231,494659,0]],5,6,[[0,1],[2,3],[5,7],[6,9],[8,10],[11]],[524339,2,524327,524327,0,524325,524329,114808,114836,86106,258334,358777]⟩,(524339,2,524327),(524326,15,5),524121,[0,0,1,1,0,2,3,2,4,3,4,5],4⟩
def W13_4_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(524340,524340,0),(1,0,1),(0,1,1),(254994,524340,254995),(254994,524340,254993),(254994,509989,254995),(509990,14352,509989),(509990,14352,240644)]
def Gs13_5 : List Pg := [G1, G3, G5, G6, G8]
def C13_5_0 : XC := ⟨⟨524341,[436951,262167,458799,104868,127496,234957],[[0,429006,238339,95332,226594,172708],[95335,0,492563,222448,477109,357288],[286002,31778,0,158890,292962,435967],[429009,301893,365451,0,66064,249210],[297747,47232,231379,458277,0,321262],[351633,167053,88374,275131,203079,0]],5,6,[[0,2],[1,3],[4,7],[6,8],[9,10],[11]],[524323,2,18,2,16,0,20,16,524321,28734,495607,100515]⟩,(524323,2,18),(524338,524334,3),132,[0,1,0,1,2,0,3,2,3,4,4,5],5⟩
def W13_5_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(524340,524340,0),(1,0,1),(0,1,1),(269349,524340,269350),(269349,524340,269348),(269349,14358,269350),(14359,509983,14358),(14359,509983,283709)]
def C13_5_1 : XC := ⟨⟨524341,[436951,262167,458799,104868,396844,87715],[[0,429006,238339,95332,250084,160963],[95335,0,492563,222448,476239,357723],[286002,31778,0,158890,279042,422047],[429009,301893,365451,0,76939,227460],[274257,48102,245299,447402,0,314302],[363378,166618,102294,296881,210039,0]],5,6,[[0,2],[1,3],[4,7],[6,8],[9,10],[11]],[524323,2,18,2,16,0,20,16,524321,495655,28686,423886]⟩,(524323,2,18),(524338,524334,3),132,[0,1,0,1,2,0,3,2,3,4,4,5],5⟩
def W13_5_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(524340,524340,0),(1,0,1),(0,1,1),(254994,524340,254995),(254994,524340,254993),(254994,509989,254995),(509990,14352,509989),(509990,14352,240644)]
def Gs13_6 : List Pg := [G1, G3, G5, G6, G8]
def C13_6_0 : XC := ⟨⟨524341,[393255,2,349559,104868,469912,156863],[[0,476674,143001,286006,480154,282526],[47667,0,429006,190669,309185,392929],[381340,95335,0,500508,86354,105635],[238335,333672,23833,0,520582,516818],[44187,215156,437987,3759,0,296012],[241815,131412,418706,7523,228329,0]],5,6,[[0,3],[1,2],[4,9],[5,8],[7,10],[11]],[524325,4,524337,524325,12,524321,0,380763,380771,438199,179733,151011]⟩,(524325,4,524337),(12,8,524333),524165,[0,1,1,0,2,3,0,4,3,2,4,5],6⟩
def W13_6_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(524340,524340,0),(1,0,1),(0,1,1),(269349,524340,269350),(269349,524340,269348),(269349,14358,269350),(14359,509983,14358),(14359,509983,283709)]
def C13_6_1 : XC := ⟨⟨524341,[393255,2,349559,104868,175428,243058],[[0,476674,143001,286006,473194,289486],[47667,0,429006,190669,310490,131411],[381340,95335,0,500508,342652,11368],[238335,333672,23833,0,242099,484193],[51147,213851,181689,282242,0,276002],[234855,392930,512973,40148,248339,0]],5,6,[[0,3],[1,2],[4,9],[5,8],[7,10],[11]],[524325,4,524337,524325,12,524321,0,143522,143530,86118,344432,373130]⟩,(524325,4,524337),(12,8,524333),524165,[0,1,1,0,2,3,0,4,3,2,4,5],6⟩
def W13_6_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(524340,524340,0),(1,0,1),(0,1,1),(254994,524340,254995),(254994,524340,254993),(254994,509989,254995),(509990,14352,509989),(509990,14352,240644)]
def Gs13_7 : List Pg := [G1, G3, G5, G6, G8]
def C13_7_0 : XC := ⟨⟨524341,[380099,47069,7179,458799,469912,467005],[[0,230927,391359,503947,482248,113893],[293414,0,202704,272491,314337,300432],[132982,321637,0,469795,308138,126796],[20394,251850,54546,0,136122,217698],[42093,210004,216203,388219,0,35894],[410448,223909,397545,306643,488447,0]],5,6,[[1,9],[2,8],[3,11],[4,5],[6,10],[0]],[395108,14361,129217,14345,114872,524325,143578,0,265907,143586,36155,57424]⟩,(395108,14361,129217),(240617,211929,283714),423133,[5,0,1,2,3,3,4,0,1,0,4,2],7⟩
def W13_7_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(524340,524340,0),(1,0,1),(0,1,1),(269349,524340,269350),(269349,524340,269348),(269349,14358,269350),(14359,509983,14358),(14359,509983,283709)]
def C13_7_1 : XC := ⟨⟨524341,[144246,116250,517165,458799,175428,208420],[[0,509751,107315,339399,155762,230779],[14590,0,332640,303188,250333,326591],[417026,191701,0,274550,469206,371878],[184942,221153,249791,0,465218,156304],[368579,274008,55135,59123,0,63111],[293562,197750,152463,368037,461230,0]],5,6,[[1,9],[2,8],[3,11],[4,5],[6,10],[0]],[129157,509992,395168,509976,409533,524325,380819,0,258346,380827,487954,466925]⟩,(129157,509992,395168),(283682,312414,240649),101296,[5,0,1,2,3,3,4,0,1,0,4,2],7⟩
def W13_7_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(524340,524340,0),(1,0,1),(0,1,1),(254994,524340,254995),(254994,524340,254993),(254994,509989,254995),(509990,14352,509989),(509990,14352,240644)]
def Gs13_8 : List Pg := [G1, G3, G5, G6, G8]
def C13_8_0 : XC := ⟨⟨524341,[49625,47069,320646,174332,104868,91600],[[0,162677,321785,316109,510882,151325],[361664,0,386665,470223,303107,28436],[202556,137676,0,263948,11404,519980],[208232,54118,260393,0,419426,106279],[13459,221234,512937,104915,0,196371],[373016,495905,4361,418062,327970,0]],5,6,[[0,11],[2,7],[3,9],[4,10],[5,6],[1]],[395144,14353,129217,14373,114844,20,143570,258434,0,287148,143602,164871]⟩,(395144,14353,129217),(240623,211913,283714),423397,[0,5,1,2,3,4,4,1,0,2,3,0],8⟩
def W13_8_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(524340,524340,0),(1,0,1),(0,1,1),(269349,524340,269350),(269349,524340,269348),(269349,14358,269350),(14359,509983,14358),(14359,509983,283709)]
def C13_8_1 : XC := ⟨⟨524341,[45710,116250,244027,294229,104868,432723],[[0,19319,484219,338230,165134,251682],[505022,0,272017,413801,130233,508906],[40122,252324,0,433713,70935,190698],[186111,110540,90628,0,100584,15057],[359207,394108,453406,423757,0,488307],[272659,15435,333643,509284,36034,0]],5,6,[[0,11],[2,7],[3,9],[4,10],[5,6],[1]],[129193,509984,395168,510004,409505,20,380811,265995,0,237289,380843,359814]⟩,(129193,509984,395168),(283688,312398,240649),101560,[0,5,1,2,3,4,4,1,0,2,3,0],8⟩
def W13_8_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(524340,524340,0),(1,0,1),(0,1,1),(254994,524340,254995),(254994,524340,254993),(254994,509989,254995),(509990,14352,509989),(509990,14352,240644)]
def Gs13_9 : List Pg := [G0, G2, G7, G9]
def C13_9_0 : XC := ⟨⟨524341,[380099,320646,349559,127496,316598,389666,87569],[[0,111989,139086,84892,305269,235726,384264],[412352,0,87502,212861,316703,346413,376123],[385255,436839,0,411047,23496,274257,387809],[439449,311480,113294,0,226590,524339,392215],[219072,207638,500845,297751,0,399298,303468],[288615,177928,250084,2,125043,0,230813],[140077,148218,136532,132126,220873,293528,0]],4,7,[[1,7],[3,8],[4,6],[5,10],[0],[2],[11]],[423826,14361,71781,509968,86154,495607,86142,380755,237193,0,388196,122293]⟩,(423826,14361,71781),(456002,211929,168842),315678,[4,0,5,1,2,3,2,0,1,0,3,6],9⟩
def W13_9_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(524340,524340,0),(1,0,1),(0,1,1),(269349,524340,269350),(269349,524340,269348),(269349,14358,269350),(14359,509983,14358),(14359,509983,283709)]
def C13_9_1 : XC := ⟨⟨524341,[144246,244027,349559,396844,86741,134673,459083],[[0,126344,146916,105772,314404,240946,330759],[397997,0,103162,168491,350633,368598,386563],[377425,421179,0,399302,500857,297747,240536],[418569,355850,125039,0,250080,524339,370465],[209937,173708,23484,274261,0,411043,30205],[283395,155743,226594,2,113298,0,198188],[193582,137778,283805,153876,494136,326153,0]],4,7,[[1,7],[3,8],[4,6],[5,10],[0],[2],[11]],[100455,509992,452572,14337,438235,28686,438223,143514,287052,0,135833,401832]⟩,(100455,509992,452572),(68417,312414,355457),208399,[4,0,5,1,2,3,2,0,1,0,3,6],9⟩
def W13_9_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(524340,524340,0),(1,0,1),(0,1,1),(254994,524340,254995),(254994,524340,254993),(254994,509989,254995),(509990,14352,509989),(509990,14352,240644)]
def Gs13_10 : List Pg := [G0, G2, G7, G9]
def C13_10_0 : XC := ⟨⟨524341,[87228,174332,127496,469912,52435,176889,243730],[[0,27179,476618,359377,106969,233173,471730],[497162,0,328480,157595,155392,447033,314591],[47723,195861,0,298914,322040,115934,434169],[164964,366746,225427,0,23645,406667,212120],[417372,368949,202301,500696,0,59679,130990],[291168,77308,408407,117674,464662,0,352152],[52611,209750,90172,312221,393351,172189,0]],4,7,[[2,11],[4,8],[5,9],[6,7],[0],[1],[3]],[237181,28714,315894,57448,258446,28734,344608,488186,380739,136145,0,502042]⟩,(237181,28714,315894),(265897,423820,157941),429908,[4,5,0,6,1,2,3,3,1,2,0,0],10⟩
def W13_10_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(524340,524340,0),(1,0,1),(0,1,1),(269349,524340,269350),(269349,524340,269348),(269349,14358,269350),(14359,509983,14358),(14359,509983,283709)]
def C13_10_1 : XC := ⟨⟨524341,[13607,294229,396844,175428,52435,85280,124723],[[0,484159,342395,416298,339374,377836,104603],[40182,0,143861,444746,117611,353201,487094],[181946,380480,0,199427,89635,451741,289506],[108043,79595,324914,0,353362,74340,501446],[184967,406730,434706,170979,0,156991,33678],[146505,171140,72600,450001,367350,0,302191],[419738,37247,234835,22895,490663,222150,0]],4,7,[[2,11],[4,8],[5,9],[6,7],[0],[1],[3]],[287040,495635,208615,466949,266007,495655,179909,36387,143498,388508,0,23067]⟩,(287040,495635,208615),(258336,100449,366472),96017,[4,5,0,6,1,2,3,3,1,2,0,0],10⟩
def W13_10_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(524340,524340,0),(1,0,1),(0,1,1),(254994,524340,254995),(254994,524340,254993),(254994,509989,254995),(509990,14352,509989),(509990,14352,240644)]
def Gs13_11 : List Pg := [G4]
def C13_11_0 : XC := ⟨⟨524341,[49625,87228,7179,393255,353640,234957,156863,87569],[[0,192666,505206,210037,22549,480893,144040,255192],[331675,0,41843,193278,263314,64630,199797,367500],[19135,482498,0,146481,388336,510292,236364,85503],[314304,331063,377860,0,346662,280786,282526,37227],[501792,261027,136005,177679,0,498858,269862,127170],[43448,459711,14049,243555,25483,0,338283,198629],[380301,324544,287977,241815,254479,186058,0,13855],[269149,156841,438838,487114,397171,325712,510486,0]],3,8,[[0,8],[2,10],[3,7],[1],[4],[5],[6],[9]],[107932,57436,315894,481262,358973,423826,373330,466917,359470,402048,22299,0]⟩,(107932,57436,315894),(506526,481264,157941),6423,[0,3,1,2,4,5,6,2,0,7,1,0],11⟩
def W13_11_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(524340,524340,0),(1,0,1),(0,1,1),(269349,524340,269350),(269349,524340,269348),(269349,14358,269350),(14359,509983,14358),(14359,509983,283709)]
def C13_11_1 : XC := ⟨⟨524341,[45710,13607,517165,393255,388014,87715,243058,459083],[[0,284016,19145,203077,56914,424778,46600,78499],[240325,0,148853,188058,70443,30700,181527,109110],[505196,375488,0,139521,231301,490717,208524,9813],[321264,336283,384820,0,352462,291226,289486,58107],[467427,453898,293040,171879,0,454488,193801,28796],[99563,493641,33624,233115,69853,0,424413,230384],[477741,342814,315817,234855,330540,99928,0,350161],[445842,415231,514528,466234,495545,293957,174180,0]],3,8,[[0,8],[2,10],[3,7],[1],[4],[5],[6],[9]],[416181,466937,208615,43051,165564,100455,151211,57416,164527,122509,501274,0]⟩,(416181,466937,208615),(17689,43053,366472),518710,[0,3,1,2,4,5,6,2,0,7,1,0],11⟩
def W13_11_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(524340,524340,0),(1,0,1),(0,1,1),(254994,524340,254995),(254994,524340,254993),(254994,509989,254995),(509990,14352,509989),(509990,14352,240644)]
def rp13 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11]
def Ls13 : List (List ℕ) := [[0,1,2,3,4,5,6,7,8,9,10,11]]
def Y14 : YC where
  p := 524309
  T := [(0,1,3),(0,2,5),(0,4,8),(0,6,9),(1,2,10),(1,4,5),(1,6,7),(1,9,11),(2,3,7),(2,4,6),(2,8,11),(3,4,11),(3,5,9),(3,6,8),(4,7,9),(5,6,10),(5,7,8),(8,9,10)]
  fr := (0,1,2,4)
  W := [([(0,0,1)],[],[]),([],[(0,0,1)],[]),([],[],[(0,0,1)]),([(0,0,1)],[(1,0,1)],[]),([(0,0,1)],[(0,0,1)],[(0,0,1)]),([(0,0,1)],[],[(0,0,1)]),([(0,1,1)],[(0,1,1)],[(0,1,1),(0,0,1)]),([(0,1,1)],[(1,1,1)],[(0,1,1),(0,0,1)]),([(1,1,1),(0,0,1)],[(1,1,1),(1,0,1)],[(1,1,1),(1,0,1)]),([(1,1,1),(1,0,1),(0,1,1)],[(1,1,1)],[(1,1,1),(1,0,1)]),([],[(0,1,-1)],[(0,0,-1)]),([(2,2,1),(2,1,1),(1,2,1),(1,1,1),(1,0,1),(0,1,1)],[(2,2,1),(2,1,2),(2,0,1),(1,2,1),(1,1,1)],[(2,2,1),(2,1,1),(1,1,1),(1,0,1)])]
  S0 := [(5,0,2,1,4,[(0,0,1)])]
  ps := some (3,0,1,2)
  S1 := []
  pt := (6,2,4,0)
  S2 := [(7,1,6,2,3,[(0,0,1)]),(8,0,4,3,6,[(0,0,1)]),(9,0,6,3,5,[(0,0,1)]),(10,1,2,5,6,[(0,0,1)]),(11,1,9,2,8,[(0,0,1)])]
  main := ⟨[([(0,0,1)],3,4,11)],[(0,2,1),(0,1,-1),(0,0,-1)],[((0,3,4),[(1,0,1)],[(0,0,1)]),((2,4,7),[(1,0,1),(0,0,-1)],[(0,1,1)])]⟩
  dg := 3
  lc := 1
  c4 := 1
  c3 := 1
  c2 := 0
  c1 := 0
  c0 := 0
  a := 1
  g := [(0,1,1),(0,0,1)]
  rel := ⟨[([(1,0,1)],4,7,9),([(0,1,1),(0,0,1)],5,7,8)],[(1,0,1),(0,1,-1),(0,0,-1)],[((0,1,6),[(0,1,1),(0,0,1)],[(0,0,1)]),((0,3,4),[(1,0,1)],[(0,0,1)])]⟩
  exs := [((0,7,10),1,⟨[([(0,0,1)],3,4,11),([(1,0,-1),(0,0,1)],5,7,8)],[(1,1,-1),(0,2,1),(0,1,1)],[((0,3,4),[(1,0,1)],[(0,0,1)]),((2,4,7),[(1,0,1),(0,0,-1)],[(0,1,1)])]⟩),((0,7,11),1,⟨[([(3,2,1),(3,1,-2),(3,0,-3),(2,2,-1),(2,1,-2),(2,0,-1),(1,2,-1),(1,1,-1)],3,4,11),([(4,1,-5),(4,0,-3),(3,1,2),(3,0,1),(2,1,3),(2,0,2)],4,7,9)],[(3,3,1),(3,2,1),(2,3,-1),(2,2,-2),(2,1,-2),(2,0,-1),(1,3,-1),(1,2,-2),(1,1,-1)],[((0,3,4),[(1,0,1)],[(0,0,1)]),((2,4,7),[(1,0,1),(0,0,-1)],[(0,1,1)]),((0,1,6),[(0,1,1),(0,0,1)],[(0,0,1)])]⟩),((0,10,11),1,⟨[([(2,1,-1),(2,0,-1)],3,4,11)],[(2,3,-1),(2,1,2),(2,0,1)],[((0,3,4),[(1,0,1)],[(0,0,1)]),((2,4,7),[(1,0,1),(0,0,-1)],[(0,1,1)])]⟩),((7,10,11),1,⟨[([(3,2,-1),(3,1,2),(3,0,3),(2,2,1),(2,1,5),(2,0,4),(1,3,1),(1,2,4),(1,1,4),(1,0,1),(0,2,1),(0,1,1)],3,4,11),([(4,1,5),(4,0,3),(3,1,1),(3,0,1),(2,1,-4),(2,0,-3),(1,1,-2),(1,0,-1)],4,7,9)],[(3,3,-1),(3,2,-1),(2,3,1),(2,2,2),(1,4,1),(1,3,2),(1,2,1),(1,1,1),(0,3,1),(0,2,1)],[((0,3,4),[(1,0,1)],[(0,0,1)]),((2,4,7),[(1,0,1),(0,0,-1)],[(0,1,1)]),((0,1,6),[(0,1,1),(0,0,1)],[(0,0,1)])]⟩)]
  sols := [((312033,312032),[(1,0,0),(0,1,0),(0,0,1),(1,312033,0),(1,1,1),(1,0,1),(312032,312032,312033),(312032,99756,312033),(99757,411789,411789),(199512,99756,411789),(0,212277,524308),(473253,248213,273741)]),((212279,212278),[(1,0,0),(0,1,0),(0,0,1),(1,212279,0),(1,1,1),(1,0,1),(212278,212278,212279),(212278,424557,212279),(424558,112527,112527),(324805,424557,112527),(0,312031,524308),(51100,276154,250604)])]
def HL14 : List HD := [⟨3,3,0,[12,4,11,9,6,0,5,8,7,10,2,1],[([(0,0,1)],1,5,7)],(0,4,8,3),1,[[],[],[],[],[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[],[],[],[],[]]⟩, ⟨3,3,0,[12,11,4,5,8,7,9,6,0,10,1,2],[([(0,1,2),(0,0,-3)],1,3,8),([(0,1,5),(0,0,-8)],1,4,11),([(0,1,6),(0,0,4)],2,3,11)],(0,4,8,3),2,[[(0,2,-6),(0,1,-9),(0,0,-3)],[],[(0,5,10),(0,4,24),(0,3,16),(0,2,2),(0,1,2),(0,0,4)],[(0,3,2),(0,2,9),(0,1,12),(0,0,7)],[(0,1,-2),(0,0,-2)],[(0,4,2),(0,3,7),(0,2,11),(0,1,11),(0,0,3)],[],[],[(0,4,-5),(0,3,-17),(0,2,-10),(0,0,-2)],[],[],[(0,2,5),(0,1,2),(0,0,-3)]],[[(1,2,-4),(1,1,4),(1,0,5),(0,3,-6),(0,2,3),(0,1,9),(0,0,3)],[],[(3,3,5),(3,2,-3),(3,1,-8),(2,4,10),(2,3,-11),(2,2,-13),(2,1,8),(1,5,10),(1,4,-6),(1,3,-16),(0,6,10),(0,5,4),(0,4,-22),(0,3,-16)],[(1,3,2),(1,2,1),(1,1,-4),(1,0,-3),(0,4,2),(0,3,5),(0,2,-4),(0,1,-10),(0,0,-3)],[(1,1,-2),(1,0,-2),(0,2,-2),(0,1,2),(0,0,2)],[(2,3,2),(2,2,-1),(2,1,-3),(1,4,2),(1,3,1),(1,2,-2),(1,1,-4),(1,0,-3),(0,5,2),(0,4,3),(0,3,-1),(0,2,-6),(0,1,-13),(0,0,-7)],[],[],[(2,3,-5),(2,2,3),(2,1,8),(1,4,-5),(1,3,-2),(1,2,16),(0,5,-5),(0,4,-7),(0,3,19),(0,2,8),(0,0,2)],[],[],[(1,2,5),(1,1,-8),(0,3,5),(0,2,-8),(0,1,-2),(0,0,3)]]⟩]
def Gs14_0 : List Pg := [G0, G2, G7, G9]
def C14_0_0 : XC := ⟨⟨524309,[262162,87385,393231,407792,267482,267482,267482],[[0,119161,222434,465484,44448,44448,44448],[405148,0,428979,165193,141362,141362,141362],[301875,95330,0,32479,364726,364726,364726],[58825,359116,491830,0,267812,267812,267812],[479861,382947,159583,256497,0,0,0],[479861,382947,159583,256497,0,0,0],[479861,382947,159583,256497,0,0,0]],4,7,[[1,3],[2,5],[4,8],[6,9],[7],[10],[11]],[0,524307,18,424552,16,18,273749,173992,296916,396673,99737,236440]⟩,(0,524307,18),(0,524294,3),264,[0,0,1,0,2,1,3,4,2,3,5,6],0⟩
def W14_0_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,312033,0),(1,1,1),(1,0,1),(312032,312032,312033),(312032,99756,312033),(99757,411789,411789),(199512,99756,411789),(0,212277,524308),(473253,248213,273741)]
def C14_0_1 : XC := ⟨⟨524309,[262162,87385,393231,16369,301134,301134,301134],[[0,119161,222434,193874,297147,297147,297147],[405148,0,428979,144625,120794,120794,120794],[301875,95330,0,475945,445569,445569,445569],[330435,379684,48364,0,97613,97613,97613],[227162,403515,78740,426696,0,0,0],[227162,403515,78740,426696,0,0,0],[227162,403515,78740,426696,0,0,0]],4,7,[[1,3],[2,5],[4,8],[6,9],[7],[10],[11]],[0,524307,18,99751,16,18,250612,350363,227505,127754,424538,288401]⟩,(0,524307,18),(0,524294,3),264,[0,0,1,0,2,1,3,4,2,3,5,6],0⟩
def W14_0_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,212279,0),(1,1,1),(1,0,1),(212278,212278,212279),(212278,424557,212279),(424558,112527,112527),(324805,424557,112527),(0,312031,524308),(51100,276154,250604)]
def Gs14_1 : List Pg := [G1, G3, G5, G6, G8]
def C14_1_0 : XC := ⟨⟨524309,[262162,2,262151,204858,381062,118913],[[0,333651,428980,314353,295055,38596],[190658,0,333651,410843,38596,372247],[95329,190658,0,266689,372247,342720],[209956,113466,257620,0,306446,401774],[229254,485713,152062,217863,0,190658],[485713,152062,181589,122535,333651,0]],5,6,[[0,3],[2,10],[4,5],[6,7],[9,11],[8]],[2,0,524305,2,524307,524307,424550,424550,125285,324795,4,375851]⟩,(2,0,524305),(15,0,524301),524265,[0,0,1,0,2,2,3,3,5,4,1,4],1⟩
def W14_1_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,312033,0),(1,1,1),(1,0,1),(312032,312032,312033),(312032,99756,312033),(99757,411789,411789),(199512,99756,411789),(0,212277,524308),(473253,248213,273741)]
def C14_1_1 : XC := ⟨⟨524309,[262162,2,262151,319455,405400,143251],[[0,333651,428980,257620,181589,152062],[190658,0,333651,113466,152062,485713],[95329,190658,0,209956,485713,229254],[266689,410843,314353,0,122535,217863],[342720,372247,38596,401774,0,190658],[372247,38596,295055,306446,333651,0]],5,6,[[0,3],[2,10],[4,5],[6,7],[9,11],[8]],[2,0,524305,2,524307,524307,99749,99749,399008,199502,4,148402]⟩,(2,0,524305),(15,0,524301),524265,[0,0,1,0,2,2,3,3,5,4,1,4],1⟩
def W14_1_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,212279,0),(1,1,1),(1,0,1),(212278,212278,212279),(212278,424557,212279),(424558,112527,112527),(324805,424557,112527),(0,312031,524308),(51100,276154,250604)]
def Gs14_3 : List Pg := [G1, G3, G5, G6, G8]
def C14_3_0 : XC := ⟨⟨524309,[262162,302081,416798,134789,106139,86331],[[0,185102,353243,53220,409388,16961],[339207,0,308812,382463,352068,369602],[171066,215497,0,55852,330711,455436],[471089,141846,468457,0,273391,78325],[114921,172241,193598,250918,0,308238],[507348,154707,68873,445984,216071,0]],5,6,[[0,1],[2,7],[4,11],[5,9],[6,8],[10]],[99757,524307,324813,0,424568,424570,399032,299275,347972,322444,299251,190094]⟩,(99757,524307,324813),(486023,524294,125284),427155,[0,0,1,0,2,3,4,1,4,3,5,2],3⟩
def W14_3_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,312033,0),(1,1,1),(1,0,1),(312032,312032,312033),(312032,99756,312033),(99757,411789,411789),(199512,99756,411789),(0,212277,524308),(473253,248213,273741)]
def C14_3_1 : XC := ⟨⟨524309,[262162,256052,120299,389522,156016,217207],[[0,286525,110858,476106,127464,462192],[237784,0,446292,49029,257537,29276],[413451,78017,0,315431,176037,245734],[48203,475280,208878,0,306110,403342],[396845,266772,348272,218199,0,88126],[62117,495033,278575,120967,436183,0]],5,6,[[0,1],[2,7],[4,11],[5,9],[6,8],[10]],[424558,524307,199520,0,99767,99769,125309,225060,176405,201955,225036,334603]⟩,(424558,524307,199520),(38331,524294,399007),97550,[0,0,1,0,2,3,4,1,4,3,5,2],3⟩
def W14_3_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,212279,0),(1,1,1),(1,0,1),(212278,212278,212279),(212278,424557,212279),(424558,112527,112527),(324805,424557,112527),(0,312031,524308),(51100,276154,250604)]
def Gs14_10 : List Pg := [G4]
def C14_10_0 : XC := ⟨⟨524309,[2,122893,129725,267482,86331,347065,267482,267482],[[0,334264,263074,191884,398839,159290,191884,191884],[190045,0,515944,90840,447144,258845,90840,90840],[261235,8365,0,514105,43485,6347,514105,514105],[332425,433469,10204,0,269467,73162,0,0],[125470,77165,480824,254842,0,428158,254842,254842],[365019,265464,517962,451147,96151,0,451147,451147],[332425,433469,10204,0,269467,73162,0,0],[332425,433469,10204,0,269467,73162,0,0]],3,8,[[1,2],[5,6],[8,9],[0],[3],[4],[7],[11]],[424572,524305,199510,225058,99769,99773,473243,273729,222699,445362,0,83264]⟩,(424572,524305,199510),(38304,524301,399020),97506,[3,0,0,4,5,1,1,6,2,2,0,7],10⟩
def W14_10_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,312033,0),(1,1,1),(1,0,1),(312032,312032,312033),(312032,99756,312033),(99757,411789,411789),(199512,99756,411789),(0,212277,524308),(473253,248213,273741)]
def C14_10_1 : XC := ⟨⟨524309,[2,189336,423712,301134,217207,177243,301134,301134],[[0,224709,360896,497083,281462,261023,497083,497083],[299600,0,238028,268814,441160,96468,268814,268814],[163413,286281,0,40545,212128,244965,40545,40545],[27226,255495,483764,0,406493,104497,0,0],[242847,83149,312181,117816,0,362637,117816,117816],[263286,427841,279344,419812,161672,0,419812,419812],[27226,255495,483764,0,406493,104497,0,0],[27226,255495,483764,0,406493,104497,0,0]],3,8,[[1,2],[5,6],[8,9],[0],[3],[4],[7],[11]],[99771,524305,324803,299273,424570,424574,51090,250592,301718,79091,0,441693]⟩,(99771,524305,324803),(485996,524301,125297),427111,[3,0,0,4,5,1,1,6,2,2,0,7],10⟩
def W14_10_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,212279,0),(1,1,1),(1,0,1),(212278,212278,212279),(212278,424557,212279),(424558,112527,112527),(324805,424557,112527),(0,312031,524308),(51100,276154,250604)]
def rp14 : List ℕ := [0,1,3,10]
def Ls14 : List (List ℕ) := [[0,8,9,4,3,6,5,7,1,2,10,11],[0,2,8,5,6,4,3,7,9,1,11,10],[0,1,2,3,4,5,6,7,8,9,10,11],[0,9,1,6,5,3,4,7,2,8,11,10],[7,2,1,3,4,6,5,0,9,8,10,11]]
def Y15 : YC where
  p := 524309
  T := [(0,1,2),(0,3,4),(0,5,6),(0,7,10),(1,3,5),(1,4,7),(1,6,10),(1,8,11),(2,3,11),(2,4,5),(2,6,7),(2,8,9),(3,6,8),(3,7,9),(4,6,9),(4,8,10),(5,7,8),(5,9,10)]
  fr := (0,1,3,6)
  W := [([(0,0,1)],[],[]),([],[(0,0,1)],[]),([(0,0,1)],[(0,1,1)],[]),([],[],[(0,0,1)]),([(0,0,-1)],[],[(0,1,1)]),([],[(0,0,1)],[(0,0,1)]),([(0,0,1)],[(0,0,1)],[(0,0,1)]),([(0,0,1)],[(0,2,1)],[(0,1,-1)]),([(0,0,-1)],[(0,0,-1)],[(0,2,1),(0,1,1),(0,0,-1)]),([(0,0,-1)],[(0,2,-1)],[(0,3,-1),(0,2,-1),(0,1,1)]),([(0,0,-1)],[(0,1,1)],[(0,0,-1)]),([(0,0,1)],[(0,1,1)],[(0,2,-1),(0,1,-1),(0,0,1)])]
  S0 := [(5,0,6,1,3,[(0,0,1)])]
  ps := none
  S1 := []
  pt := (2,0,1,3)
  S2 := [(4,0,3,2,5,[(0,0,1)]),(7,1,4,2,6,[(0,0,1)]),(8,3,6,5,7,[(0,0,1)]),(9,2,8,3,7,[(0,1,1),(0,0,-1)]),(10,0,7,1,6,[(0,1,1)]),(11,1,8,2,3,[(0,0,1)])]
  main := ⟨[([(0,0,1)],4,8,10)],[(0,2,1),(0,1,-1),(0,0,-1)],[((0,5,8),[(0,1,1),(0,0,1)],[(0,1,1)])]⟩
  dg := 3
  lc := 1
  c4 := 1
  c3 := 1
  c2 := 0
  c1 := 0
  c0 := 0
  a := 1
  g := []
  rel := ⟨[],[],[]⟩
  exs := []
  sols := [((0,312032),[(1,0,0),(0,1,0),(1,312032,0),(0,0,1),(524308,0,312032),(0,1,1),(1,1,1),(1,312033,212277),(524308,524308,99755),(524308,212276,424552),(524308,312032,524308),(1,312032,424554)]),((0,212278),[(1,0,0),(0,1,0),(1,212278,0),(0,0,1),(524308,0,212278),(0,1,1),(1,1,1),(1,212279,312031),(524308,524308,424556),(524308,312030,99751),(524308,212278,524308),(1,212278,99753)])]
def HL15 : List HD := []
def Gs15_0 : List Pg := [G0, G2, G7, G9]
def C15_0_0 : XC := ⟨⟨524309,[262162,87385,393231,16369,488307,77104,124179],[[0,119161,222434,193874,208154,432952,329679],[405148,0,428979,144625,360749,452810,357486],[301875,95330,0,475945,125706,413094,338948],[330435,379684,48364,0,290602,468766,486429],[316155,163560,398603,233707,0,460788,241669],[91357,71499,111215,55543,63521,0,81428],[194630,166823,185361,37880,282640,442881,0]],4,7,[[1,2],[3,4],[5,6],[7,10],[8],[9],[11]],[0,524307,424554,18,373486,16,16,51066,222665,401367,424536,201891]⟩,(0,524307,18),(0,524294,3),264,[0,0,0,1,1,2,2,3,4,5,3,6],0⟩
def W15_0_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,312032,0),(0,0,1),(524308,0,312032),(0,1,1),(1,1,1),(1,312033,212277),(524308,524308,99755),(524308,212276,424552),(524308,312032,524308),(1,312032,424554)]
def C15_0_1 : XC := ⟨⟨524309,[262162,87385,393231,407792,78978,77104,124179],[[0,119161,222434,465484,343959,432952,329679],[405148,0,428979,165193,401885,452810,357486],[301875,95330,0,32479,287392,413094,338948],[58825,359116,491830,0,400526,317706,172929],[180350,122424,236917,123783,0,385258,501110],[91357,71499,111215,206603,139051,0,81428],[194630,166823,185361,351380,23199,442881,0]],4,7,[[1,2],[3,4],[5,6],[7,10],[8],[9],[11]],[0,524307,99753,18,150841,16,16,473219,301684,122840,99735,322380]⟩,(0,524307,18),(0,524294,3),264,[0,0,0,1,1,2,2,3,4,5,3,6],0⟩
def W15_0_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,212278,0),(0,0,1),(524308,0,212278),(0,1,1),(1,1,1),(1,212279,312031),(524308,524308,424556),(524308,312030,99751),(524308,212278,524308),(1,212278,99753)]
def Gs15_1 : List Pg := [G1, G3, G5, G6, G8]
def C15_1_0 : XC := ⟨⟨524309,[262162,2,24329,262151,361909,376748],[[0,333651,352949,428980,343300,128810],[190658,0,494782,333651,274597,392705],[171360,29527,0,448278,412003,200887],[95329,190658,76031,0,324583,56733],[181009,249712,112306,199726,0,224719],[395499,131604,323422,467576,299590,0]],5,6,[[0,2],[3,5],[4,7],[6,10],[8,11],[9]],[2,0,2,524305,324797,524305,524307,199512,125287,399026,2,399022]⟩,(2,0,524305),(15,0,524301),524265,[0,0,0,1,2,1,3,2,4,5,3,4],1⟩
def W15_1_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,312032,0),(0,0,1),(524308,0,312032),(0,1,1),(1,1,1),(1,312033,212277),(524308,524308,99755),(524308,212276,424552),(524308,312032,524308),(1,312032,424554)]
def C15_1_1 : XC := ⟨⟨524309,[262162,2,499962,262151,162401,147554],[[0,333651,409682,428980,109512,419331],[190658,0,267850,333651,345042,322260],[114627,256459,0,505011,398291,371086],[95329,190658,19298,0,438049,467576],[414797,179267,126018,86260,0,394918],[104978,202049,153223,56733,129391,0]],5,6,[[0,2],[3,5],[4,7],[6,10],[8,11],[9]],[2,0,2,524305,199504,524305,524307,324805,399010,125303,2,125299]⟩,(2,0,524305),(15,0,524301),524265,[0,0,0,1,2,1,3,2,4,5,3,4],1⟩
def W15_1_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,212278,0),(0,0,1),(524308,0,212278),(0,1,1),(1,1,1),(1,212279,312031),(524308,524308,424556),(524308,312030,99751),(524308,212278,524308),(1,212278,99753)]
def Gs15_2 : List Pg := [G1, G3, G5, G6, G8]
def C15_2_0 : XC := ⟨⟨524309,[262162,309793,212276,177243,21905,2705],[[0,408904,84449,29272,319015,298550],[115405,0,98440,314621,207352,468685],[439860,425869,0,210873,506195,520186],[495037,209688,313436,0,131835,417184],[205294,316957,18114,392474,0,92546],[225759,55624,4123,107125,431763,0]],5,6,[[0,1],[3,11],[4,5],[6,7],[8,9],[10]],[99755,524307,0,324817,74217,324815,424570,350335,248191,51042,524291,176365]⟩,(99755,524307,324817),(486008,524294,125292),427199,[0,0,0,1,2,2,3,3,4,4,5,1],2⟩
def W15_2_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,312032,0),(0,0,1),(524308,0,312032),(0,1,1),(1,1,1),(1,312033,212277),(524308,524308,99755),(524308,212276,424552),(524308,312032,524308),(1,312032,424554)]
def C15_2_1 : XC := ⟨⟨524309,[262162,116763,312030,347065,120368,463349],[[0,168000,112783,15105,63944,496953],[356309,0,310815,484170,9599,135338],[411526,213494,0,295355,179184,377216],[509204,40139,228954,0,473013,417769],[460365,514710,345125,51296,0,53750],[27356,388971,147093,106540,470559,0]],5,6,[[0,1],[3,11],[4,5],[6,7],[8,9],[10]],[424556,524307,0,199524,450096,199522,99769,173964,276132,473195,524291,347932]⟩,(424556,524307,199524),(38316,524294,399015),97594,[0,0,0,1,2,2,3,3,4,4,5,1],2⟩
def W15_2_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,212278,0),(0,0,1),(524308,0,212278),(0,1,1),(1,1,1),(1,212279,312031),(524308,524308,424556),(524308,312030,99751),(524308,212278,524308),(1,212278,99753)]
def Gs15_3 : List Pg := [G1, G3, G5, G6, G8]
def C15_3_0 : XC := ⟨⟨524309,[87385,2,309793,486858,302081,22845],[[0,47665,44402,95327,98590,50928],[476644,0,403249,254210,180815,25730],[479907,121060,0,272662,328305,38329],[428982,270099,251647,0,410530,45104],[425719,343494,196004,113779,0,31554],[473381,498579,485980,479205,492755,0]],5,6,[[0,4],[1,5],[2,11],[6,8],[7,9],[10]],[524291,4,199492,0,18,4,524295,199496,14,324813,199528,199492]⟩,(524291,4,0),(524306,8,0),524177,[0,1,2,0,0,1,3,4,3,4,5,2],3⟩
def W15_3_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,312032,0),(0,0,1),(524308,0,312032),(0,1,1),(1,1,1),(1,312033,212277),(524308,524308,99755),(524308,212276,424552),(524308,312032,524308),(1,312032,424554)]
def C15_3_1 : XC := ⟨⟨524309,[87385,2,116763,486858,256052,170322],[[0,47665,3266,95327,139726,92064],[476644,0,327605,254210,105171,101374],[521043,196704,0,394641,323106,96719],[428982,270099,129668,0,288551,447434],[384583,419138,201203,235758,0,270313],[432245,422935,427590,76875,253996,0]],5,6,[[0,4],[1,5],[2,11],[6,8],[7,9],[10]],[524291,4,324785,0,18,4,524295,324789,14,199520,324821,324785]⟩,(524291,4,0),(524306,8,0),524177,[0,1,2,0,0,1,3,4,3,4,5,2],3⟩
def W15_3_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,212278,0),(0,0,1),(524308,0,212278),(0,1,1),(1,1,1),(1,212279,312031),(524308,524308,424556),(524308,312030,99751),(524308,212278,524308),(1,212278,99753)]
def Gs15_4 : List Pg := [G1, G3, G5, G6, G8]
def C15_4_0 : XC := ⟨⟨524309,[87385,24329,212276,85608,165109,456931],[[0,298915,4047,117136,185826,69474],[225394,0,290683,124919,59630,160105],[520262,233626,0,62904,300577,376944],[407173,399390,461405,0,469188,519768],[338483,464679,223732,55121,0,476124],[454835,364204,147365,4541,48185,0]],5,6,[[0,3],[1,7],[2,5],[6,9],[8,10],[11]],[150823,199512,450092,524291,0,199494,350317,498781,475620,97404,148464,148446]⟩,(150823,199512,524291),(112522,399035,524306),231923,[0,1,2,0,0,2,3,1,4,3,4,5],4⟩
def W15_4_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,312032,0),(0,0,1),(524308,0,312032),(0,1,1),(1,1,1),(1,312033,212277),(524308,524308,99755),(524308,212276,424552),(524308,312032,524308),(1,312032,424554)]
def C15_4_1 : XC := ⟨⟨524309,[87385,499962,312030,423930,465024,492251],[[0,511381,329602,216513,100161,168851],[12928,0,456060,2186,83363,94105],[194707,68249,0,223082,96624,131478],[307796,522123,301227,0,86900,392213],[424148,440946,427685,437409,0,461281],[355458,430204,392831,132096,63028,0]],5,6,[[0,3],[1,7],[2,5],[6,9],[8,10],[11]],[373468,324805,74213,524291,0,324787,173946,25550,48663,427009,375913,375895]⟩,(373468,324805,524291),(411784,125312,524306),291726,[0,1,2,0,0,2,3,1,4,3,4,5],4⟩
def W15_4_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,212278,0),(0,0,1),(524308,0,212278),(0,1,1),(1,1,1),(1,212279,312031),(524308,524308,424556),(524308,312030,99751),(524308,212278,524308),(1,212278,99753)]
def Gs15_5 : List Pg := [G1, G3, G5, G6, G8]
def C15_5_0 : XC := ⟨⟨524309,[393231,2,212276,48700,389551,171903],[[0,381316,165775,426880,118112,309469],[142993,0,219024,390384,495942,371086],[358534,305285,0,318776,372025,16506],[97429,133925,205533,0,242029,516402],[406197,28367,152284,282280,0,35530],[214840,153223,507803,7907,488779,0]],5,6,[[0,6],[1,3],[2,4],[7,8],[9,10],[11]],[524293,4,199494,524305,324815,0,524293,399008,125301,199530,199530,74205]⟩,(524293,4,524305),(12,8,524301),524133,[0,1,2,1,2,0,0,3,3,4,4,5],5⟩
def W15_5_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,312032,0),(0,0,1),(524308,0,312032),(0,1,1),(1,1,1),(1,312033,212277),(524308,524308,99755),(524308,212276,424552),(524308,312032,524308),(1,312032,424554)]
def C15_5_1 : XC := ⟨⟨524309,[393231,2,312030,475657,460191,352421],[[0,381316,24885,145100,501531,87736],[142993,0,162291,276918,28366,200887],[499424,362018,0,62535,199941,293315],[379209,247391,461774,0,329956,389224],[22778,495943,324368,194353,0,172462],[436573,323422,230994,135085,351847,0]],5,6,[[0,6],[1,3],[2,4],[7,8],[9,10],[11]],[524293,4,324787,524305,199522,0,524293,125285,399024,324823,324823,450084]⟩,(524293,4,524305),(12,8,524301),524133,[0,1,2,1,2,0,0,3,3,4,4,5],5⟩
def W15_5_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,212278,0),(0,0,1),(524308,0,212278),(0,1,1),(1,1,1),(1,212279,312031),(524308,524308,424556),(524308,312030,99751),(524308,212278,524308),(1,212278,99753)]
def Gs15_6 : List Pg := [G1, G3, G5, G6, G8]
def C15_6_0 : XC := ⟨⟨524309,[393231,262151,177243,486858,85608,116200],[[0,142993,49766,47667,478749,397906],[381316,0,81146,71497,390965,471530],[474543,443163,0,43819,12439,352766],[476642,452812,480490,0,448964,488186],[45560,133344,511870,75345,0,325825],[126403,52779,171543,36123,198484,0]],5,6,[[0,5],[1,10],[2,7],[3,8],[4,9],[11]],[524293,2,99739,14,173992,16,0,450074,347966,76588,99757,276096]⟩,(524293,2,14),(12,524302,524304),88,[0,1,2,3,4,0,0,2,3,4,1,5],6⟩
def W15_6_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,312032,0),(0,0,1),(524308,0,312032),(0,1,1),(1,1,1),(1,312033,212277),(524308,524308,99755),(524308,212276,424552),(524308,312032,524308),(1,312032,424554)]
def C15_6_1 : XC := ⟨⟨524309,[393231,262151,347065,486858,423930,408256],[[0,142993,331546,47667,236220,317063],[381316,0,371667,71497,157177,124276],[192763,152642,0,123005,82884,88126],[476642,452812,401304,0,3841,250628],[288089,367132,441425,520468,0,55495],[207246,400033,436183,273681,468814,0]],5,6,[[0,5],[1,10],[2,7],[3,8],[4,9],[11]],[524293,2,424540,14,350363,16,0,74195,176399,447663,424558,248155]⟩,(524293,2,14),(12,524302,524304),88,[0,1,2,3,4,0,0,2,3,4,1,5],6⟩
def W15_6_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,212278,0),(0,0,1),(524308,0,212278),(0,1,1),(1,1,1),(1,212279,312031),(524308,524308,424556),(524308,312030,99751),(524308,212278,524308),(1,212278,99753)]
def Gs15_7 : List Pg := [G1, G3, G5, G6, G8]
def C15_7_0 : XC := ⟨⟨524309,[16369,24329,177243,302081,48700,245922],[[0,277370,185213,163608,298975,108572],[246939,0,480424,205673,439158,455231],[339096,43885,0,89034,384245,328614],[360701,318636,435275,0,244062,201997],[225334,85151,140064,280247,0,5947],[415737,69078,195695,322312,518362,0]],5,6,[[0,10],[1,4],[2,6],[3,9],[5,8],[11]],[473243,324797,173974,324813,25528,125301,74235,0,199502,475606,475602,225050]⟩,(473243,324797,324813),(373501,125274,125284),194968,[0,1,2,3,1,4,2,0,4,3,0,5],7⟩
def W15_7_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,312032,0),(0,0,1),(524308,0,312032),(0,1,1),(1,1,1),(1,312033,212277),(524308,524308,99755),(524308,212276,424552),(524308,312032,524308),(1,312032,424554)]
def C15_7_1 : XC := ⟨⟨524309,[407792,499962,347065,256052,475657,103603],[[0,40906,143823,45503,139226,168190],[483403,0,391374,504681,412652,93679],[380486,132935,0,419900,143142,14263],[478806,19628,104409,0,394025,459156],[385083,111657,381167,130284,0,418421],[356119,430630,510046,65153,105888,0]],5,6,[[0,10],[1,4],[2,6],[3,9],[5,8],[11]],[51090,199504,350345,199520,498759,399024,450114,0,324795,48649,48645,299265]⟩,(51090,199504,199520),(150856,398997,399007),329869,[0,1,2,3,1,4,2,0,4,3,0,5],7⟩
def W15_7_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,212278,0),(0,0,1),(524308,0,212278),(0,1,1),(1,1,1),(1,212279,312031),(524308,524308,424556),(524308,312030,99751),(524308,212278,524308),(1,212278,99753)]
def Gs15_8 : List Pg := [G1, G3, G5, G6, G8]
def C15_8_0 : XC := ⟨⟨524309,[361909,21905,486858,165109,48700,488307],[[0,226377,478344,72969,379785,13502],[297932,0,337052,164285,431579,122161],[45965,187257,0,351535,422181,132796],[451340,360024,172774,0,405682,418517],[144524,92730,102128,118627,0,111526],[510807,402148,391513,105792,412783,0]],5,6,[[1,11],[2,9],[3,6],[4,10],[5,7],[0]],[301644,399022,276118,524295,48689,399008,176343,324807,0,197149,197153,99761]⟩,(301644,399022,524295),(225029,273746,5),464154,[5,0,1,2,3,4,2,4,0,1,3,0],8⟩
def W15_8_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,312032,0),(0,0,1),(524308,0,312032),(0,1,1),(1,1,1),(1,312033,212277),(524308,524308,99755),(524308,212276,424552),(524308,312032,524308),(1,312032,424554)]
def C15_8_1 : XC := ⟨⟨524309,[162401,120368,486858,465024,475657,78978],[[0,73408,136277,24869,121947,80573],[450901,0,177227,304815,72678,387107],[388032,347082,0,237997,217522,87962],[499440,219494,286312,0,359467,73184],[402362,451631,306787,164842,0,161943],[443736,137202,436347,451125,362366,0]],5,6,[[1,11],[2,9],[3,6],[4,10],[5,7],[0]],[222625,125299,248177,524295,475646,125285,347910,199514,0,327246,327250,424562]⟩,(222625,125299,524295),(299244,250609,5),59451,[5,0,1,2,3,4,2,4,0,1,3,0],8⟩
def W15_8_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,212278,0),(0,0,1),(524308,0,212278),(0,1,1),(1,1,1),(1,212279,312031),(524308,524308,424556),(524308,312030,99751),(524308,212278,524308),(1,212278,99753)]
def Gs15_9 : List Pg := [G0, G2, G7, G9]
def C15_9_0 : XC := ⟨⟨524309,[21905,302081,85608,389551,77104,376748,308389],[[0,104053,352110,461695,144748,490236,63358],[420256,0,447186,341673,209230,474116,106973],[172199,77123,0,298838,425477,506356,388869],[62614,182636,225471,0,388328,501253,274842],[379561,315079,98832,135981,0,225530,347320],[34073,50193,17953,23056,298779,0,331019],[460951,417336,135440,249467,176989,193290,0]],4,7,[[2,8],[3,7],[4,6],[5,10],[0],[1],[11]],[122942,125283,473267,199496,426905,324779,447721,48703,327160,0,27887,422191]⟩,(122942,125283,199496),(337557,250577,399025),157353,[4,5,0,1,2,3,2,1,0,0,3,6],9⟩
def W15_9_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,312032,0),(0,0,1),(524308,0,312032),(0,1,1),(1,1,1),(1,312033,212277),(524308,524308,99755),(524308,212276,424552),(524308,312032,524308),(1,312032,424554)]
def C15_9_1 : XC := ⟨⟨524309,[120368,256052,423930,460191,77104,147554,317764],[[0,183097,469811,133537,301674,326454,64520],[341212,0,181752,404681,262761,22292,419663],[54498,342557,0,345216,111625,106307,503967],[390772,119628,179093,0,491723,271842,441076],[222635,261548,412684,32586,0,147067,504246],[197855,502017,418002,252467,377242,0,461257],[459789,104646,20342,83233,20063,63052,0]],4,7,[[2,8],[3,7],[4,6],[5,10],[0],[1],[11]],[401469,399006,51114,324789,97300,199486,76646,475660,197063,0,496314,102194]⟩,(401469,399006,324789),(186725,273714,125302),367352,[4,5,0,1,2,3,2,1,0,0,3,6],9⟩
def W15_9_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,212278,0),(0,0,1),(524308,0,212278),(0,1,1),(1,1,1),(1,212279,312031),(524308,524308,424556),(524308,312030,99751),(524308,212278,524308),(1,212278,99753)]
def Gs15_10 : List Pg := [G0, G2, G7, G9]
def C15_10_0 : XC := ⟨⟨524309,[16369,262151,165109,389551,2705,22845,337642],[[0,167132,235932,335137,266337,67927,162649],[357177,0,51279,15684,392772,321582,425366],[288377,473030,0,44336,383992,228989,311538],[189172,508625,479973,0,275117,160520,345186],[257972,131537,140317,249192,0,456909,459104],[456382,202727,295320,363789,67400,0,430647],[361660,98943,212771,179123,65205,93662,0]],4,7,[[0,7],[1,6],[4,8],[5,9],[2],[3],[11]],[99773,524307,18,324781,375845,324779,424552,48707,327156,496422,0,97400]⟩,(99773,524307,324781),(486011,7,125286),426803,[0,1,4,5,2,3,1,0,2,3,0,6],10⟩
def W15_10_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,312032,0),(0,0,1),(524308,0,312032),(0,1,1),(1,1,1),(1,312033,212277),(524308,524308,99755),(524308,212276,424552),(524308,312032,524308),(1,312032,424554)]
def C15_10_1 : XC := ⟨⟨524309,[407792,262151,465024,460191,463349,170322,367471],[[0,374509,171377,202163,405295,343723,88670],[149800,0,421033,226972,343861,480048,55612],[352932,103276,0,505975,231322,256319,143459],[322146,297337,18334,0,517834,43143,83402],[119014,180448,292987,6475,0,149731,308943],[180586,44261,267990,481166,374578,0,461982],[435639,468697,380850,440907,215366,62327,0]],4,7,[[0,7],[1,6],[4,8],[5,9],[2],[3],[11]],[424574,524307,18,199488,148396,199486,99751,475664,197059,27995,0,427005]⟩,(424574,524307,199488),(38319,7,399009),97198,[0,1,4,5,2,3,1,0,2,3,0,6],10⟩
def W15_10_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,212278,0),(0,0,1),(524308,0,212278),(0,1,1),(1,1,1),(1,212279,312031),(524308,524308,424556),(524308,312030,99751),(524308,212278,524308),(1,212278,99753)]
def Gs15_11 : List Pg := []
def C15_11_0 : XC := ⟨⟨524309,[361909,309793,124179,456931,171903,116200,245922,308389,337642],[[0,520979,388383,255787,261862,307530,102315,494028,201885],[3330,0,185401,356520,174449,113803,27196,441032,167992],[135926,338908,0,457253,28817,263633,341081,312038,46943],[268522,167789,67056,0,480310,386570,250040,318305,453668],[262447,349860,495492,43999,0,133621,400278,471454,104796],[216779,410506,260676,137739,390688,0,215488,293237,17888],[421994,497113,183228,274269,124031,308821,0,343373,211570],[30281,83277,212271,206004,52855,231072,180936,0,7707],[322424,356317,477366,70641,419513,506421,312739,516602,0]],2,9,[[1,8],[2,3],[0],[4],[5],[6],[7],[9],[10]],[322418,125287,347944,324817,375863,450104,248213,299259,424548,102118,426909,0]⟩,(322418,125287,324817),(260964,250563,125292),487134,[2,0,1,1,3,4,5,6,0,7,8,0],11⟩
def W15_11_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,312032,0),(0,0,1),(524308,0,312032),(0,1,1),(1,1,1),(1,312033,212277),(524308,524308,99755),(524308,212276,424552),(524308,312032,524308),(1,312032,424554)]
def C15_11_1 : XC := ⟨⟨524309,[162401,116763,124179,492251,352421,408256,103603,317764,367471],[[0,474162,337628,201094,222921,5195,499885,363351,503781],[50147,0,405180,489818,134785,62906,339008,326249,125552],[186681,119129,0,254233,513703,21190,219269,210528,189057],[323215,34491,270076,0,178853,398149,483531,440840,301984],[301388,389524,10606,345456,0,294584,280976,500648,401018],[519114,461403,503119,126160,229725,0,347185,43901,413418],[24424,185301,305040,40778,243333,177124,0,313470,428994],[160958,198060,313781,83469,23661,480408,210839,0,298255],[20528,398757,335252,222325,123291,110891,95315,226054,0]],2,9,[[1,8],[2,3],[0],[4],[5],[6],[7],[9],[10]],[201929,399010,176377,199524,148414,74225,276154,225044,99747,422115,97304,0]⟩,(201929,399010,199524),(263366,273700,399015),37923,[2,0,1,1,3,4,5,6,0,7,8,0],11⟩
def W15_11_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(1,212278,0),(0,0,1),(524308,0,212278),(0,1,1),(1,1,1),(1,212279,312031),(524308,524308,424556),(524308,312030,99751),(524308,212278,524308),(1,212278,99753)]
def rp15 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11]
def Ls15 : List (List ℕ) := [[0,1,2,3,4,5,6,7,8,9,10,11]]
def Y16 : YC where
  p := 524351
  T := [(0,1,6),(0,2,3),(0,4,9),(0,5,11),(0,8,10),(1,2,10),(1,3,11),(1,4,5),(1,7,9),(2,4,6),(2,5,7),(2,8,11),(3,4,8),(3,5,6),(3,7,10),(4,7,11),(5,8,9),(6,7,8),(6,9,10)]
  fr := (0,1,2,4)
  W := [([(0,0,1)],[],[]),([],[(0,0,1)],[]),([],[],[(0,0,1)]),([(0,0,1)],[],[(0,1,1)]),([(0,0,1)],[(0,0,1)],[(0,0,1)]),([(0,1,-1)],[(0,1,-1),(0,0,1)],[(0,1,-1)]),([(0,0,-1)],[(0,0,-1)],[]),([(0,2,1),(0,1,-2)],[(0,2,1),(0,1,-3),(0,0,2)],[(0,2,1),(0,1,-3),(0,0,1)]),([(0,0,-1)],[(0,1,-1),(0,0,1)],[(0,2,1),(0,1,-3),(0,0,1)]),([(0,2,1),(0,1,-2)],[(0,2,1),(0,1,-3),(0,0,1)],[(0,2,1),(0,1,-3),(0,0,1)]),([],[(0,1,-1),(0,0,1)],[(0,2,1),(0,1,-3),(0,0,1)]),([(0,0,-1)],[(0,1,-1),(0,0,1)],[(0,1,-1)])]
  S0 := [(6,0,1,2,4,[(0,0,1)])]
  ps := none
  S1 := []
  pt := (3,0,2,1)
  S2 := [(5,1,4,3,6,[(0,0,1)]),(11,0,5,1,3,[(0,1,1)]),(7,2,5,4,11,[(0,0,1)]),(8,2,11,3,4,[(0,0,1)]),(9,0,4,1,7,[(0,0,1)]),(10,0,8,1,2,[(0,0,1)])]
  main := ⟨[([(0,0,-1)],3,7,10)],[(0,2,2),(0,1,-4),(0,0,1)],[((0,2,5),[(0,1,1),(0,0,-1)],[(0,0,1)])]⟩
  dg := 3
  lc := 2
  c4 := 4
  c3 := -1
  c2 := 0
  c1 := 0
  c0 := 0
  a := 1
  g := []
  rel := ⟨[],[],[]⟩
  exs := []
  sols := [((0,510834),[(1,0,0),(0,1,0),(0,0,1),(1,0,510834),(1,1,1),(13517,13518,13517),(524350,524350,0),(262175,275694,275693),(524350,13518,275693),(262175,275693,275693),(0,13518,275693),(524350,13518,13517)]),((0,13519),[(1,0,0),(0,1,0),(0,0,1),(1,0,13519),(1,1,1),(510832,510833,510832),(524350,524350,0),(262175,248658,248657),(524350,510833,248657),(262175,248657,248657),(0,510833,248657),(524350,510833,510832)])]
def HL16 : List HD := []
def Gs16_0 : List Pg := [G1, G3, G5, G6, G8]
def C16_0_0 : XC := ⟨⟨524351,[262183,87392,131087,494405,425023,284528],[[0,23834,79447,253821,373811,143824],[500517,0,190672,128516,159594,495372],[444904,333679,0,34561,259794,352349],[270530,395835,489790,0,59394,176575],[150540,364757,264557,464957,0,36523],[380527,28979,172002,347776,487828,0]],5,6,[[1,6],[2,3],[4,9],[5,11],[8,10],[7]],[0,524349,18,281045,16,216270,2,216278,216279,216280,216279,216270]⟩,(0,524349,18),(0,524336,3),264,[0,0,1,1,2,3,0,5,4,2,4,3],0⟩
def W16_0_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,0,510834),(1,1,1),(13517,13518,13517),(524350,524350,0),(262175,275694,275693),(524350,13518,275693),(262175,275693,275693),(0,13518,275693),(524350,13518,13517)]
def C16_0_1 : XC := ⟨⟨524351,[262183,87392,131087,415185,255513,314717],[[0,23834,79447,206972,420660,237522],[500517,0,190672,252828,221750,219645],[444904,333679,0,108446,407564,426234],[317379,271523,415905,0,35936,172997],[103691,302601,116787,488415,0,90595],[286829,304706,98117,351354,433756,0]],5,6,[[1,6],[2,3],[4,9],[5,11],[8,10],[7]],[0,524349,18,243342,16,308045,2,308053,308054,308055,308054,308045]⟩,(0,524349,18),(0,524336,3),264,[0,0,1,1,2,3,0,5,4,2,4,3],0⟩
def W16_0_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,0,13519),(1,1,1),(510832,510833,510832),(524350,524350,0),(262175,248658,248657),(524350,510833,248657),(262175,248657,248657),(0,510833,248657),(524350,510833,510832)]
def Gs16_2 : List Pg := [G1, G3, G5, G6, G8]
def C16_2_0 : XC := ⟨⟨524351,[87392,2,486897,10216,148350,450193],[[0,429015,333676,209364,304703,400042],[95336,0,15889,362179,189034,203285],[190675,508462,0,27598,71085,147188],[314987,162172,496753,0,306983,310985],[219648,335317,453266,217368,0,221928],[124309,321066,377163,213366,302423,0]],5,6,[[0,3],[1,10],[4,6],[5,7],[8,11],[9]],[524333,4,0,524333,524337,335117,14,54083,54090,54079,54072,54090]⟩,(524333,4,0),(524348,8,0),524219,[0,1,0,0,2,3,2,3,4,5,1,4],2⟩
def W16_2_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,0,510834),(1,1,1),(13517,13518,13517),(524350,524350,0),(262175,275694,275693),(524350,13518,275693),(262175,275693,275693),(0,13518,275693),(524350,13518,13517)]
def C16_2_1 : XC := ⟨⟨524351,[87392,2,486897,77950,90595,240414],[[0,429015,333676,457988,28976,124315],[95336,0,15889,511738,1638,352844],[190675,508462,0,353752,199042,345385],[66363,12613,170599,0,328585,197474],[495375,522713,325309,195766,0,270633],[400036,171507,178966,326877,253718,0]],5,6,[[0,3],[1,10],[4,6],[5,7],[8,11],[9]],[524333,4,0,524333,524337,189270,14,470290,470297,470286,470279,470297]⟩,(524333,4,0),(524348,8,0),524219,[0,1,0,0,2,3,2,3,4,5,1,4],2⟩
def W16_2_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,0,13519),(1,1,1),(510832,510833,510832),(524350,524350,0),(262175,248658,248657),(524350,510833,248657),(262175,248657,248657),(0,510833,248657),(524350,510833,510832)]
def Gs16_3 : List Pg := [G1, G3, G5, G6, G8]
def C16_3_0 : XC := ⟨⟨524351,[87392,410881,439179,407109,335383,433832],[[0,498802,194102,509092,488512,403463],[25549,0,97299,219499,355950,212450],[330249,427052,0,133107,229910,3040],[15259,304852,391244,0,422231,465427],[35839,168401,294441,102120,0,360722],[120888,311901,521311,58924,163629,0]],5,6,[[0,2],[1,11],[4,8],[5,6],[7,10],[9]],[243306,470281,18,0,189254,308070,335115,121661,27043,175731,270349,27034]⟩,(243306,470281,18),(40551,416200,3),211455,[0,1,0,0,2,3,3,4,2,5,4,1],3⟩
def W16_3_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,0,510834),(1,1,1),(13517,13518,13517),(524350,524350,0),(262175,275694,275693),(524350,13518,275693),(262175,275693,275693),(0,13518,275693),(524350,13518,13517)]
def C16_3_1 : XC := ⟨⟨524351,[87392,113485,207892,389376,255339,284980],[[0,406893,377920,444286,369500,311554],[117458,0,77486,161849,73067,153011],[146431,446865,0,502465,278548,314748],[80065,362502,21886,0,483459,313151],[154851,451284,245803,40892,0,131844],[212797,371340,209603,211200,392507,0]],5,6,[[0,2],[1,11],[4,8],[5,6],[7,10],[9]],[281009,54074,18,0,335101,216295,189268,402688,497322,348614,253980,497313]⟩,(281009,54074,18),(483794,108137,3),313160,[0,1,0,0,2,3,3,4,2,5,4,1],3⟩
def W16_3_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,0,13519),(1,1,1),(510832,510833,510832),(524350,524350,0),(262175,248658,248657),(524350,510833,248657),(262175,248657,248657),(0,510833,248657),(524350,510833,510832)]
def Gs16_6 : List Pg := [G1, G3, G5, G6, G8]
def C16_6_0 : XC := ⟨⟨524351,[262183,486897,407109,408294,151924,237508],[[0,162072,476191,239816,372304,18084],[362279,0,283501,211747,441057,132969],[48160,240850,0,433198,144505,432856],[284535,312604,91153,0,119222,203086],[152047,83294,379846,405129,0,259976],[506267,391382,91495,321265,264375,0]],5,6,[[0,1],[2,4],[3,5],[7,8],[9,10],[11]],[524349,2,524337,189236,524337,335115,0,362144,362144,362142,362142,362151]⟩,(524349,2,524337),(524336,15,5),524131,[0,0,1,2,1,2,0,3,3,4,4,5],6⟩
def W16_6_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,0,510834),(1,1,1),(13517,13518,13517),(524350,524350,0),(262175,275694,275693),(524350,13518,275693),(262175,275693,275693),(0,13518,275693),(524350,13518,13517)]
def C16_6_1 : XC := ⟨⟨524351,[262183,486897,389376,465676,212833,469229],[[0,162072,315102,198732,9042,220257],[362279,0,269453,169603,455105,76777],[209249,254898,0,176953,494249,53359],[325619,354748,347398,0,376527,340319],[515309,69246,30102,147824,0,380142],[304094,447574,470992,184032,144209,0]],5,6,[[0,1],[2,4],[3,5],[7,8],[9,10],[11]],[524349,2,524337,335083,524337,189268,0,162225,162225,162223,162223,162232]⟩,(524349,2,524337),(524336,15,5),524131,[0,0,1,2,1,2,0,3,3,4,4,5],6⟩
def W16_6_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,0,13519),(1,1,1),(510832,510833,510832),(524350,524350,0),(262175,248658,248657),(524350,510833,248657),(262175,248657,248657),(0,510833,248657),(524350,510833,510832)]
def Gs16_7 : List Pg := [G1, G3, G5, G6, G8]
def C16_7_0 : XC := ⟨⟨524351,[454478,10216,335383,455556,408294,284528],[[0,455063,126915,35508,336507,231711],[69288,0,195139,63285,461785,326993],[397436,329212,0,423742,316059,234682],[488843,461066,100609,0,45055,18662],[187844,62566,208292,479296,0,228740],[292640,197358,289669,505689,295611,0]],5,6,[[1,9],[2,5],[3,10],[4,11],[6,8],[0]],[308073,54071,470268,402690,308061,243317,162207,0,343279,470280,127001,108145]⟩,(308073,54071,470268),(162225,370323,154026),242499,[5,0,1,2,3,1,4,0,4,0,2,3],7⟩
def W16_7_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,0,510834),(1,1,1),(13517,13518,13517),(524350,524350,0),(262175,275694,275693),(524350,13518,275693),(262175,275693,275693),(0,13518,275693),(524350,13518,13517)]
def C16_7_1 : XC := ⟨⟨524351,[444415,77950,255339,356341,465676,314717],[[0,236125,278263,59827,450018,101965],[288226,0,210049,222717,300894,197381],[246088,314302,0,291279,29531,337325],[464524,301634,233072,0,431643,267353],[74333,223457,494820,92708,0,390956],[422386,326970,187026,256998,133395,0]],5,6,[[1,9],[2,5],[3,10],[4,11],[6,8],[0]],[216298,470278,54061,121663,216286,281020,362126,0,181063,54073,397361,416208]⟩,(216298,470278,54061),(362144,154035,370314),281676,[5,0,1,2,3,1,4,0,4,0,2,3],7⟩
def W16_7_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,0,13519),(1,1,1),(510832,510833,510832),(524350,524350,0),(262175,248658,248657),(524350,510833,248657),(262175,248657,248657),(0,510833,248657),(524350,510833,510832)]
def Gs16_9 : List Pg := [G0, G2, G7, G9]
def C16_9_0 : XC := ⟨⟨524351,[131087,454478,495579,151924,450193,433832,366561],[[0,314441,56014,48517,200717,352917,390541],[209910,0,363656,56164,202643,378190,370923],[468337,160695,0,314516,20761,391291,97536],[475834,468187,209835,0,18835,509510,343078],[323634,321708,503590,505516,0,141752,159195],[171434,146161,133060,14841,382599,0,119959],[133810,153428,426815,181273,365156,404392,0]],4,7,[[0,4],[1,7],[5,8],[6,10],[2],[3],[11]],[308071,54071,470272,348620,308063,270351,162209,54071,397351,0,181071,162215]⟩,(308071,54071,470272),(162210,370323,154034),242543,[0,1,4,5,0,2,3,1,2,0,3,6],9⟩
def W16_9_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,0,510834),(1,1,1),(13517,13518,13517),(524350,524350,0),(262175,275694,275693),(524350,13518,275693),(262175,275693,275693),(0,13518,275693),(524350,13518,13517)]
def C16_9_1 : XC := ⟨⟨524351,[131087,444415,244682,212833,240414,284980,438429],[[0,346106,277669,414543,105722,321252,453871],[178245,0,17689,338801,28888,316403,167046],[246682,506662,0,376672,455920,61559,140807],[109808,185550,147679,0,8403,321281,177383],[418629,495463,68431,515948,0,321310,242584],[203099,207948,462792,203070,203041,0,193285],[70480,357305,383544,346968,281767,331066,0]],4,7,[[0,4],[1,7],[5,8],[6,10],[2],[3],[11]],[216296,470278,54065,175737,216288,253982,362128,470278,126991,0,343287,362134]⟩,(216296,470278,54065),(362129,154035,370322),281720,[0,1,4,5,0,2,3,1,2,0,3,6],9⟩
def W16_9_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,0,13519),(1,1,1),(510832,510833,510832),(524350,524350,0),(262175,248658,248657),(524350,510833,248657),(262175,248657,248657),(0,510833,248657),(524350,510833,510832)]
def Gs16_11 : List Pg := [G0, G2, G7, G9]
def C16_11_0 : XC := ⟨⟨524351,[494405,410881,148350,455556,237508,366561,129130],[[0,153349,292705,223027,332084,44292,180874],[371002,0,478627,61901,245201,407354,80077],[231646,45724,0,384153,18308,396151,490822],[301324,462450,140198,0,34626,354110,49207],[192267,279150,506043,489725,0,334492,136925],[480059,116997,128200,170241,189859,0,206672],[343477,444274,33529,475144,387426,317679,0]],4,7,[[0,5],[1,3],[2,8],[4,7],[6],[9],[10]],[308081,54070,470261,497317,308061,243316,162200,416206,497306,362136,281036,0]⟩,(308081,54070,470261),(162219,108151,416204),242455,[0,1,2,1,3,0,4,3,2,5,6,0],11⟩
def W16_11_0 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,0,510834),(1,1,1),(13517,13518,13517),(524350,524350,0),(262175,275694,275693),(524350,13518,275693),(262175,275693,275693),(0,13518,275693),(524350,13518,13517)]
def C16_11_1 : XC := ⟨⟨524351,[415185,113485,90595,356341,469229,438429,162174],[[0,180318,136392,158355,478333,384691,152565],[344033,0,284075,224117,88486,450692,15271],[387959,240276,0,92593,267870,509528,414813],[365996,300234,431758,0,298949,170225,427443],[46018,435865,256481,225402,0,407751,74132],[139660,73659,14823,354126,116600,0,113421],[371786,509080,109538,96908,450219,410930,0]],4,7,[[0,5],[1,3],[2,8],[4,7],[6],[9],[10]],[216306,470277,54054,27038,216286,281019,362119,108143,27027,162217,243333,0]⟩,(216306,470277,54054),(362138,416214,108141),281632,[0,1,2,1,3,0,4,3,2,5,6,0],11⟩
def W16_11_1 : List (ℕ×ℕ×ℕ) := [(1,0,0),(0,1,0),(0,0,1),(1,0,13519),(1,1,1),(510832,510833,510832),(524350,524350,0),(262175,248658,248657),(524350,510833,248657),(262175,248657,248657),(0,510833,248657),(524350,510833,510832)]
def rp16 : List ℕ := [0,2,3,6,7,9,11]
def Ls16 : List (List ℕ) := [[0,1,2,3,4,5,6,7,8,9,10,11],[1,0,4,5,2,3,6,8,7,10,9,11]]
set_option maxHeartbeats 40000000 in
theorem ch0_0 : (big Y4 W4_0_0 C4_0_0 Gs4_0 (hardB HL4 0) = true) ∧
    (big Y4 W4_1_0 C4_1_0 Gs4_1 (hardB HL4 1) = true) ∧
    (big Y4 W4_2_0 C4_2_0 Gs4_2 (hardB HL4 2) = true) ∧
    (big Y4 W4_3_0 C4_3_0 Gs4_3 (hardB HL4 3) = true) ∧
    (big Y4 W4_4_0 C4_4_0 Gs4_4 (hardB HL4 4) = true) ∧
    (big Y4 W4_5_0 C4_5_0 Gs4_5 (hardB HL4 5) = true) ∧
    (big Y4 W4_6_0 C4_6_0 Gs4_6 (hardB HL4 6) = true) ∧
    (big Y4 W4_7_0 C4_7_0 Gs4_7 (hardB HL4 7) = true) ∧
    (big Y4 W4_8_0 C4_8_0 Gs4_8 (hardB HL4 8) = true) ∧
    (big Y4 W4_9_0 C4_9_0 Gs4_9 (hardB HL4 9) = true) ∧
    (big Y4 W4_10_0 C4_10_0 Gs4_10 (hardB HL4 10) = true) ∧
    (big Y4 W4_11_0 C4_11_0 Gs4_11 (hardB HL4 11) = true) ∧
    (big Y5 W5_0_0 C5_0_0 Gs5_0 (hardB HL5 0) = true) ∧
    (big Y5 W5_3_0 C5_3_0 Gs5_3 (hardB HL5 3) = true) ∧
    (big Y5 W5_6_0 C5_6_0 Gs5_6 (hardB HL5 6) = true) ∧
    (big Y5 W5_9_0 C5_9_0 Gs5_9 (hardB HL5 9) = true) ∧
    (big Y6 W6_0_0 C6_0_0 Gs6_0 (hardB HL6 0) = true) ∧
    (big Y6 W6_0_3 C6_0_3 Gs6_0 (hardB HL6 0) = true) ∧
    (big Y6 W6_3_1 C6_3_1 Gs6_3 (hardB HL6 3) = true) ∧
    (big Y6 W6_3_4 C6_3_4 Gs6_3 (hardB HL6 3) = true) ∧
    (big Y6 W6_6_2 C6_6_2 Gs6_6 (hardB HL6 6) = true) ∧
    (big Y6 W6_9_0 C6_9_0 Gs6_9 (hardB HL6 9) = true) ∧
    (big Y6 W6_9_3 C6_9_3 Gs6_9 (hardB HL6 9) = true) ∧
    (big Y7 W7_0_1 C7_0_1 Gs7_0 (hardB HL7 0) = true) ∧
    (big Y7 W7_3_1 C7_3_1 Gs7_3 (hardB HL7 3) = true) ∧
    (big Y7 W7_6_1 C7_6_1 Gs7_6 (hardB HL7 6) = true) ∧
    (big Y7 W7_9_1 C7_9_1 Gs7_9 (hardB HL7 9) = true) ∧
    (big Y8 W8_0_1 C8_0_1 Gs8_0 (hardB HL8 0) = true) ∧
    (big Y8 W8_3_1 C8_3_1 Gs8_3 (hardB HL8 3) = true) ∧
    (big Y8 W8_6_1 C8_6_1 Gs8_6 (hardB HL8 6) = true) ∧
    (big Y8 W8_9_1 C8_9_1 Gs8_9 (hardB HL8 9) = true) ∧
    (big Y9 W9_0_1 C9_0_1 Gs9_0 (hardB HL9 0) = true) ∧
    (big Y9 W9_6_0 C9_6_0 Gs9_6 (hardB HL9 6) = true) ∧
    (big Y9 W9_9_1 C9_9_1 Gs9_9 (hardB HL9 9) = true) ∧
    (big Y10 W10_0_2 C10_0_2 Gs10_0 (hardB HL10 0) = true) ∧
    (big Y10 W10_1_0 C10_1_0 Gs10_1 (hardB HL10 1) = true) ∧
    (big Y10 W10_1_3 C10_1_3 Gs10_1 (hardB HL10 1) = true) ∧
    (big Y10 W10_2_1 C10_2_1 Gs10_2 (hardB HL10 2) = true) ∧
    (big Y10 W10_2_4 C10_2_4 Gs10_2 (hardB HL10 2) = true) ∧
    (big Y10 W10_3_2 C10_3_2 Gs10_3 (hardB HL10 3) = true) := by
  have h0 : big Y4 W4_0_0 C4_0_0 Gs4_0 (hardB HL4 0) = true := by decide +kernel
  have h1 : big Y4 W4_1_0 C4_1_0 Gs4_1 (hardB HL4 1) = true := by decide +kernel
  have h2 : big Y4 W4_2_0 C4_2_0 Gs4_2 (hardB HL4 2) = true := by decide +kernel
  have h3 : big Y4 W4_3_0 C4_3_0 Gs4_3 (hardB HL4 3) = true := by decide +kernel
  have h4 : big Y4 W4_4_0 C4_4_0 Gs4_4 (hardB HL4 4) = true := by decide +kernel
  have h5 : big Y4 W4_5_0 C4_5_0 Gs4_5 (hardB HL4 5) = true := by decide +kernel
  have h6 : big Y4 W4_6_0 C4_6_0 Gs4_6 (hardB HL4 6) = true := by decide +kernel
  have h7 : big Y4 W4_7_0 C4_7_0 Gs4_7 (hardB HL4 7) = true := by decide +kernel
  have h8 : big Y4 W4_8_0 C4_8_0 Gs4_8 (hardB HL4 8) = true := by decide +kernel
  have h9 : big Y4 W4_9_0 C4_9_0 Gs4_9 (hardB HL4 9) = true := by decide +kernel
  have h10 : big Y4 W4_10_0 C4_10_0 Gs4_10 (hardB HL4 10) = true := by decide +kernel
  have h11 : big Y4 W4_11_0 C4_11_0 Gs4_11 (hardB HL4 11) = true := by decide +kernel
  have h12 : big Y5 W5_0_0 C5_0_0 Gs5_0 (hardB HL5 0) = true := by decide +kernel
  have h13 : big Y5 W5_3_0 C5_3_0 Gs5_3 (hardB HL5 3) = true := by decide +kernel
  have h14 : big Y5 W5_6_0 C5_6_0 Gs5_6 (hardB HL5 6) = true := by decide +kernel
  have h15 : big Y5 W5_9_0 C5_9_0 Gs5_9 (hardB HL5 9) = true := by decide +kernel
  have h16 : big Y6 W6_0_0 C6_0_0 Gs6_0 (hardB HL6 0) = true := by decide +kernel
  have h17 : big Y6 W6_0_3 C6_0_3 Gs6_0 (hardB HL6 0) = true := by decide +kernel
  have h18 : big Y6 W6_3_1 C6_3_1 Gs6_3 (hardB HL6 3) = true := by decide +kernel
  have h19 : big Y6 W6_3_4 C6_3_4 Gs6_3 (hardB HL6 3) = true := by decide +kernel
  have h20 : big Y6 W6_6_2 C6_6_2 Gs6_6 (hardB HL6 6) = true := by decide +kernel
  have h21 : big Y6 W6_9_0 C6_9_0 Gs6_9 (hardB HL6 9) = true := by decide +kernel
  have h22 : big Y6 W6_9_3 C6_9_3 Gs6_9 (hardB HL6 9) = true := by decide +kernel
  have h23 : big Y7 W7_0_1 C7_0_1 Gs7_0 (hardB HL7 0) = true := by decide +kernel
  have h24 : big Y7 W7_3_1 C7_3_1 Gs7_3 (hardB HL7 3) = true := by decide +kernel
  have h25 : big Y7 W7_6_1 C7_6_1 Gs7_6 (hardB HL7 6) = true := by decide +kernel
  have h26 : big Y7 W7_9_1 C7_9_1 Gs7_9 (hardB HL7 9) = true := by decide +kernel
  have h27 : big Y8 W8_0_1 C8_0_1 Gs8_0 (hardB HL8 0) = true := by decide +kernel
  have h28 : big Y8 W8_3_1 C8_3_1 Gs8_3 (hardB HL8 3) = true := by decide +kernel
  have h29 : big Y8 W8_6_1 C8_6_1 Gs8_6 (hardB HL8 6) = true := by decide +kernel
  have h30 : big Y8 W8_9_1 C8_9_1 Gs8_9 (hardB HL8 9) = true := by decide +kernel
  have h31 : big Y9 W9_0_1 C9_0_1 Gs9_0 (hardB HL9 0) = true := by decide +kernel
  have h32 : big Y9 W9_6_0 C9_6_0 Gs9_6 (hardB HL9 6) = true := by decide +kernel
  have h33 : big Y9 W9_9_1 C9_9_1 Gs9_9 (hardB HL9 9) = true := by decide +kernel
  have h34 : big Y10 W10_0_2 C10_0_2 Gs10_0 (hardB HL10 0) = true := by decide +kernel
  have h35 : big Y10 W10_1_0 C10_1_0 Gs10_1 (hardB HL10 1) = true := by decide +kernel
  have h36 : big Y10 W10_1_3 C10_1_3 Gs10_1 (hardB HL10 1) = true := by decide +kernel
  have h37 : big Y10 W10_2_1 C10_2_1 Gs10_2 (hardB HL10 2) = true := by decide +kernel
  have h38 : big Y10 W10_2_4 C10_2_4 Gs10_2 (hardB HL10 2) = true := by decide +kernel
  have h39 : big Y10 W10_3_2 C10_3_2 Gs10_3 (hardB HL10 3) = true := by decide +kernel
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39⟩
theorem bg4_0_0 : big Y4 W4_0_0 C4_0_0 Gs4_0 (hardB HL4 0) = true := ch0_0.1
theorem bg4_1_0 : big Y4 W4_1_0 C4_1_0 Gs4_1 (hardB HL4 1) = true := ch0_0.2.1
theorem bg4_2_0 : big Y4 W4_2_0 C4_2_0 Gs4_2 (hardB HL4 2) = true := ch0_0.2.2.1
theorem bg4_3_0 : big Y4 W4_3_0 C4_3_0 Gs4_3 (hardB HL4 3) = true := ch0_0.2.2.2.1
theorem bg4_4_0 : big Y4 W4_4_0 C4_4_0 Gs4_4 (hardB HL4 4) = true := ch0_0.2.2.2.2.1
theorem bg4_5_0 : big Y4 W4_5_0 C4_5_0 Gs4_5 (hardB HL4 5) = true := ch0_0.2.2.2.2.2.1
theorem bg4_6_0 : big Y4 W4_6_0 C4_6_0 Gs4_6 (hardB HL4 6) = true := ch0_0.2.2.2.2.2.2.1
theorem bg4_7_0 : big Y4 W4_7_0 C4_7_0 Gs4_7 (hardB HL4 7) = true := ch0_0.2.2.2.2.2.2.2.1
theorem bg4_8_0 : big Y4 W4_8_0 C4_8_0 Gs4_8 (hardB HL4 8) = true := ch0_0.2.2.2.2.2.2.2.2.1
theorem bg4_9_0 : big Y4 W4_9_0 C4_9_0 Gs4_9 (hardB HL4 9) = true := ch0_0.2.2.2.2.2.2.2.2.2.1
theorem bg4_10_0 : big Y4 W4_10_0 C4_10_0 Gs4_10 (hardB HL4 10) = true := ch0_0.2.2.2.2.2.2.2.2.2.2.1
theorem bg4_11_0 : big Y4 W4_11_0 C4_11_0 Gs4_11 (hardB HL4 11) = true := ch0_0.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg5_0_0 : big Y5 W5_0_0 C5_0_0 Gs5_0 (hardB HL5 0) = true := ch0_0.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg5_3_0 : big Y5 W5_3_0 C5_3_0 Gs5_3 (hardB HL5 3) = true := ch0_0.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg5_6_0 : big Y5 W5_6_0 C5_6_0 Gs5_6 (hardB HL5 6) = true := ch0_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg5_9_0 : big Y5 W5_9_0 C5_9_0 Gs5_9 (hardB HL5 9) = true := ch0_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg6_0_0 : big Y6 W6_0_0 C6_0_0 Gs6_0 (hardB HL6 0) = true := ch0_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg6_0_3 : big Y6 W6_0_3 C6_0_3 Gs6_0 (hardB HL6 0) = true := ch0_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg6_3_1 : big Y6 W6_3_1 C6_3_1 Gs6_3 (hardB HL6 3) = true := ch0_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg6_3_4 : big Y6 W6_3_4 C6_3_4 Gs6_3 (hardB HL6 3) = true := ch0_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg6_6_2 : big Y6 W6_6_2 C6_6_2 Gs6_6 (hardB HL6 6) = true := ch0_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg6_9_0 : big Y6 W6_9_0 C6_9_0 Gs6_9 (hardB HL6 9) = true := ch0_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg6_9_3 : big Y6 W6_9_3 C6_9_3 Gs6_9 (hardB HL6 9) = true := ch0_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg7_0_1 : big Y7 W7_0_1 C7_0_1 Gs7_0 (hardB HL7 0) = true := ch0_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg7_3_1 : big Y7 W7_3_1 C7_3_1 Gs7_3 (hardB HL7 3) = true := ch0_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg7_6_1 : big Y7 W7_6_1 C7_6_1 Gs7_6 (hardB HL7 6) = true := ch0_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg7_9_1 : big Y7 W7_9_1 C7_9_1 Gs7_9 (hardB HL7 9) = true := ch0_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg8_0_1 : big Y8 W8_0_1 C8_0_1 Gs8_0 (hardB HL8 0) = true := ch0_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg8_3_1 : big Y8 W8_3_1 C8_3_1 Gs8_3 (hardB HL8 3) = true := ch0_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg8_6_1 : big Y8 W8_6_1 C8_6_1 Gs8_6 (hardB HL8 6) = true := ch0_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg8_9_1 : big Y8 W8_9_1 C8_9_1 Gs8_9 (hardB HL8 9) = true := ch0_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg9_0_1 : big Y9 W9_0_1 C9_0_1 Gs9_0 (hardB HL9 0) = true := ch0_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg9_6_0 : big Y9 W9_6_0 C9_6_0 Gs9_6 (hardB HL9 6) = true := ch0_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg9_9_1 : big Y9 W9_9_1 C9_9_1 Gs9_9 (hardB HL9 9) = true := ch0_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg10_0_2 : big Y10 W10_0_2 C10_0_2 Gs10_0 (hardB HL10 0) = true := ch0_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg10_1_0 : big Y10 W10_1_0 C10_1_0 Gs10_1 (hardB HL10 1) = true := ch0_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg10_1_3 : big Y10 W10_1_3 C10_1_3 Gs10_1 (hardB HL10 1) = true := ch0_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg10_2_1 : big Y10 W10_2_1 C10_2_1 Gs10_2 (hardB HL10 2) = true := ch0_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg10_2_4 : big Y10 W10_2_4 C10_2_4 Gs10_2 (hardB HL10 2) = true := ch0_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg10_3_2 : big Y10 W10_3_2 C10_3_2 Gs10_3 (hardB HL10 3) = true := ch0_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
set_option maxHeartbeats 40000000 in
theorem ch0_1 : (big Y10 W10_4_0 C10_4_0 Gs10_4 (hardB HL10 4) = true) ∧
    (big Y10 W10_4_3 C10_4_3 Gs10_4 (hardB HL10 4) = true) ∧
    (big Y10 W10_5_1 C10_5_1 Gs10_5 (hardB HL10 5) = true) ∧
    (big Y10 W10_5_4 C10_5_4 Gs10_5 (hardB HL10 5) = true) ∧
    (big Y10 W10_6_2 C10_6_2 Gs10_6 (hardB HL10 6) = true) ∧
    (big Y10 W10_7_0 C10_7_0 Gs10_7 (hardB HL10 7) = true) ∧
    (big Y10 W10_7_3 C10_7_3 Gs10_7 (hardB HL10 7) = true) ∧
    (big Y10 W10_8_1 C10_8_1 Gs10_8 (hardB HL10 8) = true) ∧
    (big Y10 W10_8_4 C10_8_4 Gs10_8 (hardB HL10 8) = true) ∧
    (big Y10 W10_9_2 C10_9_2 Gs10_9 (hardB HL10 9) = true) ∧
    (big Y10 W10_10_0 C10_10_0 Gs10_10 (hardB HL10 10) = true) ∧
    (big Y10 W10_10_3 C10_10_3 Gs10_10 (hardB HL10 10) = true) ∧
    (big Y10 W10_11_1 C10_11_1 Gs10_11 (hardB HL10 11) = true) ∧
    (big Y10 W10_11_4 C10_11_4 Gs10_11 (hardB HL10 11) = true) ∧
    (big Y11 W11_1_0 C11_1_0 Gs11_1 (hardB HL11 1) = true) ∧
    (big Y11 W11_2_1 C11_2_1 Gs11_2 (hardB HL11 2) = true) ∧
    (big Y11 W11_4_0 C11_4_0 Gs11_4 (hardB HL11 4) = true) ∧
    (big Y11 W11_5_1 C11_5_1 Gs11_5 (hardB HL11 5) = true) ∧
    (big Y11 W11_7_0 C11_7_0 Gs11_7 (hardB HL11 7) = true) ∧
    (big Y11 W11_8_1 C11_8_1 Gs11_8 (hardB HL11 8) = true) ∧
    (big Y11 W11_10_0 C11_10_0 Gs11_10 (hardB HL11 10) = true) ∧
    (big Y11 W11_11_1 C11_11_1 Gs11_11 (hardB HL11 11) = true) ∧
    (big Y12 W12_0_2 C12_0_2 Gs12_0 (hardB HL12 0) = true) ∧
    (big Y12 W12_1_2 C12_1_2 Gs12_1 (hardB HL12 1) = true) ∧
    (big Y12 W12_2_2 C12_2_2 Gs12_2 (hardB HL12 2) = true) ∧
    (big Y12 W12_3_2 C12_3_2 Gs12_3 (hardB HL12 3) = true) ∧
    (big Y12 W12_4_2 C12_4_2 Gs12_4 (hardB HL12 4) = true) ∧
    (big Y12 W12_5_2 C12_5_2 Gs12_5 (hardB HL12 5) = true) ∧
    (big Y12 W12_6_2 C12_6_2 Gs12_6 (hardB HL12 6) = true) ∧
    (big Y12 W12_7_2 C12_7_2 Gs12_7 (hardB HL12 7) = true) ∧
    (big Y12 W12_8_2 C12_8_2 Gs12_8 (hardB HL12 8) = true) ∧
    (big Y12 W12_9_2 C12_9_2 Gs12_9 (hardB HL12 9) = true) ∧
    (big Y12 W12_10_2 C12_10_2 Gs12_10 (hardB HL12 10) = true) ∧
    (big Y12 W12_11_2 C12_11_2 Gs12_11 (hardB HL12 11) = true) ∧
    (big Y13 W13_1_0 C13_1_0 Gs13_1 (hardB HL13 1) = true) ∧
    (big Y13 W13_2_1 C13_2_1 Gs13_2 (hardB HL13 2) = true) ∧
    (big Y13 W13_4_0 C13_4_0 Gs13_4 (hardB HL13 4) = true) ∧
    (big Y13 W13_5_1 C13_5_1 Gs13_5 (hardB HL13 5) = true) ∧
    (big Y13 W13_7_0 C13_7_0 Gs13_7 (hardB HL13 7) = true) ∧
    (big Y13 W13_8_1 C13_8_1 Gs13_8 (hardB HL13 8) = true) := by
  have h0 : big Y10 W10_4_0 C10_4_0 Gs10_4 (hardB HL10 4) = true := by decide +kernel
  have h1 : big Y10 W10_4_3 C10_4_3 Gs10_4 (hardB HL10 4) = true := by decide +kernel
  have h2 : big Y10 W10_5_1 C10_5_1 Gs10_5 (hardB HL10 5) = true := by decide +kernel
  have h3 : big Y10 W10_5_4 C10_5_4 Gs10_5 (hardB HL10 5) = true := by decide +kernel
  have h4 : big Y10 W10_6_2 C10_6_2 Gs10_6 (hardB HL10 6) = true := by decide +kernel
  have h5 : big Y10 W10_7_0 C10_7_0 Gs10_7 (hardB HL10 7) = true := by decide +kernel
  have h6 : big Y10 W10_7_3 C10_7_3 Gs10_7 (hardB HL10 7) = true := by decide +kernel
  have h7 : big Y10 W10_8_1 C10_8_1 Gs10_8 (hardB HL10 8) = true := by decide +kernel
  have h8 : big Y10 W10_8_4 C10_8_4 Gs10_8 (hardB HL10 8) = true := by decide +kernel
  have h9 : big Y10 W10_9_2 C10_9_2 Gs10_9 (hardB HL10 9) = true := by decide +kernel
  have h10 : big Y10 W10_10_0 C10_10_0 Gs10_10 (hardB HL10 10) = true := by decide +kernel
  have h11 : big Y10 W10_10_3 C10_10_3 Gs10_10 (hardB HL10 10) = true := by decide +kernel
  have h12 : big Y10 W10_11_1 C10_11_1 Gs10_11 (hardB HL10 11) = true := by decide +kernel
  have h13 : big Y10 W10_11_4 C10_11_4 Gs10_11 (hardB HL10 11) = true := by decide +kernel
  have h14 : big Y11 W11_1_0 C11_1_0 Gs11_1 (hardB HL11 1) = true := by decide +kernel
  have h15 : big Y11 W11_2_1 C11_2_1 Gs11_2 (hardB HL11 2) = true := by decide +kernel
  have h16 : big Y11 W11_4_0 C11_4_0 Gs11_4 (hardB HL11 4) = true := by decide +kernel
  have h17 : big Y11 W11_5_1 C11_5_1 Gs11_5 (hardB HL11 5) = true := by decide +kernel
  have h18 : big Y11 W11_7_0 C11_7_0 Gs11_7 (hardB HL11 7) = true := by decide +kernel
  have h19 : big Y11 W11_8_1 C11_8_1 Gs11_8 (hardB HL11 8) = true := by decide +kernel
  have h20 : big Y11 W11_10_0 C11_10_0 Gs11_10 (hardB HL11 10) = true := by decide +kernel
  have h21 : big Y11 W11_11_1 C11_11_1 Gs11_11 (hardB HL11 11) = true := by decide +kernel
  have h22 : big Y12 W12_0_2 C12_0_2 Gs12_0 (hardB HL12 0) = true := by decide +kernel
  have h23 : big Y12 W12_1_2 C12_1_2 Gs12_1 (hardB HL12 1) = true := by decide +kernel
  have h24 : big Y12 W12_2_2 C12_2_2 Gs12_2 (hardB HL12 2) = true := by decide +kernel
  have h25 : big Y12 W12_3_2 C12_3_2 Gs12_3 (hardB HL12 3) = true := by decide +kernel
  have h26 : big Y12 W12_4_2 C12_4_2 Gs12_4 (hardB HL12 4) = true := by decide +kernel
  have h27 : big Y12 W12_5_2 C12_5_2 Gs12_5 (hardB HL12 5) = true := by decide +kernel
  have h28 : big Y12 W12_6_2 C12_6_2 Gs12_6 (hardB HL12 6) = true := by decide +kernel
  have h29 : big Y12 W12_7_2 C12_7_2 Gs12_7 (hardB HL12 7) = true := by decide +kernel
  have h30 : big Y12 W12_8_2 C12_8_2 Gs12_8 (hardB HL12 8) = true := by decide +kernel
  have h31 : big Y12 W12_9_2 C12_9_2 Gs12_9 (hardB HL12 9) = true := by decide +kernel
  have h32 : big Y12 W12_10_2 C12_10_2 Gs12_10 (hardB HL12 10) = true := by decide +kernel
  have h33 : big Y12 W12_11_2 C12_11_2 Gs12_11 (hardB HL12 11) = true := by decide +kernel
  have h34 : big Y13 W13_1_0 C13_1_0 Gs13_1 (hardB HL13 1) = true := by decide +kernel
  have h35 : big Y13 W13_2_1 C13_2_1 Gs13_2 (hardB HL13 2) = true := by decide +kernel
  have h36 : big Y13 W13_4_0 C13_4_0 Gs13_4 (hardB HL13 4) = true := by decide +kernel
  have h37 : big Y13 W13_5_1 C13_5_1 Gs13_5 (hardB HL13 5) = true := by decide +kernel
  have h38 : big Y13 W13_7_0 C13_7_0 Gs13_7 (hardB HL13 7) = true := by decide +kernel
  have h39 : big Y13 W13_8_1 C13_8_1 Gs13_8 (hardB HL13 8) = true := by decide +kernel
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39⟩
theorem bg10_4_0 : big Y10 W10_4_0 C10_4_0 Gs10_4 (hardB HL10 4) = true := ch0_1.1
theorem bg10_4_3 : big Y10 W10_4_3 C10_4_3 Gs10_4 (hardB HL10 4) = true := ch0_1.2.1
theorem bg10_5_1 : big Y10 W10_5_1 C10_5_1 Gs10_5 (hardB HL10 5) = true := ch0_1.2.2.1
theorem bg10_5_4 : big Y10 W10_5_4 C10_5_4 Gs10_5 (hardB HL10 5) = true := ch0_1.2.2.2.1
theorem bg10_6_2 : big Y10 W10_6_2 C10_6_2 Gs10_6 (hardB HL10 6) = true := ch0_1.2.2.2.2.1
theorem bg10_7_0 : big Y10 W10_7_0 C10_7_0 Gs10_7 (hardB HL10 7) = true := ch0_1.2.2.2.2.2.1
theorem bg10_7_3 : big Y10 W10_7_3 C10_7_3 Gs10_7 (hardB HL10 7) = true := ch0_1.2.2.2.2.2.2.1
theorem bg10_8_1 : big Y10 W10_8_1 C10_8_1 Gs10_8 (hardB HL10 8) = true := ch0_1.2.2.2.2.2.2.2.1
theorem bg10_8_4 : big Y10 W10_8_4 C10_8_4 Gs10_8 (hardB HL10 8) = true := ch0_1.2.2.2.2.2.2.2.2.1
theorem bg10_9_2 : big Y10 W10_9_2 C10_9_2 Gs10_9 (hardB HL10 9) = true := ch0_1.2.2.2.2.2.2.2.2.2.1
theorem bg10_10_0 : big Y10 W10_10_0 C10_10_0 Gs10_10 (hardB HL10 10) = true := ch0_1.2.2.2.2.2.2.2.2.2.2.1
theorem bg10_10_3 : big Y10 W10_10_3 C10_10_3 Gs10_10 (hardB HL10 10) = true := ch0_1.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg10_11_1 : big Y10 W10_11_1 C10_11_1 Gs10_11 (hardB HL10 11) = true := ch0_1.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg10_11_4 : big Y10 W10_11_4 C10_11_4 Gs10_11 (hardB HL10 11) = true := ch0_1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg11_1_0 : big Y11 W11_1_0 C11_1_0 Gs11_1 (hardB HL11 1) = true := ch0_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg11_2_1 : big Y11 W11_2_1 C11_2_1 Gs11_2 (hardB HL11 2) = true := ch0_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg11_4_0 : big Y11 W11_4_0 C11_4_0 Gs11_4 (hardB HL11 4) = true := ch0_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg11_5_1 : big Y11 W11_5_1 C11_5_1 Gs11_5 (hardB HL11 5) = true := ch0_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg11_7_0 : big Y11 W11_7_0 C11_7_0 Gs11_7 (hardB HL11 7) = true := ch0_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg11_8_1 : big Y11 W11_8_1 C11_8_1 Gs11_8 (hardB HL11 8) = true := ch0_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg11_10_0 : big Y11 W11_10_0 C11_10_0 Gs11_10 (hardB HL11 10) = true := ch0_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg11_11_1 : big Y11 W11_11_1 C11_11_1 Gs11_11 (hardB HL11 11) = true := ch0_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg12_0_2 : big Y12 W12_0_2 C12_0_2 Gs12_0 (hardB HL12 0) = true := ch0_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg12_1_2 : big Y12 W12_1_2 C12_1_2 Gs12_1 (hardB HL12 1) = true := ch0_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg12_2_2 : big Y12 W12_2_2 C12_2_2 Gs12_2 (hardB HL12 2) = true := ch0_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg12_3_2 : big Y12 W12_3_2 C12_3_2 Gs12_3 (hardB HL12 3) = true := ch0_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg12_4_2 : big Y12 W12_4_2 C12_4_2 Gs12_4 (hardB HL12 4) = true := ch0_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg12_5_2 : big Y12 W12_5_2 C12_5_2 Gs12_5 (hardB HL12 5) = true := ch0_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg12_6_2 : big Y12 W12_6_2 C12_6_2 Gs12_6 (hardB HL12 6) = true := ch0_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg12_7_2 : big Y12 W12_7_2 C12_7_2 Gs12_7 (hardB HL12 7) = true := ch0_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg12_8_2 : big Y12 W12_8_2 C12_8_2 Gs12_8 (hardB HL12 8) = true := ch0_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg12_9_2 : big Y12 W12_9_2 C12_9_2 Gs12_9 (hardB HL12 9) = true := ch0_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg12_10_2 : big Y12 W12_10_2 C12_10_2 Gs12_10 (hardB HL12 10) = true := ch0_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg12_11_2 : big Y12 W12_11_2 C12_11_2 Gs12_11 (hardB HL12 11) = true := ch0_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg13_1_0 : big Y13 W13_1_0 C13_1_0 Gs13_1 (hardB HL13 1) = true := ch0_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg13_2_1 : big Y13 W13_2_1 C13_2_1 Gs13_2 (hardB HL13 2) = true := ch0_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg13_4_0 : big Y13 W13_4_0 C13_4_0 Gs13_4 (hardB HL13 4) = true := ch0_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg13_5_1 : big Y13 W13_5_1 C13_5_1 Gs13_5 (hardB HL13 5) = true := ch0_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg13_7_0 : big Y13 W13_7_0 C13_7_0 Gs13_7 (hardB HL13 7) = true := ch0_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg13_8_1 : big Y13 W13_8_1 C13_8_1 Gs13_8 (hardB HL13 8) = true := ch0_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
set_option maxHeartbeats 40000000 in
theorem ch0_2 : (big Y13 W13_10_0 C13_10_0 Gs13_10 (hardB HL13 10) = true) ∧
    (big Y13 W13_11_1 C13_11_1 Gs13_11 (hardB HL13 11) = true) ∧
    (big Y14 W14_1_0 C14_1_0 Gs14_1 (hardB HL14 1) = true) ∧
    (big Y14 W14_3_1 C14_3_1 Gs14_3 (hardB HL14 3) = true) ∧
    (big Y15 W15_0_0 C15_0_0 Gs15_0 (hardB HL15 0) = true) ∧
    (big Y15 W15_1_1 C15_1_1 Gs15_1 (hardB HL15 1) = true) ∧
    (big Y15 W15_3_0 C15_3_0 Gs15_3 (hardB HL15 3) = true) ∧
    (big Y15 W15_4_1 C15_4_1 Gs15_4 (hardB HL15 4) = true) ∧
    (big Y15 W15_6_0 C15_6_0 Gs15_6 (hardB HL15 6) = true) ∧
    (big Y15 W15_7_1 C15_7_1 Gs15_7 (hardB HL15 7) = true) ∧
    (big Y15 W15_9_0 C15_9_0 Gs15_9 (hardB HL15 9) = true) ∧
    (big Y15 W15_10_1 C15_10_1 Gs15_10 (hardB HL15 10) = true) ∧
    (big Y16 W16_0_0 C16_0_0 Gs16_0 (hardB HL16 0) = true) ∧
    (big Y16 W16_2_1 C16_2_1 Gs16_2 (hardB HL16 2) = true) ∧
    (big Y16 W16_6_0 C16_6_0 Gs16_6 (hardB HL16 6) = true) ∧
    (big Y16 W16_7_1 C16_7_1 Gs16_7 (hardB HL16 7) = true) ∧
    (big Y16 W16_11_0 C16_11_0 Gs16_11 (hardB HL16 11) = true) ∧
    (okXs Tx0 0 Ds0) ∧
    (okXs Tx3 3 Ds3) ∧
    (okU (UU[2]!) Tx2) ∧
    (pc Tx0 D1.G.j = 10) ∧
    (pc Tx1 D4.G.j = 6) ∧
    (pc Tx2 D7.G.j = 8) ∧
    (okF Y4) ∧
    (okD Y4) ∧
    (∀ z ∈ HL4, z.x = 1 → okH Y4 Tx1 z) ∧
    (okXc Y4.p W4_0_0 Y4.T C4_0_0) ∧
    (okXc Y4.p W4_1_0 Y4.T C4_1_0) ∧
    (okXc Y4.p W4_2_0 Y4.T C4_2_0) ∧
    (okXc Y4.p W4_3_0 Y4.T C4_3_0) ∧
    (okXc Y4.p W4_4_0 Y4.T C4_4_0) ∧
    (okXc Y4.p W4_5_0 Y4.T C4_5_0) ∧
    (okXc Y4.p W4_6_0 Y4.T C4_6_0) ∧
    (okXc Y4.p W4_7_0 Y4.T C4_7_0) ∧
    (okXc Y4.p W4_8_0 Y4.T C4_8_0) ∧
    (okXc Y4.p W4_9_0 Y4.T C4_9_0) ∧
    (okXc Y4.p W4_10_0 Y4.T C4_10_0) ∧
    (okXc Y4.p W4_11_0 Y4.T C4_11_0) ∧
    (pc Y4.T 0 = 8) ∧
    (pc Y4.T 3 = 10) := by
  have h0 : big Y13 W13_10_0 C13_10_0 Gs13_10 (hardB HL13 10) = true := by decide +kernel
  have h1 : big Y13 W13_11_1 C13_11_1 Gs13_11 (hardB HL13 11) = true := by decide +kernel
  have h2 : big Y14 W14_1_0 C14_1_0 Gs14_1 (hardB HL14 1) = true := by decide +kernel
  have h3 : big Y14 W14_3_1 C14_3_1 Gs14_3 (hardB HL14 3) = true := by decide +kernel
  have h4 : big Y15 W15_0_0 C15_0_0 Gs15_0 (hardB HL15 0) = true := by decide +kernel
  have h5 : big Y15 W15_1_1 C15_1_1 Gs15_1 (hardB HL15 1) = true := by decide +kernel
  have h6 : big Y15 W15_3_0 C15_3_0 Gs15_3 (hardB HL15 3) = true := by decide +kernel
  have h7 : big Y15 W15_4_1 C15_4_1 Gs15_4 (hardB HL15 4) = true := by decide +kernel
  have h8 : big Y15 W15_6_0 C15_6_0 Gs15_6 (hardB HL15 6) = true := by decide +kernel
  have h9 : big Y15 W15_7_1 C15_7_1 Gs15_7 (hardB HL15 7) = true := by decide +kernel
  have h10 : big Y15 W15_9_0 C15_9_0 Gs15_9 (hardB HL15 9) = true := by decide +kernel
  have h11 : big Y15 W15_10_1 C15_10_1 Gs15_10 (hardB HL15 10) = true := by decide +kernel
  have h12 : big Y16 W16_0_0 C16_0_0 Gs16_0 (hardB HL16 0) = true := by decide +kernel
  have h13 : big Y16 W16_2_1 C16_2_1 Gs16_2 (hardB HL16 2) = true := by decide +kernel
  have h14 : big Y16 W16_6_0 C16_6_0 Gs16_6 (hardB HL16 6) = true := by decide +kernel
  have h15 : big Y16 W16_7_1 C16_7_1 Gs16_7 (hardB HL16 7) = true := by decide +kernel
  have h16 : big Y16 W16_11_0 C16_11_0 Gs16_11 (hardB HL16 11) = true := by decide +kernel
  have h17 : okXs Tx0 0 Ds0 := by decide +kernel
  have h18 : okXs Tx3 3 Ds3 := by decide +kernel
  have h19 : okU (UU[2]!) Tx2 := by decide +kernel
  have h20 : pc Tx0 D1.G.j = 10 := by decide +kernel
  have h21 : pc Tx1 D4.G.j = 6 := by decide +kernel
  have h22 : pc Tx2 D7.G.j = 8 := by decide +kernel
  have h23 : okF Y4 := by decide +kernel
  have h24 : okD Y4 := by decide +kernel
  have h25 : ∀ z ∈ HL4, z.x = 1 → okH Y4 Tx1 z := by decide +kernel
  have h26 : okXc Y4.p W4_0_0 Y4.T C4_0_0 := by decide +kernel
  have h27 : okXc Y4.p W4_1_0 Y4.T C4_1_0 := by decide +kernel
  have h28 : okXc Y4.p W4_2_0 Y4.T C4_2_0 := by decide +kernel
  have h29 : okXc Y4.p W4_3_0 Y4.T C4_3_0 := by decide +kernel
  have h30 : okXc Y4.p W4_4_0 Y4.T C4_4_0 := by decide +kernel
  have h31 : okXc Y4.p W4_5_0 Y4.T C4_5_0 := by decide +kernel
  have h32 : okXc Y4.p W4_6_0 Y4.T C4_6_0 := by decide +kernel
  have h33 : okXc Y4.p W4_7_0 Y4.T C4_7_0 := by decide +kernel
  have h34 : okXc Y4.p W4_8_0 Y4.T C4_8_0 := by decide +kernel
  have h35 : okXc Y4.p W4_9_0 Y4.T C4_9_0 := by decide +kernel
  have h36 : okXc Y4.p W4_10_0 Y4.T C4_10_0 := by decide +kernel
  have h37 : okXc Y4.p W4_11_0 Y4.T C4_11_0 := by decide +kernel
  have h38 : pc Y4.T 0 = 8 := by decide +kernel
  have h39 : pc Y4.T 3 = 10 := by decide +kernel
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39⟩
theorem bg13_10_0 : big Y13 W13_10_0 C13_10_0 Gs13_10 (hardB HL13 10) = true := ch0_2.1
theorem bg13_11_1 : big Y13 W13_11_1 C13_11_1 Gs13_11 (hardB HL13 11) = true := ch0_2.2.1
theorem bg14_1_0 : big Y14 W14_1_0 C14_1_0 Gs14_1 (hardB HL14 1) = true := ch0_2.2.2.1
theorem bg14_3_1 : big Y14 W14_3_1 C14_3_1 Gs14_3 (hardB HL14 3) = true := ch0_2.2.2.2.1
theorem bg15_0_0 : big Y15 W15_0_0 C15_0_0 Gs15_0 (hardB HL15 0) = true := ch0_2.2.2.2.2.1
theorem bg15_1_1 : big Y15 W15_1_1 C15_1_1 Gs15_1 (hardB HL15 1) = true := ch0_2.2.2.2.2.2.1
theorem bg15_3_0 : big Y15 W15_3_0 C15_3_0 Gs15_3 (hardB HL15 3) = true := ch0_2.2.2.2.2.2.2.1
theorem bg15_4_1 : big Y15 W15_4_1 C15_4_1 Gs15_4 (hardB HL15 4) = true := ch0_2.2.2.2.2.2.2.2.1
theorem bg15_6_0 : big Y15 W15_6_0 C15_6_0 Gs15_6 (hardB HL15 6) = true := ch0_2.2.2.2.2.2.2.2.2.1
theorem bg15_7_1 : big Y15 W15_7_1 C15_7_1 Gs15_7 (hardB HL15 7) = true := ch0_2.2.2.2.2.2.2.2.2.2.1
theorem bg15_9_0 : big Y15 W15_9_0 C15_9_0 Gs15_9 (hardB HL15 9) = true := ch0_2.2.2.2.2.2.2.2.2.2.2.1
theorem bg15_10_1 : big Y15 W15_10_1 C15_10_1 Gs15_10 (hardB HL15 10) = true := ch0_2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg16_0_0 : big Y16 W16_0_0 C16_0_0 Gs16_0 (hardB HL16 0) = true := ch0_2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg16_2_1 : big Y16 W16_2_1 C16_2_1 Gs16_2 (hardB HL16 2) = true := ch0_2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg16_6_0 : big Y16 W16_6_0 C16_6_0 Gs16_6 (hardB HL16 6) = true := ch0_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg16_7_1 : big Y16 W16_7_1 C16_7_1 Gs16_7 (hardB HL16 7) = true := ch0_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg16_11_0 : big Y16 W16_11_0 C16_11_0 Gs16_11 (hardB HL16 11) = true := ch0_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem okx0 : okXs Tx0 0 Ds0 := ch0_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem okx3 : okXs Tx3 3 Ds3 := ch0_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ux2 : okU (UU[2]!) Tx2 := ch0_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcx1 : pc Tx0 D1.G.j = 10 := ch0_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcx4 : pc Tx1 D4.G.j = 6 := ch0_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcx7 : pc Tx2 D7.G.j = 8 := ch0_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y4F : okF Y4 := ch0_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y4D : okD Y4 := ch0_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hl4_1 : ∀ z ∈ HL4, z.x = 1 → okH Y4 Tx1 z := ch0_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc4_0_0 : okXc Y4.p W4_0_0 Y4.T C4_0_0 := ch0_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc4_1_0 : okXc Y4.p W4_1_0 Y4.T C4_1_0 := ch0_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc4_2_0 : okXc Y4.p W4_2_0 Y4.T C4_2_0 := ch0_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc4_3_0 : okXc Y4.p W4_3_0 Y4.T C4_3_0 := ch0_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc4_4_0 : okXc Y4.p W4_4_0 Y4.T C4_4_0 := ch0_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc4_5_0 : okXc Y4.p W4_5_0 Y4.T C4_5_0 := ch0_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc4_6_0 : okXc Y4.p W4_6_0 Y4.T C4_6_0 := ch0_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc4_7_0 : okXc Y4.p W4_7_0 Y4.T C4_7_0 := ch0_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc4_8_0 : okXc Y4.p W4_8_0 Y4.T C4_8_0 := ch0_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc4_9_0 : okXc Y4.p W4_9_0 Y4.T C4_9_0 := ch0_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc4_10_0 : okXc Y4.p W4_10_0 Y4.T C4_10_0 := ch0_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc4_11_0 : okXc Y4.p W4_11_0 Y4.T C4_11_0 := ch0_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy4_0 : pc Y4.T 0 = 8 := ch0_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy4_3 : pc Y4.T 3 = 10 := ch0_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
set_option maxHeartbeats 40000000 in
theorem ch0_3 : (pc Y4.T 6 = 10) ∧
    (pc Y4.T 9 = 8) ∧
    ((∀ L ∈ Ls4, okG Y4.T L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp4, e < 12 ∧ ∃ L ∈ Ls4, gl L e = v) ∧
    (∀ D ∈ Ds1, Y4.T.length + D.G.bd ≤ 53) ∧
    (okF Y5) ∧
    (okD Y5) ∧
    (∀ z ∈ HL5, z.x = 1 → okH Y5 Tx1 z) ∧
    (okXc Y5.p W5_0_0 Y5.T C5_0_0) ∧
    (okXc Y5.p W5_3_0 Y5.T C5_3_0) ∧
    (okXc Y5.p W5_6_0 Y5.T C5_6_0) ∧
    (okXc Y5.p W5_9_0 Y5.T C5_9_0) ∧
    (pc Y5.T 0 = 8) ∧
    (pc Y5.T 9 = 8) ∧
    (∀ D ∈ Ds0, Y5.T.length + D.G.bd ≤ 53) ∧
    (∀ D ∈ Ds3, Y5.T.length + D.G.bd ≤ 53) ∧
    (okA Y6) ∧
    (∀ z ∈ HL6, z.x = 0 → okH Y6 Tx0 z) ∧
    (∀ z ∈ HL6, z.x = 3 → okH Y6 Tx3 z) ∧
    (okXc Y6.p W6_0_2 Y6.T C6_0_2) ∧
    (okXc Y6.p W6_3_0 Y6.T C6_3_0) ∧
    (okXc Y6.p W6_3_3 Y6.T C6_3_3) ∧
    (okXc Y6.p W6_6_1 Y6.T C6_6_1) ∧
    (okXc Y6.p W6_6_4 Y6.T C6_6_4) ∧
    (okXc Y6.p W6_9_2 Y6.T C6_9_2) ∧
    (pc Y6.T 0 = 8) ∧
    (pc Y6.T 9 = 8) ∧
    (∀ D ∈ Ds0, Y6.T.length + D.G.bd ≤ 53) ∧
    (∀ D ∈ Ds3, Y6.T.length + D.G.bd ≤ 53) ∧
    (okA Y7) ∧
    (∀ z ∈ HL7, z.x = 0 → okH Y7 Tx0 z) ∧
    (∀ z ∈ HL7, z.x = 3 → okH Y7 Tx3 z) ∧
    (okXc Y7.p W7_0_2 Y7.T C7_0_2) ∧
    (okXc Y7.p W7_3_2 Y7.T C7_3_2) ∧
    (okXc Y7.p W7_6_2 Y7.T C7_6_2) ∧
    (okXc Y7.p W7_9_2 Y7.T C7_9_2) ∧
    (pc Y7.T 6 = 10) ∧
    (okU (UU[7]!) Y7.T) ∧
    (∀ D ∈ Ds2, Y7.T.length + D.G.bd ≤ 53) ∧
    (okN Y8) ∧
    (okT Y8.T) := by
  have h0 : pc Y4.T 6 = 10 := by decide +kernel
  have h1 : pc Y4.T 9 = 8 := by decide +kernel
  have h2 : (∀ L ∈ Ls4, okG Y4.T L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp4, e < 12 ∧ ∃ L ∈ Ls4, gl L e = v := by decide +kernel
  have h3 : ∀ D ∈ Ds1, Y4.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h4 : okF Y5 := by decide +kernel
  have h5 : okD Y5 := by decide +kernel
  have h6 : ∀ z ∈ HL5, z.x = 1 → okH Y5 Tx1 z := by decide +kernel
  have h7 : okXc Y5.p W5_0_0 Y5.T C5_0_0 := by decide +kernel
  have h8 : okXc Y5.p W5_3_0 Y5.T C5_3_0 := by decide +kernel
  have h9 : okXc Y5.p W5_6_0 Y5.T C5_6_0 := by decide +kernel
  have h10 : okXc Y5.p W5_9_0 Y5.T C5_9_0 := by decide +kernel
  have h11 : pc Y5.T 0 = 8 := by decide +kernel
  have h12 : pc Y5.T 9 = 8 := by decide +kernel
  have h13 : ∀ D ∈ Ds0, Y5.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h14 : ∀ D ∈ Ds3, Y5.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h15 : okA Y6 := by decide +kernel
  have h16 : ∀ z ∈ HL6, z.x = 0 → okH Y6 Tx0 z := by decide +kernel
  have h17 : ∀ z ∈ HL6, z.x = 3 → okH Y6 Tx3 z := by decide +kernel
  have h18 : okXc Y6.p W6_0_2 Y6.T C6_0_2 := by decide +kernel
  have h19 : okXc Y6.p W6_3_0 Y6.T C6_3_0 := by decide +kernel
  have h20 : okXc Y6.p W6_3_3 Y6.T C6_3_3 := by decide +kernel
  have h21 : okXc Y6.p W6_6_1 Y6.T C6_6_1 := by decide +kernel
  have h22 : okXc Y6.p W6_6_4 Y6.T C6_6_4 := by decide +kernel
  have h23 : okXc Y6.p W6_9_2 Y6.T C6_9_2 := by decide +kernel
  have h24 : pc Y6.T 0 = 8 := by decide +kernel
  have h25 : pc Y6.T 9 = 8 := by decide +kernel
  have h26 : ∀ D ∈ Ds0, Y6.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h27 : ∀ D ∈ Ds3, Y6.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h28 : okA Y7 := by decide +kernel
  have h29 : ∀ z ∈ HL7, z.x = 0 → okH Y7 Tx0 z := by decide +kernel
  have h30 : ∀ z ∈ HL7, z.x = 3 → okH Y7 Tx3 z := by decide +kernel
  have h31 : okXc Y7.p W7_0_2 Y7.T C7_0_2 := by decide +kernel
  have h32 : okXc Y7.p W7_3_2 Y7.T C7_3_2 := by decide +kernel
  have h33 : okXc Y7.p W7_6_2 Y7.T C7_6_2 := by decide +kernel
  have h34 : okXc Y7.p W7_9_2 Y7.T C7_9_2 := by decide +kernel
  have h35 : pc Y7.T 6 = 10 := by decide +kernel
  have h36 : okU (UU[7]!) Y7.T := by decide +kernel
  have h37 : ∀ D ∈ Ds2, Y7.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h38 : okN Y8 := by decide +kernel
  have h39 : okT Y8.T := by decide +kernel
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39⟩
theorem pcy4_6 : pc Y4.T 6 = 10 := ch0_3.1
theorem pcy4_9 : pc Y4.T 9 = 8 := ch0_3.2.1
theorem hrp4 : (∀ L ∈ Ls4, okG Y4.T L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp4, e < 12 ∧ ∃ L ∈ Ls4, gl L e = v := ch0_3.2.2.1
theorem bd4_1 : ∀ D ∈ Ds1, Y4.T.length + D.G.bd ≤ 53 := ch0_3.2.2.2.1
theorem y5F : okF Y5 := ch0_3.2.2.2.2.1
theorem y5D : okD Y5 := ch0_3.2.2.2.2.2.1
theorem hl5_1 : ∀ z ∈ HL5, z.x = 1 → okH Y5 Tx1 z := ch0_3.2.2.2.2.2.2.1
theorem xc5_0_0 : okXc Y5.p W5_0_0 Y5.T C5_0_0 := ch0_3.2.2.2.2.2.2.2.1
theorem xc5_3_0 : okXc Y5.p W5_3_0 Y5.T C5_3_0 := ch0_3.2.2.2.2.2.2.2.2.1
theorem xc5_6_0 : okXc Y5.p W5_6_0 Y5.T C5_6_0 := ch0_3.2.2.2.2.2.2.2.2.2.1
theorem xc5_9_0 : okXc Y5.p W5_9_0 Y5.T C5_9_0 := ch0_3.2.2.2.2.2.2.2.2.2.2.1
theorem pcy5_0 : pc Y5.T 0 = 8 := ch0_3.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy5_9 : pc Y5.T 9 = 8 := ch0_3.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bd5_0 : ∀ D ∈ Ds0, Y5.T.length + D.G.bd ≤ 53 := ch0_3.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bd5_3 : ∀ D ∈ Ds3, Y5.T.length + D.G.bd ≤ 53 := ch0_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y6A : okA Y6 := ch0_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hl6_0 : ∀ z ∈ HL6, z.x = 0 → okH Y6 Tx0 z := ch0_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hl6_3 : ∀ z ∈ HL6, z.x = 3 → okH Y6 Tx3 z := ch0_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc6_0_2 : okXc Y6.p W6_0_2 Y6.T C6_0_2 := ch0_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc6_3_0 : okXc Y6.p W6_3_0 Y6.T C6_3_0 := ch0_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc6_3_3 : okXc Y6.p W6_3_3 Y6.T C6_3_3 := ch0_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc6_6_1 : okXc Y6.p W6_6_1 Y6.T C6_6_1 := ch0_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc6_6_4 : okXc Y6.p W6_6_4 Y6.T C6_6_4 := ch0_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc6_9_2 : okXc Y6.p W6_9_2 Y6.T C6_9_2 := ch0_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy6_0 : pc Y6.T 0 = 8 := ch0_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy6_9 : pc Y6.T 9 = 8 := ch0_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bd6_0 : ∀ D ∈ Ds0, Y6.T.length + D.G.bd ≤ 53 := ch0_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bd6_3 : ∀ D ∈ Ds3, Y6.T.length + D.G.bd ≤ 53 := ch0_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y7A : okA Y7 := ch0_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hl7_0 : ∀ z ∈ HL7, z.x = 0 → okH Y7 Tx0 z := ch0_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hl7_3 : ∀ z ∈ HL7, z.x = 3 → okH Y7 Tx3 z := ch0_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc7_0_2 : okXc Y7.p W7_0_2 Y7.T C7_0_2 := ch0_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc7_3_2 : okXc Y7.p W7_3_2 Y7.T C7_3_2 := ch0_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc7_6_2 : okXc Y7.p W7_6_2 Y7.T C7_6_2 := ch0_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc7_9_2 : okXc Y7.p W7_9_2 Y7.T C7_9_2 := ch0_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy7_6 : pc Y7.T 6 = 10 := ch0_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem uy7 : okU (UU[7]!) Y7.T := ch0_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bd7_2 : ∀ D ∈ Ds2, Y7.T.length + D.G.bd ≤ 53 := ch0_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y8N : okN Y8 := ch0_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y8T : okT Y8.T := ch0_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
set_option maxHeartbeats 40000000 in
theorem ch0_4 : (∀ z ∈ HL8, z.x = 2 → okH Y8 Tx2 z) ∧
    (okXc Y8.p W8_0_1 Y8.T C8_0_1) ∧
    (okXc Y8.p W8_3_1 Y8.T C8_3_1) ∧
    (okXc Y8.p W8_6_1 Y8.T C8_6_1) ∧
    (okXc Y8.p W8_9_1 Y8.T C8_9_1) ∧
    (pc Y8.T 3 = 10) ∧
    ((∀ L ∈ Ls8, okG Y8.T L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp8, e < 12 ∧ ∃ L ∈ Ls8, gl L e = v) ∧
    (∀ D ∈ Ds1, Y8.T.length + D.G.bd ≤ 53) ∧
    (okF Y9) ∧
    (okD Y9) ∧
    (∀ z ∈ HL9, z.x = 1 → okH Y9 Tx1 z) ∧
    (okXc Y9.p W9_0_0 Y9.T C9_0_0) ∧
    (okXc Y9.p W9_3_1 Y9.T C9_3_1) ∧
    (okXc Y9.p W9_9_0 Y9.T C9_9_0) ∧
    (pc Y9.T 3 = 10) ∧
    ((∀ L ∈ Ls9, okG Y9.T L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp9, e < 12 ∧ ∃ L ∈ Ls9, gl L e = v) ∧
    (∀ D ∈ Ds1, Y9.T.length + D.G.bd ≤ 53) ∧
    (okF Y10) ∧
    (okD Y10) ∧
    (∀ z ∈ HL10, z.x = 1 → okH Y10 Tx1 z) ∧
    (okXc Y10.p W10_0_0 Y10.T C10_0_0) ∧
    (okXc Y10.p W10_0_3 Y10.T C10_0_3) ∧
    (okXc Y10.p W10_1_1 Y10.T C10_1_1) ∧
    (okXc Y10.p W10_1_4 Y10.T C10_1_4) ∧
    (okXc Y10.p W10_2_2 Y10.T C10_2_2) ∧
    (okXc Y10.p W10_3_0 Y10.T C10_3_0) ∧
    (okXc Y10.p W10_3_3 Y10.T C10_3_3) ∧
    (okXc Y10.p W10_4_1 Y10.T C10_4_1) ∧
    (okXc Y10.p W10_4_4 Y10.T C10_4_4) ∧
    (okXc Y10.p W10_5_2 Y10.T C10_5_2) ∧
    (okXc Y10.p W10_6_0 Y10.T C10_6_0) ∧
    (okXc Y10.p W10_6_3 Y10.T C10_6_3) ∧
    (okXc Y10.p W10_7_1 Y10.T C10_7_1) ∧
    (okXc Y10.p W10_7_4 Y10.T C10_7_4) ∧
    (okXc Y10.p W10_8_2 Y10.T C10_8_2) ∧
    (okXc Y10.p W10_9_0 Y10.T C10_9_0) ∧
    (okXc Y10.p W10_9_3 Y10.T C10_9_3) ∧
    (okXc Y10.p W10_10_1 Y10.T C10_10_1) ∧
    (okXc Y10.p W10_10_4 Y10.T C10_10_4) ∧
    (okXc Y10.p W10_11_2 Y10.T C10_11_2) := by
  have h0 : ∀ z ∈ HL8, z.x = 2 → okH Y8 Tx2 z := by decide +kernel
  have h1 : okXc Y8.p W8_0_1 Y8.T C8_0_1 := by decide +kernel
  have h2 : okXc Y8.p W8_3_1 Y8.T C8_3_1 := by decide +kernel
  have h3 : okXc Y8.p W8_6_1 Y8.T C8_6_1 := by decide +kernel
  have h4 : okXc Y8.p W8_9_1 Y8.T C8_9_1 := by decide +kernel
  have h5 : pc Y8.T 3 = 10 := by decide +kernel
  have h6 : (∀ L ∈ Ls8, okG Y8.T L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp8, e < 12 ∧ ∃ L ∈ Ls8, gl L e = v := by decide +kernel
  have h7 : ∀ D ∈ Ds1, Y8.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h8 : okF Y9 := by decide +kernel
  have h9 : okD Y9 := by decide +kernel
  have h10 : ∀ z ∈ HL9, z.x = 1 → okH Y9 Tx1 z := by decide +kernel
  have h11 : okXc Y9.p W9_0_0 Y9.T C9_0_0 := by decide +kernel
  have h12 : okXc Y9.p W9_3_1 Y9.T C9_3_1 := by decide +kernel
  have h13 : okXc Y9.p W9_9_0 Y9.T C9_9_0 := by decide +kernel
  have h14 : pc Y9.T 3 = 10 := by decide +kernel
  have h15 : (∀ L ∈ Ls9, okG Y9.T L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp9, e < 12 ∧ ∃ L ∈ Ls9, gl L e = v := by decide +kernel
  have h16 : ∀ D ∈ Ds1, Y9.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h17 : okF Y10 := by decide +kernel
  have h18 : okD Y10 := by decide +kernel
  have h19 : ∀ z ∈ HL10, z.x = 1 → okH Y10 Tx1 z := by decide +kernel
  have h20 : okXc Y10.p W10_0_0 Y10.T C10_0_0 := by decide +kernel
  have h21 : okXc Y10.p W10_0_3 Y10.T C10_0_3 := by decide +kernel
  have h22 : okXc Y10.p W10_1_1 Y10.T C10_1_1 := by decide +kernel
  have h23 : okXc Y10.p W10_1_4 Y10.T C10_1_4 := by decide +kernel
  have h24 : okXc Y10.p W10_2_2 Y10.T C10_2_2 := by decide +kernel
  have h25 : okXc Y10.p W10_3_0 Y10.T C10_3_0 := by decide +kernel
  have h26 : okXc Y10.p W10_3_3 Y10.T C10_3_3 := by decide +kernel
  have h27 : okXc Y10.p W10_4_1 Y10.T C10_4_1 := by decide +kernel
  have h28 : okXc Y10.p W10_4_4 Y10.T C10_4_4 := by decide +kernel
  have h29 : okXc Y10.p W10_5_2 Y10.T C10_5_2 := by decide +kernel
  have h30 : okXc Y10.p W10_6_0 Y10.T C10_6_0 := by decide +kernel
  have h31 : okXc Y10.p W10_6_3 Y10.T C10_6_3 := by decide +kernel
  have h32 : okXc Y10.p W10_7_1 Y10.T C10_7_1 := by decide +kernel
  have h33 : okXc Y10.p W10_7_4 Y10.T C10_7_4 := by decide +kernel
  have h34 : okXc Y10.p W10_8_2 Y10.T C10_8_2 := by decide +kernel
  have h35 : okXc Y10.p W10_9_0 Y10.T C10_9_0 := by decide +kernel
  have h36 : okXc Y10.p W10_9_3 Y10.T C10_9_3 := by decide +kernel
  have h37 : okXc Y10.p W10_10_1 Y10.T C10_10_1 := by decide +kernel
  have h38 : okXc Y10.p W10_10_4 Y10.T C10_10_4 := by decide +kernel
  have h39 : okXc Y10.p W10_11_2 Y10.T C10_11_2 := by decide +kernel
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39⟩
theorem hl8_2 : ∀ z ∈ HL8, z.x = 2 → okH Y8 Tx2 z := ch0_4.1
theorem xc8_0_1 : okXc Y8.p W8_0_1 Y8.T C8_0_1 := ch0_4.2.1
theorem xc8_3_1 : okXc Y8.p W8_3_1 Y8.T C8_3_1 := ch0_4.2.2.1
theorem xc8_6_1 : okXc Y8.p W8_6_1 Y8.T C8_6_1 := ch0_4.2.2.2.1
theorem xc8_9_1 : okXc Y8.p W8_9_1 Y8.T C8_9_1 := ch0_4.2.2.2.2.1
theorem pcy8_3 : pc Y8.T 3 = 10 := ch0_4.2.2.2.2.2.1
theorem hrp8 : (∀ L ∈ Ls8, okG Y8.T L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp8, e < 12 ∧ ∃ L ∈ Ls8, gl L e = v := ch0_4.2.2.2.2.2.2.1
theorem bd8_1 : ∀ D ∈ Ds1, Y8.T.length + D.G.bd ≤ 53 := ch0_4.2.2.2.2.2.2.2.1
theorem y9F : okF Y9 := ch0_4.2.2.2.2.2.2.2.2.1
theorem y9D : okD Y9 := ch0_4.2.2.2.2.2.2.2.2.2.1
theorem hl9_1 : ∀ z ∈ HL9, z.x = 1 → okH Y9 Tx1 z := ch0_4.2.2.2.2.2.2.2.2.2.2.1
theorem xc9_0_0 : okXc Y9.p W9_0_0 Y9.T C9_0_0 := ch0_4.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc9_3_1 : okXc Y9.p W9_3_1 Y9.T C9_3_1 := ch0_4.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc9_9_0 : okXc Y9.p W9_9_0 Y9.T C9_9_0 := ch0_4.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy9_3 : pc Y9.T 3 = 10 := ch0_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hrp9 : (∀ L ∈ Ls9, okG Y9.T L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp9, e < 12 ∧ ∃ L ∈ Ls9, gl L e = v := ch0_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bd9_1 : ∀ D ∈ Ds1, Y9.T.length + D.G.bd ≤ 53 := ch0_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y10F : okF Y10 := ch0_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y10D : okD Y10 := ch0_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hl10_1 : ∀ z ∈ HL10, z.x = 1 → okH Y10 Tx1 z := ch0_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_0_0 : okXc Y10.p W10_0_0 Y10.T C10_0_0 := ch0_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_0_3 : okXc Y10.p W10_0_3 Y10.T C10_0_3 := ch0_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_1_1 : okXc Y10.p W10_1_1 Y10.T C10_1_1 := ch0_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_1_4 : okXc Y10.p W10_1_4 Y10.T C10_1_4 := ch0_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_2_2 : okXc Y10.p W10_2_2 Y10.T C10_2_2 := ch0_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_3_0 : okXc Y10.p W10_3_0 Y10.T C10_3_0 := ch0_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_3_3 : okXc Y10.p W10_3_3 Y10.T C10_3_3 := ch0_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_4_1 : okXc Y10.p W10_4_1 Y10.T C10_4_1 := ch0_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_4_4 : okXc Y10.p W10_4_4 Y10.T C10_4_4 := ch0_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_5_2 : okXc Y10.p W10_5_2 Y10.T C10_5_2 := ch0_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_6_0 : okXc Y10.p W10_6_0 Y10.T C10_6_0 := ch0_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_6_3 : okXc Y10.p W10_6_3 Y10.T C10_6_3 := ch0_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_7_1 : okXc Y10.p W10_7_1 Y10.T C10_7_1 := ch0_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_7_4 : okXc Y10.p W10_7_4 Y10.T C10_7_4 := ch0_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_8_2 : okXc Y10.p W10_8_2 Y10.T C10_8_2 := ch0_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_9_0 : okXc Y10.p W10_9_0 Y10.T C10_9_0 := ch0_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_9_3 : okXc Y10.p W10_9_3 Y10.T C10_9_3 := ch0_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_10_1 : okXc Y10.p W10_10_1 Y10.T C10_10_1 := ch0_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_10_4 : okXc Y10.p W10_10_4 Y10.T C10_10_4 := ch0_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_11_2 : okXc Y10.p W10_11_2 Y10.T C10_11_2 := ch0_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
set_option maxHeartbeats 40000000 in
theorem ch0_5 : (pc Y10.T 0 = 10) ∧
    (pc Y10.T 3 = 10) ∧
    (pc Y10.T 6 = 10) ∧
    (pc Y10.T 9 = 8) ∧
    ((∀ L ∈ Ls10, okG Y10.T L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp10, e < 12 ∧ ∃ L ∈ Ls10, gl L e = v) ∧
    (∀ D ∈ Ds1, Y10.T.length + D.G.bd ≤ 53) ∧
    (okF Y11) ∧
    (okD Y11) ∧
    (∀ z ∈ HL11, z.x = 1 → okH Y11 Tx1 z) ∧
    (okXc Y11.p W11_0_0 Y11.T C11_0_0) ∧
    (okXc Y11.p W11_1_1 Y11.T C11_1_1) ∧
    (okXc Y11.p W11_3_0 Y11.T C11_3_0) ∧
    (okXc Y11.p W11_4_1 Y11.T C11_4_1) ∧
    (okXc Y11.p W11_6_0 Y11.T C11_6_0) ∧
    (okXc Y11.p W11_7_1 Y11.T C11_7_1) ∧
    (okXc Y11.p W11_9_0 Y11.T C11_9_0) ∧
    (okXc Y11.p W11_10_1 Y11.T C11_10_1) ∧
    (pc Y11.T 0 = 10) ∧
    (pc Y11.T 3 = 10) ∧
    (pc Y11.T 6 = 10) ∧
    (pc Y11.T 9 = 8) ∧
    ((∀ L ∈ Ls11, okG Y11.T L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp11, e < 12 ∧ ∃ L ∈ Ls11, gl L e = v) ∧
    (∀ D ∈ Ds1, Y11.T.length + D.G.bd ≤ 53) ∧
    (okF Y12) ∧
    (okD Y12) ∧
    (∀ z ∈ HL12, z.x = 1 → okH Y12 Tx1 z) ∧
    (okXc Y12.p W12_0_0 Y12.T C12_0_0) ∧
    (okXc Y12.p W12_1_0 Y12.T C12_1_0) ∧
    (okXc Y12.p W12_2_0 Y12.T C12_2_0) ∧
    (okXc Y12.p W12_3_0 Y12.T C12_3_0) ∧
    (okXc Y12.p W12_4_0 Y12.T C12_4_0) ∧
    (okXc Y12.p W12_5_0 Y12.T C12_5_0) ∧
    (okXc Y12.p W12_6_0 Y12.T C12_6_0) ∧
    (okXc Y12.p W12_7_0 Y12.T C12_7_0) ∧
    (okXc Y12.p W12_8_0 Y12.T C12_8_0) ∧
    (okXc Y12.p W12_9_0 Y12.T C12_9_0) ∧
    (okXc Y12.p W12_10_0 Y12.T C12_10_0) ∧
    (okXc Y12.p W12_11_0 Y12.T C12_11_0) ∧
    (pc Y12.T 0 = 10) ∧
    (pc Y12.T 3 = 10) := by
  have h0 : pc Y10.T 0 = 10 := by decide +kernel
  have h1 : pc Y10.T 3 = 10 := by decide +kernel
  have h2 : pc Y10.T 6 = 10 := by decide +kernel
  have h3 : pc Y10.T 9 = 8 := by decide +kernel
  have h4 : (∀ L ∈ Ls10, okG Y10.T L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp10, e < 12 ∧ ∃ L ∈ Ls10, gl L e = v := by decide +kernel
  have h5 : ∀ D ∈ Ds1, Y10.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h6 : okF Y11 := by decide +kernel
  have h7 : okD Y11 := by decide +kernel
  have h8 : ∀ z ∈ HL11, z.x = 1 → okH Y11 Tx1 z := by decide +kernel
  have h9 : okXc Y11.p W11_0_0 Y11.T C11_0_0 := by decide +kernel
  have h10 : okXc Y11.p W11_1_1 Y11.T C11_1_1 := by decide +kernel
  have h11 : okXc Y11.p W11_3_0 Y11.T C11_3_0 := by decide +kernel
  have h12 : okXc Y11.p W11_4_1 Y11.T C11_4_1 := by decide +kernel
  have h13 : okXc Y11.p W11_6_0 Y11.T C11_6_0 := by decide +kernel
  have h14 : okXc Y11.p W11_7_1 Y11.T C11_7_1 := by decide +kernel
  have h15 : okXc Y11.p W11_9_0 Y11.T C11_9_0 := by decide +kernel
  have h16 : okXc Y11.p W11_10_1 Y11.T C11_10_1 := by decide +kernel
  have h17 : pc Y11.T 0 = 10 := by decide +kernel
  have h18 : pc Y11.T 3 = 10 := by decide +kernel
  have h19 : pc Y11.T 6 = 10 := by decide +kernel
  have h20 : pc Y11.T 9 = 8 := by decide +kernel
  have h21 : (∀ L ∈ Ls11, okG Y11.T L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp11, e < 12 ∧ ∃ L ∈ Ls11, gl L e = v := by decide +kernel
  have h22 : ∀ D ∈ Ds1, Y11.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h23 : okF Y12 := by decide +kernel
  have h24 : okD Y12 := by decide +kernel
  have h25 : ∀ z ∈ HL12, z.x = 1 → okH Y12 Tx1 z := by decide +kernel
  have h26 : okXc Y12.p W12_0_0 Y12.T C12_0_0 := by decide +kernel
  have h27 : okXc Y12.p W12_1_0 Y12.T C12_1_0 := by decide +kernel
  have h28 : okXc Y12.p W12_2_0 Y12.T C12_2_0 := by decide +kernel
  have h29 : okXc Y12.p W12_3_0 Y12.T C12_3_0 := by decide +kernel
  have h30 : okXc Y12.p W12_4_0 Y12.T C12_4_0 := by decide +kernel
  have h31 : okXc Y12.p W12_5_0 Y12.T C12_5_0 := by decide +kernel
  have h32 : okXc Y12.p W12_6_0 Y12.T C12_6_0 := by decide +kernel
  have h33 : okXc Y12.p W12_7_0 Y12.T C12_7_0 := by decide +kernel
  have h34 : okXc Y12.p W12_8_0 Y12.T C12_8_0 := by decide +kernel
  have h35 : okXc Y12.p W12_9_0 Y12.T C12_9_0 := by decide +kernel
  have h36 : okXc Y12.p W12_10_0 Y12.T C12_10_0 := by decide +kernel
  have h37 : okXc Y12.p W12_11_0 Y12.T C12_11_0 := by decide +kernel
  have h38 : pc Y12.T 0 = 10 := by decide +kernel
  have h39 : pc Y12.T 3 = 10 := by decide +kernel
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39⟩
theorem pcy10_0 : pc Y10.T 0 = 10 := ch0_5.1
theorem pcy10_3 : pc Y10.T 3 = 10 := ch0_5.2.1
theorem pcy10_6 : pc Y10.T 6 = 10 := ch0_5.2.2.1
theorem pcy10_9 : pc Y10.T 9 = 8 := ch0_5.2.2.2.1
theorem hrp10 : (∀ L ∈ Ls10, okG Y10.T L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp10, e < 12 ∧ ∃ L ∈ Ls10, gl L e = v := ch0_5.2.2.2.2.1
theorem bd10_1 : ∀ D ∈ Ds1, Y10.T.length + D.G.bd ≤ 53 := ch0_5.2.2.2.2.2.1
theorem y11F : okF Y11 := ch0_5.2.2.2.2.2.2.1
theorem y11D : okD Y11 := ch0_5.2.2.2.2.2.2.2.1
theorem hl11_1 : ∀ z ∈ HL11, z.x = 1 → okH Y11 Tx1 z := ch0_5.2.2.2.2.2.2.2.2.1
theorem xc11_0_0 : okXc Y11.p W11_0_0 Y11.T C11_0_0 := ch0_5.2.2.2.2.2.2.2.2.2.1
theorem xc11_1_1 : okXc Y11.p W11_1_1 Y11.T C11_1_1 := ch0_5.2.2.2.2.2.2.2.2.2.2.1
theorem xc11_3_0 : okXc Y11.p W11_3_0 Y11.T C11_3_0 := ch0_5.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc11_4_1 : okXc Y11.p W11_4_1 Y11.T C11_4_1 := ch0_5.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc11_6_0 : okXc Y11.p W11_6_0 Y11.T C11_6_0 := ch0_5.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc11_7_1 : okXc Y11.p W11_7_1 Y11.T C11_7_1 := ch0_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc11_9_0 : okXc Y11.p W11_9_0 Y11.T C11_9_0 := ch0_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc11_10_1 : okXc Y11.p W11_10_1 Y11.T C11_10_1 := ch0_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy11_0 : pc Y11.T 0 = 10 := ch0_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy11_3 : pc Y11.T 3 = 10 := ch0_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy11_6 : pc Y11.T 6 = 10 := ch0_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy11_9 : pc Y11.T 9 = 8 := ch0_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hrp11 : (∀ L ∈ Ls11, okG Y11.T L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp11, e < 12 ∧ ∃ L ∈ Ls11, gl L e = v := ch0_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bd11_1 : ∀ D ∈ Ds1, Y11.T.length + D.G.bd ≤ 53 := ch0_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y12F : okF Y12 := ch0_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y12D : okD Y12 := ch0_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hl12_1 : ∀ z ∈ HL12, z.x = 1 → okH Y12 Tx1 z := ch0_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc12_0_0 : okXc Y12.p W12_0_0 Y12.T C12_0_0 := ch0_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc12_1_0 : okXc Y12.p W12_1_0 Y12.T C12_1_0 := ch0_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc12_2_0 : okXc Y12.p W12_2_0 Y12.T C12_2_0 := ch0_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc12_3_0 : okXc Y12.p W12_3_0 Y12.T C12_3_0 := ch0_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc12_4_0 : okXc Y12.p W12_4_0 Y12.T C12_4_0 := ch0_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc12_5_0 : okXc Y12.p W12_5_0 Y12.T C12_5_0 := ch0_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc12_6_0 : okXc Y12.p W12_6_0 Y12.T C12_6_0 := ch0_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc12_7_0 : okXc Y12.p W12_7_0 Y12.T C12_7_0 := ch0_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc12_8_0 : okXc Y12.p W12_8_0 Y12.T C12_8_0 := ch0_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc12_9_0 : okXc Y12.p W12_9_0 Y12.T C12_9_0 := ch0_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc12_10_0 : okXc Y12.p W12_10_0 Y12.T C12_10_0 := ch0_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc12_11_0 : okXc Y12.p W12_11_0 Y12.T C12_11_0 := ch0_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy12_0 : pc Y12.T 0 = 10 := ch0_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy12_3 : pc Y12.T 3 = 10 := ch0_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
set_option maxHeartbeats 40000000 in
theorem ch0_6 : (pc Y12.T 6 = 10) ∧
    (pc Y12.T 9 = 8) ∧
    ((∀ L ∈ Ls12, okG Y12.T L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp12, e < 12 ∧ ∃ L ∈ Ls12, gl L e = v) ∧
    (∀ D ∈ Ds1, Y12.T.length + D.G.bd ≤ 53) ∧
    (okF Y13) ∧
    (okD Y13) ∧
    (∀ z ∈ HL13, z.x = 1 → okH Y13 Tx1 z) ∧
    (okXc Y13.p W13_0_0 Y13.T C13_0_0) ∧
    (okXc Y13.p W13_1_1 Y13.T C13_1_1) ∧
    (okXc Y13.p W13_3_0 Y13.T C13_3_0) ∧
    (okXc Y13.p W13_4_1 Y13.T C13_4_1) ∧
    (okXc Y13.p W13_6_0 Y13.T C13_6_0) ∧
    (okXc Y13.p W13_7_1 Y13.T C13_7_1) ∧
    (okXc Y13.p W13_9_0 Y13.T C13_9_0) ∧
    (okXc Y13.p W13_10_1 Y13.T C13_10_1) ∧
    (pc Y13.T 0 = 8) ∧
    (pc Y13.T 3 = 10) ∧
    (pc Y13.T 6 = 10) ∧
    (pc Y13.T 9 = 8) ∧
    ((∀ L ∈ Ls13, okG Y13.T L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp13, e < 12 ∧ ∃ L ∈ Ls13, gl L e = v) ∧
    (∀ D ∈ Ds1, Y13.T.length + D.G.bd ≤ 53) ∧
    (okF Y14) ∧
    (okD Y14) ∧
    (∀ z ∈ HL14, z.x = 1 → okH Y14 Tx1 z) ∧
    (okXc Y14.p W14_0_0 Y14.T C14_0_0) ∧
    (okXc Y14.p W14_1_1 Y14.T C14_1_1) ∧
    (okXc Y14.p W14_10_0 Y14.T C14_10_0) ∧
    (pc Y14.T 1 = 10) ∧
    ((∀ L ∈ Ls14, okG Y14.T L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp14, e < 12 ∧ ∃ L ∈ Ls14, gl L e = v) ∧
    (∀ D ∈ Ds1, Y14.T.length + D.G.bd ≤ 53) ∧
    (okF Y15) ∧
    (okD Y15) ∧
    (∀ z ∈ HL15, z.x = 1 → okH Y15 Tx1 z) ∧
    (okXc Y15.p W15_0_0 Y15.T C15_0_0) ∧
    (okXc Y15.p W15_1_1 Y15.T C15_1_1) ∧
    (okXc Y15.p W15_3_0 Y15.T C15_3_0) ∧
    (okXc Y15.p W15_4_1 Y15.T C15_4_1) ∧
    (okXc Y15.p W15_6_0 Y15.T C15_6_0) ∧
    (okXc Y15.p W15_7_1 Y15.T C15_7_1) ∧
    (okXc Y15.p W15_9_0 Y15.T C15_9_0) := by
  have h0 : pc Y12.T 6 = 10 := by decide +kernel
  have h1 : pc Y12.T 9 = 8 := by decide +kernel
  have h2 : (∀ L ∈ Ls12, okG Y12.T L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp12, e < 12 ∧ ∃ L ∈ Ls12, gl L e = v := by decide +kernel
  have h3 : ∀ D ∈ Ds1, Y12.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h4 : okF Y13 := by decide +kernel
  have h5 : okD Y13 := by decide +kernel
  have h6 : ∀ z ∈ HL13, z.x = 1 → okH Y13 Tx1 z := by decide +kernel
  have h7 : okXc Y13.p W13_0_0 Y13.T C13_0_0 := by decide +kernel
  have h8 : okXc Y13.p W13_1_1 Y13.T C13_1_1 := by decide +kernel
  have h9 : okXc Y13.p W13_3_0 Y13.T C13_3_0 := by decide +kernel
  have h10 : okXc Y13.p W13_4_1 Y13.T C13_4_1 := by decide +kernel
  have h11 : okXc Y13.p W13_6_0 Y13.T C13_6_0 := by decide +kernel
  have h12 : okXc Y13.p W13_7_1 Y13.T C13_7_1 := by decide +kernel
  have h13 : okXc Y13.p W13_9_0 Y13.T C13_9_0 := by decide +kernel
  have h14 : okXc Y13.p W13_10_1 Y13.T C13_10_1 := by decide +kernel
  have h15 : pc Y13.T 0 = 8 := by decide +kernel
  have h16 : pc Y13.T 3 = 10 := by decide +kernel
  have h17 : pc Y13.T 6 = 10 := by decide +kernel
  have h18 : pc Y13.T 9 = 8 := by decide +kernel
  have h19 : (∀ L ∈ Ls13, okG Y13.T L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp13, e < 12 ∧ ∃ L ∈ Ls13, gl L e = v := by decide +kernel
  have h20 : ∀ D ∈ Ds1, Y13.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h21 : okF Y14 := by decide +kernel
  have h22 : okD Y14 := by decide +kernel
  have h23 : ∀ z ∈ HL14, z.x = 1 → okH Y14 Tx1 z := by decide +kernel
  have h24 : okXc Y14.p W14_0_0 Y14.T C14_0_0 := by decide +kernel
  have h25 : okXc Y14.p W14_1_1 Y14.T C14_1_1 := by decide +kernel
  have h26 : okXc Y14.p W14_10_0 Y14.T C14_10_0 := by decide +kernel
  have h27 : pc Y14.T 1 = 10 := by decide +kernel
  have h28 : (∀ L ∈ Ls14, okG Y14.T L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp14, e < 12 ∧ ∃ L ∈ Ls14, gl L e = v := by decide +kernel
  have h29 : ∀ D ∈ Ds1, Y14.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h30 : okF Y15 := by decide +kernel
  have h31 : okD Y15 := by decide +kernel
  have h32 : ∀ z ∈ HL15, z.x = 1 → okH Y15 Tx1 z := by decide +kernel
  have h33 : okXc Y15.p W15_0_0 Y15.T C15_0_0 := by decide +kernel
  have h34 : okXc Y15.p W15_1_1 Y15.T C15_1_1 := by decide +kernel
  have h35 : okXc Y15.p W15_3_0 Y15.T C15_3_0 := by decide +kernel
  have h36 : okXc Y15.p W15_4_1 Y15.T C15_4_1 := by decide +kernel
  have h37 : okXc Y15.p W15_6_0 Y15.T C15_6_0 := by decide +kernel
  have h38 : okXc Y15.p W15_7_1 Y15.T C15_7_1 := by decide +kernel
  have h39 : okXc Y15.p W15_9_0 Y15.T C15_9_0 := by decide +kernel
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39⟩
theorem pcy12_6 : pc Y12.T 6 = 10 := ch0_6.1
theorem pcy12_9 : pc Y12.T 9 = 8 := ch0_6.2.1
theorem hrp12 : (∀ L ∈ Ls12, okG Y12.T L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp12, e < 12 ∧ ∃ L ∈ Ls12, gl L e = v := ch0_6.2.2.1
theorem bd12_1 : ∀ D ∈ Ds1, Y12.T.length + D.G.bd ≤ 53 := ch0_6.2.2.2.1
theorem y13F : okF Y13 := ch0_6.2.2.2.2.1
theorem y13D : okD Y13 := ch0_6.2.2.2.2.2.1
theorem hl13_1 : ∀ z ∈ HL13, z.x = 1 → okH Y13 Tx1 z := ch0_6.2.2.2.2.2.2.1
theorem xc13_0_0 : okXc Y13.p W13_0_0 Y13.T C13_0_0 := ch0_6.2.2.2.2.2.2.2.1
theorem xc13_1_1 : okXc Y13.p W13_1_1 Y13.T C13_1_1 := ch0_6.2.2.2.2.2.2.2.2.1
theorem xc13_3_0 : okXc Y13.p W13_3_0 Y13.T C13_3_0 := ch0_6.2.2.2.2.2.2.2.2.2.1
theorem xc13_4_1 : okXc Y13.p W13_4_1 Y13.T C13_4_1 := ch0_6.2.2.2.2.2.2.2.2.2.2.1
theorem xc13_6_0 : okXc Y13.p W13_6_0 Y13.T C13_6_0 := ch0_6.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc13_7_1 : okXc Y13.p W13_7_1 Y13.T C13_7_1 := ch0_6.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc13_9_0 : okXc Y13.p W13_9_0 Y13.T C13_9_0 := ch0_6.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc13_10_1 : okXc Y13.p W13_10_1 Y13.T C13_10_1 := ch0_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy13_0 : pc Y13.T 0 = 8 := ch0_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy13_3 : pc Y13.T 3 = 10 := ch0_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy13_6 : pc Y13.T 6 = 10 := ch0_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy13_9 : pc Y13.T 9 = 8 := ch0_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hrp13 : (∀ L ∈ Ls13, okG Y13.T L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp13, e < 12 ∧ ∃ L ∈ Ls13, gl L e = v := ch0_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bd13_1 : ∀ D ∈ Ds1, Y13.T.length + D.G.bd ≤ 53 := ch0_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y14F : okF Y14 := ch0_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y14D : okD Y14 := ch0_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hl14_1 : ∀ z ∈ HL14, z.x = 1 → okH Y14 Tx1 z := ch0_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc14_0_0 : okXc Y14.p W14_0_0 Y14.T C14_0_0 := ch0_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc14_1_1 : okXc Y14.p W14_1_1 Y14.T C14_1_1 := ch0_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc14_10_0 : okXc Y14.p W14_10_0 Y14.T C14_10_0 := ch0_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy14_1 : pc Y14.T 1 = 10 := ch0_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hrp14 : (∀ L ∈ Ls14, okG Y14.T L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp14, e < 12 ∧ ∃ L ∈ Ls14, gl L e = v := ch0_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bd14_1 : ∀ D ∈ Ds1, Y14.T.length + D.G.bd ≤ 53 := ch0_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y15F : okF Y15 := ch0_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y15D : okD Y15 := ch0_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hl15_1 : ∀ z ∈ HL15, z.x = 1 → okH Y15 Tx1 z := ch0_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc15_0_0 : okXc Y15.p W15_0_0 Y15.T C15_0_0 := ch0_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc15_1_1 : okXc Y15.p W15_1_1 Y15.T C15_1_1 := ch0_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc15_3_0 : okXc Y15.p W15_3_0 Y15.T C15_3_0 := ch0_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc15_4_1 : okXc Y15.p W15_4_1 Y15.T C15_4_1 := ch0_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc15_6_0 : okXc Y15.p W15_6_0 Y15.T C15_6_0 := ch0_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc15_7_1 : okXc Y15.p W15_7_1 Y15.T C15_7_1 := ch0_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc15_9_0 : okXc Y15.p W15_9_0 Y15.T C15_9_0 := ch0_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
set_option maxHeartbeats 40000000 in
theorem ch0_7 : (okXc Y15.p W15_10_1 Y15.T C15_10_1) ∧
    (pc Y15.T 0 = 8) ∧
    (pc Y15.T 3 = 10) ∧
    (pc Y15.T 6 = 10) ∧
    (pc Y15.T 9 = 8) ∧
    ((∀ L ∈ Ls15, okG Y15.T L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp15, e < 12 ∧ ∃ L ∈ Ls15, gl L e = v) ∧
    (∀ D ∈ Ds1, Y15.T.length + D.G.bd ≤ 53) ∧
    (okF Y16) ∧
    (okD Y16) ∧
    (∀ z ∈ HL16, z.x = 1 → okH Y16 Tx1 z) ∧
    (okXc Y16.p W16_0_0 Y16.T C16_0_0) ∧
    (okXc Y16.p W16_2_1 Y16.T C16_2_1) ∧
    (okXc Y16.p W16_6_0 Y16.T C16_6_0) ∧
    (okXc Y16.p W16_7_1 Y16.T C16_7_1) ∧
    (okXc Y16.p W16_11_0 Y16.T C16_11_0) ∧
    (pc Y16.T 2 = 10) ∧
    (pc Y16.T 7 = 10) ∧
    ((∀ L ∈ Ls16, okG Y16.T L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp16, e < 12 ∧ ∃ L ∈ Ls16, gl L e = v) ∧
    (∀ D ∈ Ds1, Y16.T.length + D.G.bd ≤ 53) := by
  have h0 : okXc Y15.p W15_10_1 Y15.T C15_10_1 := by decide +kernel
  have h1 : pc Y15.T 0 = 8 := by decide +kernel
  have h2 : pc Y15.T 3 = 10 := by decide +kernel
  have h3 : pc Y15.T 6 = 10 := by decide +kernel
  have h4 : pc Y15.T 9 = 8 := by decide +kernel
  have h5 : (∀ L ∈ Ls15, okG Y15.T L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp15, e < 12 ∧ ∃ L ∈ Ls15, gl L e = v := by decide +kernel
  have h6 : ∀ D ∈ Ds1, Y15.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h7 : okF Y16 := by decide +kernel
  have h8 : okD Y16 := by decide +kernel
  have h9 : ∀ z ∈ HL16, z.x = 1 → okH Y16 Tx1 z := by decide +kernel
  have h10 : okXc Y16.p W16_0_0 Y16.T C16_0_0 := by decide +kernel
  have h11 : okXc Y16.p W16_2_1 Y16.T C16_2_1 := by decide +kernel
  have h12 : okXc Y16.p W16_6_0 Y16.T C16_6_0 := by decide +kernel
  have h13 : okXc Y16.p W16_7_1 Y16.T C16_7_1 := by decide +kernel
  have h14 : okXc Y16.p W16_11_0 Y16.T C16_11_0 := by decide +kernel
  have h15 : pc Y16.T 2 = 10 := by decide +kernel
  have h16 : pc Y16.T 7 = 10 := by decide +kernel
  have h17 : (∀ L ∈ Ls16, okG Y16.T L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp16, e < 12 ∧ ∃ L ∈ Ls16, gl L e = v := by decide +kernel
  have h18 : ∀ D ∈ Ds1, Y16.T.length + D.G.bd ≤ 53 := by decide +kernel
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩
theorem xc15_10_1 : okXc Y15.p W15_10_1 Y15.T C15_10_1 := ch0_7.1
theorem pcy15_0 : pc Y15.T 0 = 8 := ch0_7.2.1
theorem pcy15_3 : pc Y15.T 3 = 10 := ch0_7.2.2.1
theorem pcy15_6 : pc Y15.T 6 = 10 := ch0_7.2.2.2.1
theorem pcy15_9 : pc Y15.T 9 = 8 := ch0_7.2.2.2.2.1
theorem hrp15 : (∀ L ∈ Ls15, okG Y15.T L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp15, e < 12 ∧ ∃ L ∈ Ls15, gl L e = v := ch0_7.2.2.2.2.2.1
theorem bd15_1 : ∀ D ∈ Ds1, Y15.T.length + D.G.bd ≤ 53 := ch0_7.2.2.2.2.2.2.1
theorem y16F : okF Y16 := ch0_7.2.2.2.2.2.2.2.1
theorem y16D : okD Y16 := ch0_7.2.2.2.2.2.2.2.2.1
theorem hl16_1 : ∀ z ∈ HL16, z.x = 1 → okH Y16 Tx1 z := ch0_7.2.2.2.2.2.2.2.2.2.1
theorem xc16_0_0 : okXc Y16.p W16_0_0 Y16.T C16_0_0 := ch0_7.2.2.2.2.2.2.2.2.2.2.1
theorem xc16_2_1 : okXc Y16.p W16_2_1 Y16.T C16_2_1 := ch0_7.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc16_6_0 : okXc Y16.p W16_6_0 Y16.T C16_6_0 := ch0_7.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc16_7_1 : okXc Y16.p W16_7_1 Y16.T C16_7_1 := ch0_7.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc16_11_0 : okXc Y16.p W16_11_0 Y16.T C16_11_0 := ch0_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy16_2 : pc Y16.T 2 = 10 := ch0_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy16_7 : pc Y16.T 7 = 10 := ch0_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hrp16 : (∀ L ∈ Ls16, okG Y16.T L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp16, e < 12 ∧ ∃ L ∈ Ls16, gl L e = v := ch0_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bd16_1 : ∀ D ∈ Ds1, Y16.T.length + D.G.bd ≤ 53 := ch0_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
set_option maxHeartbeats 40000000 in
theorem ch1_0 : (big Y4 W4_0_1 C4_0_1 Gs4_0 (hardB HL4 0) = true) ∧
    (big Y4 W4_1_1 C4_1_1 Gs4_1 (hardB HL4 1) = true) ∧
    (big Y4 W4_2_1 C4_2_1 Gs4_2 (hardB HL4 2) = true) ∧
    (big Y4 W4_3_1 C4_3_1 Gs4_3 (hardB HL4 3) = true) ∧
    (big Y4 W4_4_1 C4_4_1 Gs4_4 (hardB HL4 4) = true) ∧
    (big Y4 W4_5_1 C4_5_1 Gs4_5 (hardB HL4 5) = true) ∧
    (big Y4 W4_6_1 C4_6_1 Gs4_6 (hardB HL4 6) = true) ∧
    (big Y4 W4_7_1 C4_7_1 Gs4_7 (hardB HL4 7) = true) ∧
    (big Y4 W4_8_1 C4_8_1 Gs4_8 (hardB HL4 8) = true) ∧
    (big Y4 W4_9_1 C4_9_1 Gs4_9 (hardB HL4 9) = true) ∧
    (big Y4 W4_10_1 C4_10_1 Gs4_10 (hardB HL4 10) = true) ∧
    (big Y4 W4_11_1 C4_11_1 Gs4_11 (hardB HL4 11) = true) ∧
    (big Y5 W5_0_1 C5_0_1 Gs5_0 (hardB HL5 0) = true) ∧
    (big Y5 W5_3_1 C5_3_1 Gs5_3 (hardB HL5 3) = true) ∧
    (big Y5 W5_6_1 C5_6_1 Gs5_6 (hardB HL5 6) = true) ∧
    (big Y5 W5_9_1 C5_9_1 Gs5_9 (hardB HL5 9) = true) ∧
    (big Y6 W6_0_1 C6_0_1 Gs6_0 (hardB HL6 0) = true) ∧
    (big Y6 W6_0_4 C6_0_4 Gs6_0 (hardB HL6 0) = true) ∧
    (big Y6 W6_3_2 C6_3_2 Gs6_3 (hardB HL6 3) = true) ∧
    (big Y6 W6_6_0 C6_6_0 Gs6_6 (hardB HL6 6) = true) ∧
    (big Y6 W6_6_3 C6_6_3 Gs6_6 (hardB HL6 6) = true) ∧
    (big Y6 W6_9_1 C6_9_1 Gs6_9 (hardB HL6 9) = true) ∧
    (big Y6 W6_9_4 C6_9_4 Gs6_9 (hardB HL6 9) = true) ∧
    (big Y7 W7_0_2 C7_0_2 Gs7_0 (hardB HL7 0) = true) ∧
    (big Y7 W7_3_2 C7_3_2 Gs7_3 (hardB HL7 3) = true) ∧
    (big Y7 W7_6_2 C7_6_2 Gs7_6 (hardB HL7 6) = true) ∧
    (big Y7 W7_9_2 C7_9_2 Gs7_9 (hardB HL7 9) = true) ∧
    (big Y8 W8_0_2 C8_0_2 Gs8_0 (hardB HL8 0) = true) ∧
    (big Y8 W8_3_2 C8_3_2 Gs8_3 (hardB HL8 3) = true) ∧
    (big Y8 W8_6_2 C8_6_2 Gs8_6 (hardB HL8 6) = true) ∧
    (big Y8 W8_9_2 C8_9_2 Gs8_9 (hardB HL8 9) = true) ∧
    (big Y9 W9_3_0 C9_3_0 Gs9_3 (hardB HL9 3) = true) ∧
    (big Y9 W9_6_1 C9_6_1 Gs9_6 (hardB HL9 6) = true) ∧
    (big Y10 W10_0_0 C10_0_0 Gs10_0 (hardB HL10 0) = true) ∧
    (big Y10 W10_0_3 C10_0_3 Gs10_0 (hardB HL10 0) = true) ∧
    (big Y10 W10_1_1 C10_1_1 Gs10_1 (hardB HL10 1) = true) ∧
    (big Y10 W10_1_4 C10_1_4 Gs10_1 (hardB HL10 1) = true) ∧
    (big Y10 W10_2_2 C10_2_2 Gs10_2 (hardB HL10 2) = true) ∧
    (big Y10 W10_3_0 C10_3_0 Gs10_3 (hardB HL10 3) = true) ∧
    (big Y10 W10_3_3 C10_3_3 Gs10_3 (hardB HL10 3) = true) := by
  have h0 : big Y4 W4_0_1 C4_0_1 Gs4_0 (hardB HL4 0) = true := by decide +kernel
  have h1 : big Y4 W4_1_1 C4_1_1 Gs4_1 (hardB HL4 1) = true := by decide +kernel
  have h2 : big Y4 W4_2_1 C4_2_1 Gs4_2 (hardB HL4 2) = true := by decide +kernel
  have h3 : big Y4 W4_3_1 C4_3_1 Gs4_3 (hardB HL4 3) = true := by decide +kernel
  have h4 : big Y4 W4_4_1 C4_4_1 Gs4_4 (hardB HL4 4) = true := by decide +kernel
  have h5 : big Y4 W4_5_1 C4_5_1 Gs4_5 (hardB HL4 5) = true := by decide +kernel
  have h6 : big Y4 W4_6_1 C4_6_1 Gs4_6 (hardB HL4 6) = true := by decide +kernel
  have h7 : big Y4 W4_7_1 C4_7_1 Gs4_7 (hardB HL4 7) = true := by decide +kernel
  have h8 : big Y4 W4_8_1 C4_8_1 Gs4_8 (hardB HL4 8) = true := by decide +kernel
  have h9 : big Y4 W4_9_1 C4_9_1 Gs4_9 (hardB HL4 9) = true := by decide +kernel
  have h10 : big Y4 W4_10_1 C4_10_1 Gs4_10 (hardB HL4 10) = true := by decide +kernel
  have h11 : big Y4 W4_11_1 C4_11_1 Gs4_11 (hardB HL4 11) = true := by decide +kernel
  have h12 : big Y5 W5_0_1 C5_0_1 Gs5_0 (hardB HL5 0) = true := by decide +kernel
  have h13 : big Y5 W5_3_1 C5_3_1 Gs5_3 (hardB HL5 3) = true := by decide +kernel
  have h14 : big Y5 W5_6_1 C5_6_1 Gs5_6 (hardB HL5 6) = true := by decide +kernel
  have h15 : big Y5 W5_9_1 C5_9_1 Gs5_9 (hardB HL5 9) = true := by decide +kernel
  have h16 : big Y6 W6_0_1 C6_0_1 Gs6_0 (hardB HL6 0) = true := by decide +kernel
  have h17 : big Y6 W6_0_4 C6_0_4 Gs6_0 (hardB HL6 0) = true := by decide +kernel
  have h18 : big Y6 W6_3_2 C6_3_2 Gs6_3 (hardB HL6 3) = true := by decide +kernel
  have h19 : big Y6 W6_6_0 C6_6_0 Gs6_6 (hardB HL6 6) = true := by decide +kernel
  have h20 : big Y6 W6_6_3 C6_6_3 Gs6_6 (hardB HL6 6) = true := by decide +kernel
  have h21 : big Y6 W6_9_1 C6_9_1 Gs6_9 (hardB HL6 9) = true := by decide +kernel
  have h22 : big Y6 W6_9_4 C6_9_4 Gs6_9 (hardB HL6 9) = true := by decide +kernel
  have h23 : big Y7 W7_0_2 C7_0_2 Gs7_0 (hardB HL7 0) = true := by decide +kernel
  have h24 : big Y7 W7_3_2 C7_3_2 Gs7_3 (hardB HL7 3) = true := by decide +kernel
  have h25 : big Y7 W7_6_2 C7_6_2 Gs7_6 (hardB HL7 6) = true := by decide +kernel
  have h26 : big Y7 W7_9_2 C7_9_2 Gs7_9 (hardB HL7 9) = true := by decide +kernel
  have h27 : big Y8 W8_0_2 C8_0_2 Gs8_0 (hardB HL8 0) = true := by decide +kernel
  have h28 : big Y8 W8_3_2 C8_3_2 Gs8_3 (hardB HL8 3) = true := by decide +kernel
  have h29 : big Y8 W8_6_2 C8_6_2 Gs8_6 (hardB HL8 6) = true := by decide +kernel
  have h30 : big Y8 W8_9_2 C8_9_2 Gs8_9 (hardB HL8 9) = true := by decide +kernel
  have h31 : big Y9 W9_3_0 C9_3_0 Gs9_3 (hardB HL9 3) = true := by decide +kernel
  have h32 : big Y9 W9_6_1 C9_6_1 Gs9_6 (hardB HL9 6) = true := by decide +kernel
  have h33 : big Y10 W10_0_0 C10_0_0 Gs10_0 (hardB HL10 0) = true := by decide +kernel
  have h34 : big Y10 W10_0_3 C10_0_3 Gs10_0 (hardB HL10 0) = true := by decide +kernel
  have h35 : big Y10 W10_1_1 C10_1_1 Gs10_1 (hardB HL10 1) = true := by decide +kernel
  have h36 : big Y10 W10_1_4 C10_1_4 Gs10_1 (hardB HL10 1) = true := by decide +kernel
  have h37 : big Y10 W10_2_2 C10_2_2 Gs10_2 (hardB HL10 2) = true := by decide +kernel
  have h38 : big Y10 W10_3_0 C10_3_0 Gs10_3 (hardB HL10 3) = true := by decide +kernel
  have h39 : big Y10 W10_3_3 C10_3_3 Gs10_3 (hardB HL10 3) = true := by decide +kernel
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39⟩
theorem bg4_0_1 : big Y4 W4_0_1 C4_0_1 Gs4_0 (hardB HL4 0) = true := ch1_0.1
theorem bg4_1_1 : big Y4 W4_1_1 C4_1_1 Gs4_1 (hardB HL4 1) = true := ch1_0.2.1
theorem bg4_2_1 : big Y4 W4_2_1 C4_2_1 Gs4_2 (hardB HL4 2) = true := ch1_0.2.2.1
theorem bg4_3_1 : big Y4 W4_3_1 C4_3_1 Gs4_3 (hardB HL4 3) = true := ch1_0.2.2.2.1
theorem bg4_4_1 : big Y4 W4_4_1 C4_4_1 Gs4_4 (hardB HL4 4) = true := ch1_0.2.2.2.2.1
theorem bg4_5_1 : big Y4 W4_5_1 C4_5_1 Gs4_5 (hardB HL4 5) = true := ch1_0.2.2.2.2.2.1
theorem bg4_6_1 : big Y4 W4_6_1 C4_6_1 Gs4_6 (hardB HL4 6) = true := ch1_0.2.2.2.2.2.2.1
theorem bg4_7_1 : big Y4 W4_7_1 C4_7_1 Gs4_7 (hardB HL4 7) = true := ch1_0.2.2.2.2.2.2.2.1
theorem bg4_8_1 : big Y4 W4_8_1 C4_8_1 Gs4_8 (hardB HL4 8) = true := ch1_0.2.2.2.2.2.2.2.2.1
theorem bg4_9_1 : big Y4 W4_9_1 C4_9_1 Gs4_9 (hardB HL4 9) = true := ch1_0.2.2.2.2.2.2.2.2.2.1
theorem bg4_10_1 : big Y4 W4_10_1 C4_10_1 Gs4_10 (hardB HL4 10) = true := ch1_0.2.2.2.2.2.2.2.2.2.2.1
theorem bg4_11_1 : big Y4 W4_11_1 C4_11_1 Gs4_11 (hardB HL4 11) = true := ch1_0.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg5_0_1 : big Y5 W5_0_1 C5_0_1 Gs5_0 (hardB HL5 0) = true := ch1_0.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg5_3_1 : big Y5 W5_3_1 C5_3_1 Gs5_3 (hardB HL5 3) = true := ch1_0.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg5_6_1 : big Y5 W5_6_1 C5_6_1 Gs5_6 (hardB HL5 6) = true := ch1_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg5_9_1 : big Y5 W5_9_1 C5_9_1 Gs5_9 (hardB HL5 9) = true := ch1_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg6_0_1 : big Y6 W6_0_1 C6_0_1 Gs6_0 (hardB HL6 0) = true := ch1_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg6_0_4 : big Y6 W6_0_4 C6_0_4 Gs6_0 (hardB HL6 0) = true := ch1_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg6_3_2 : big Y6 W6_3_2 C6_3_2 Gs6_3 (hardB HL6 3) = true := ch1_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg6_6_0 : big Y6 W6_6_0 C6_6_0 Gs6_6 (hardB HL6 6) = true := ch1_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg6_6_3 : big Y6 W6_6_3 C6_6_3 Gs6_6 (hardB HL6 6) = true := ch1_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg6_9_1 : big Y6 W6_9_1 C6_9_1 Gs6_9 (hardB HL6 9) = true := ch1_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg6_9_4 : big Y6 W6_9_4 C6_9_4 Gs6_9 (hardB HL6 9) = true := ch1_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg7_0_2 : big Y7 W7_0_2 C7_0_2 Gs7_0 (hardB HL7 0) = true := ch1_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg7_3_2 : big Y7 W7_3_2 C7_3_2 Gs7_3 (hardB HL7 3) = true := ch1_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg7_6_2 : big Y7 W7_6_2 C7_6_2 Gs7_6 (hardB HL7 6) = true := ch1_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg7_9_2 : big Y7 W7_9_2 C7_9_2 Gs7_9 (hardB HL7 9) = true := ch1_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg8_0_2 : big Y8 W8_0_2 C8_0_2 Gs8_0 (hardB HL8 0) = true := ch1_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg8_3_2 : big Y8 W8_3_2 C8_3_2 Gs8_3 (hardB HL8 3) = true := ch1_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg8_6_2 : big Y8 W8_6_2 C8_6_2 Gs8_6 (hardB HL8 6) = true := ch1_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg8_9_2 : big Y8 W8_9_2 C8_9_2 Gs8_9 (hardB HL8 9) = true := ch1_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg9_3_0 : big Y9 W9_3_0 C9_3_0 Gs9_3 (hardB HL9 3) = true := ch1_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg9_6_1 : big Y9 W9_6_1 C9_6_1 Gs9_6 (hardB HL9 6) = true := ch1_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg10_0_0 : big Y10 W10_0_0 C10_0_0 Gs10_0 (hardB HL10 0) = true := ch1_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg10_0_3 : big Y10 W10_0_3 C10_0_3 Gs10_0 (hardB HL10 0) = true := ch1_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg10_1_1 : big Y10 W10_1_1 C10_1_1 Gs10_1 (hardB HL10 1) = true := ch1_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg10_1_4 : big Y10 W10_1_4 C10_1_4 Gs10_1 (hardB HL10 1) = true := ch1_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg10_2_2 : big Y10 W10_2_2 C10_2_2 Gs10_2 (hardB HL10 2) = true := ch1_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg10_3_0 : big Y10 W10_3_0 C10_3_0 Gs10_3 (hardB HL10 3) = true := ch1_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg10_3_3 : big Y10 W10_3_3 C10_3_3 Gs10_3 (hardB HL10 3) = true := ch1_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
set_option maxHeartbeats 40000000 in
theorem ch1_1 : (big Y10 W10_4_1 C10_4_1 Gs10_4 (hardB HL10 4) = true) ∧
    (big Y10 W10_4_4 C10_4_4 Gs10_4 (hardB HL10 4) = true) ∧
    (big Y10 W10_5_2 C10_5_2 Gs10_5 (hardB HL10 5) = true) ∧
    (big Y10 W10_6_0 C10_6_0 Gs10_6 (hardB HL10 6) = true) ∧
    (big Y10 W10_6_3 C10_6_3 Gs10_6 (hardB HL10 6) = true) ∧
    (big Y10 W10_7_1 C10_7_1 Gs10_7 (hardB HL10 7) = true) ∧
    (big Y10 W10_7_4 C10_7_4 Gs10_7 (hardB HL10 7) = true) ∧
    (big Y10 W10_8_2 C10_8_2 Gs10_8 (hardB HL10 8) = true) ∧
    (big Y10 W10_9_0 C10_9_0 Gs10_9 (hardB HL10 9) = true) ∧
    (big Y10 W10_9_3 C10_9_3 Gs10_9 (hardB HL10 9) = true) ∧
    (big Y10 W10_10_1 C10_10_1 Gs10_10 (hardB HL10 10) = true) ∧
    (big Y10 W10_10_4 C10_10_4 Gs10_10 (hardB HL10 10) = true) ∧
    (big Y10 W10_11_2 C10_11_2 Gs10_11 (hardB HL10 11) = true) ∧
    (big Y11 W11_0_0 C11_0_0 Gs11_0 (hardB HL11 0) = true) ∧
    (big Y11 W11_1_1 C11_1_1 Gs11_1 (hardB HL11 1) = true) ∧
    (big Y11 W11_3_0 C11_3_0 Gs11_3 (hardB HL11 3) = true) ∧
    (big Y11 W11_4_1 C11_4_1 Gs11_4 (hardB HL11 4) = true) ∧
    (big Y11 W11_6_0 C11_6_0 Gs11_6 (hardB HL11 6) = true) ∧
    (big Y11 W11_7_1 C11_7_1 Gs11_7 (hardB HL11 7) = true) ∧
    (big Y11 W11_9_0 C11_9_0 Gs11_9 (hardB HL11 9) = true) ∧
    (big Y11 W11_10_1 C11_10_1 Gs11_10 (hardB HL11 10) = true) ∧
    (big Y12 W12_0_0 C12_0_0 Gs12_0 (hardB HL12 0) = true) ∧
    (big Y12 W12_1_0 C12_1_0 Gs12_1 (hardB HL12 1) = true) ∧
    (big Y12 W12_2_0 C12_2_0 Gs12_2 (hardB HL12 2) = true) ∧
    (big Y12 W12_3_0 C12_3_0 Gs12_3 (hardB HL12 3) = true) ∧
    (big Y12 W12_4_0 C12_4_0 Gs12_4 (hardB HL12 4) = true) ∧
    (big Y12 W12_5_0 C12_5_0 Gs12_5 (hardB HL12 5) = true) ∧
    (big Y12 W12_6_0 C12_6_0 Gs12_6 (hardB HL12 6) = true) ∧
    (big Y12 W12_7_0 C12_7_0 Gs12_7 (hardB HL12 7) = true) ∧
    (big Y12 W12_8_0 C12_8_0 Gs12_8 (hardB HL12 8) = true) ∧
    (big Y12 W12_9_0 C12_9_0 Gs12_9 (hardB HL12 9) = true) ∧
    (big Y12 W12_10_0 C12_10_0 Gs12_10 (hardB HL12 10) = true) ∧
    (big Y12 W12_11_0 C12_11_0 Gs12_11 (hardB HL12 11) = true) ∧
    (big Y13 W13_0_0 C13_0_0 Gs13_0 (hardB HL13 0) = true) ∧
    (big Y13 W13_1_1 C13_1_1 Gs13_1 (hardB HL13 1) = true) ∧
    (big Y13 W13_3_0 C13_3_0 Gs13_3 (hardB HL13 3) = true) ∧
    (big Y13 W13_4_1 C13_4_1 Gs13_4 (hardB HL13 4) = true) ∧
    (big Y13 W13_6_0 C13_6_0 Gs13_6 (hardB HL13 6) = true) ∧
    (big Y13 W13_7_1 C13_7_1 Gs13_7 (hardB HL13 7) = true) ∧
    (big Y13 W13_9_0 C13_9_0 Gs13_9 (hardB HL13 9) = true) := by
  have h0 : big Y10 W10_4_1 C10_4_1 Gs10_4 (hardB HL10 4) = true := by decide +kernel
  have h1 : big Y10 W10_4_4 C10_4_4 Gs10_4 (hardB HL10 4) = true := by decide +kernel
  have h2 : big Y10 W10_5_2 C10_5_2 Gs10_5 (hardB HL10 5) = true := by decide +kernel
  have h3 : big Y10 W10_6_0 C10_6_0 Gs10_6 (hardB HL10 6) = true := by decide +kernel
  have h4 : big Y10 W10_6_3 C10_6_3 Gs10_6 (hardB HL10 6) = true := by decide +kernel
  have h5 : big Y10 W10_7_1 C10_7_1 Gs10_7 (hardB HL10 7) = true := by decide +kernel
  have h6 : big Y10 W10_7_4 C10_7_4 Gs10_7 (hardB HL10 7) = true := by decide +kernel
  have h7 : big Y10 W10_8_2 C10_8_2 Gs10_8 (hardB HL10 8) = true := by decide +kernel
  have h8 : big Y10 W10_9_0 C10_9_0 Gs10_9 (hardB HL10 9) = true := by decide +kernel
  have h9 : big Y10 W10_9_3 C10_9_3 Gs10_9 (hardB HL10 9) = true := by decide +kernel
  have h10 : big Y10 W10_10_1 C10_10_1 Gs10_10 (hardB HL10 10) = true := by decide +kernel
  have h11 : big Y10 W10_10_4 C10_10_4 Gs10_10 (hardB HL10 10) = true := by decide +kernel
  have h12 : big Y10 W10_11_2 C10_11_2 Gs10_11 (hardB HL10 11) = true := by decide +kernel
  have h13 : big Y11 W11_0_0 C11_0_0 Gs11_0 (hardB HL11 0) = true := by decide +kernel
  have h14 : big Y11 W11_1_1 C11_1_1 Gs11_1 (hardB HL11 1) = true := by decide +kernel
  have h15 : big Y11 W11_3_0 C11_3_0 Gs11_3 (hardB HL11 3) = true := by decide +kernel
  have h16 : big Y11 W11_4_1 C11_4_1 Gs11_4 (hardB HL11 4) = true := by decide +kernel
  have h17 : big Y11 W11_6_0 C11_6_0 Gs11_6 (hardB HL11 6) = true := by decide +kernel
  have h18 : big Y11 W11_7_1 C11_7_1 Gs11_7 (hardB HL11 7) = true := by decide +kernel
  have h19 : big Y11 W11_9_0 C11_9_0 Gs11_9 (hardB HL11 9) = true := by decide +kernel
  have h20 : big Y11 W11_10_1 C11_10_1 Gs11_10 (hardB HL11 10) = true := by decide +kernel
  have h21 : big Y12 W12_0_0 C12_0_0 Gs12_0 (hardB HL12 0) = true := by decide +kernel
  have h22 : big Y12 W12_1_0 C12_1_0 Gs12_1 (hardB HL12 1) = true := by decide +kernel
  have h23 : big Y12 W12_2_0 C12_2_0 Gs12_2 (hardB HL12 2) = true := by decide +kernel
  have h24 : big Y12 W12_3_0 C12_3_0 Gs12_3 (hardB HL12 3) = true := by decide +kernel
  have h25 : big Y12 W12_4_0 C12_4_0 Gs12_4 (hardB HL12 4) = true := by decide +kernel
  have h26 : big Y12 W12_5_0 C12_5_0 Gs12_5 (hardB HL12 5) = true := by decide +kernel
  have h27 : big Y12 W12_6_0 C12_6_0 Gs12_6 (hardB HL12 6) = true := by decide +kernel
  have h28 : big Y12 W12_7_0 C12_7_0 Gs12_7 (hardB HL12 7) = true := by decide +kernel
  have h29 : big Y12 W12_8_0 C12_8_0 Gs12_8 (hardB HL12 8) = true := by decide +kernel
  have h30 : big Y12 W12_9_0 C12_9_0 Gs12_9 (hardB HL12 9) = true := by decide +kernel
  have h31 : big Y12 W12_10_0 C12_10_0 Gs12_10 (hardB HL12 10) = true := by decide +kernel
  have h32 : big Y12 W12_11_0 C12_11_0 Gs12_11 (hardB HL12 11) = true := by decide +kernel
  have h33 : big Y13 W13_0_0 C13_0_0 Gs13_0 (hardB HL13 0) = true := by decide +kernel
  have h34 : big Y13 W13_1_1 C13_1_1 Gs13_1 (hardB HL13 1) = true := by decide +kernel
  have h35 : big Y13 W13_3_0 C13_3_0 Gs13_3 (hardB HL13 3) = true := by decide +kernel
  have h36 : big Y13 W13_4_1 C13_4_1 Gs13_4 (hardB HL13 4) = true := by decide +kernel
  have h37 : big Y13 W13_6_0 C13_6_0 Gs13_6 (hardB HL13 6) = true := by decide +kernel
  have h38 : big Y13 W13_7_1 C13_7_1 Gs13_7 (hardB HL13 7) = true := by decide +kernel
  have h39 : big Y13 W13_9_0 C13_9_0 Gs13_9 (hardB HL13 9) = true := by decide +kernel
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39⟩
theorem bg10_4_1 : big Y10 W10_4_1 C10_4_1 Gs10_4 (hardB HL10 4) = true := ch1_1.1
theorem bg10_4_4 : big Y10 W10_4_4 C10_4_4 Gs10_4 (hardB HL10 4) = true := ch1_1.2.1
theorem bg10_5_2 : big Y10 W10_5_2 C10_5_2 Gs10_5 (hardB HL10 5) = true := ch1_1.2.2.1
theorem bg10_6_0 : big Y10 W10_6_0 C10_6_0 Gs10_6 (hardB HL10 6) = true := ch1_1.2.2.2.1
theorem bg10_6_3 : big Y10 W10_6_3 C10_6_3 Gs10_6 (hardB HL10 6) = true := ch1_1.2.2.2.2.1
theorem bg10_7_1 : big Y10 W10_7_1 C10_7_1 Gs10_7 (hardB HL10 7) = true := ch1_1.2.2.2.2.2.1
theorem bg10_7_4 : big Y10 W10_7_4 C10_7_4 Gs10_7 (hardB HL10 7) = true := ch1_1.2.2.2.2.2.2.1
theorem bg10_8_2 : big Y10 W10_8_2 C10_8_2 Gs10_8 (hardB HL10 8) = true := ch1_1.2.2.2.2.2.2.2.1
theorem bg10_9_0 : big Y10 W10_9_0 C10_9_0 Gs10_9 (hardB HL10 9) = true := ch1_1.2.2.2.2.2.2.2.2.1
theorem bg10_9_3 : big Y10 W10_9_3 C10_9_3 Gs10_9 (hardB HL10 9) = true := ch1_1.2.2.2.2.2.2.2.2.2.1
theorem bg10_10_1 : big Y10 W10_10_1 C10_10_1 Gs10_10 (hardB HL10 10) = true := ch1_1.2.2.2.2.2.2.2.2.2.2.1
theorem bg10_10_4 : big Y10 W10_10_4 C10_10_4 Gs10_10 (hardB HL10 10) = true := ch1_1.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg10_11_2 : big Y10 W10_11_2 C10_11_2 Gs10_11 (hardB HL10 11) = true := ch1_1.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg11_0_0 : big Y11 W11_0_0 C11_0_0 Gs11_0 (hardB HL11 0) = true := ch1_1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg11_1_1 : big Y11 W11_1_1 C11_1_1 Gs11_1 (hardB HL11 1) = true := ch1_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg11_3_0 : big Y11 W11_3_0 C11_3_0 Gs11_3 (hardB HL11 3) = true := ch1_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg11_4_1 : big Y11 W11_4_1 C11_4_1 Gs11_4 (hardB HL11 4) = true := ch1_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg11_6_0 : big Y11 W11_6_0 C11_6_0 Gs11_6 (hardB HL11 6) = true := ch1_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg11_7_1 : big Y11 W11_7_1 C11_7_1 Gs11_7 (hardB HL11 7) = true := ch1_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg11_9_0 : big Y11 W11_9_0 C11_9_0 Gs11_9 (hardB HL11 9) = true := ch1_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg11_10_1 : big Y11 W11_10_1 C11_10_1 Gs11_10 (hardB HL11 10) = true := ch1_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg12_0_0 : big Y12 W12_0_0 C12_0_0 Gs12_0 (hardB HL12 0) = true := ch1_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg12_1_0 : big Y12 W12_1_0 C12_1_0 Gs12_1 (hardB HL12 1) = true := ch1_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg12_2_0 : big Y12 W12_2_0 C12_2_0 Gs12_2 (hardB HL12 2) = true := ch1_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg12_3_0 : big Y12 W12_3_0 C12_3_0 Gs12_3 (hardB HL12 3) = true := ch1_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg12_4_0 : big Y12 W12_4_0 C12_4_0 Gs12_4 (hardB HL12 4) = true := ch1_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg12_5_0 : big Y12 W12_5_0 C12_5_0 Gs12_5 (hardB HL12 5) = true := ch1_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg12_6_0 : big Y12 W12_6_0 C12_6_0 Gs12_6 (hardB HL12 6) = true := ch1_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg12_7_0 : big Y12 W12_7_0 C12_7_0 Gs12_7 (hardB HL12 7) = true := ch1_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg12_8_0 : big Y12 W12_8_0 C12_8_0 Gs12_8 (hardB HL12 8) = true := ch1_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg12_9_0 : big Y12 W12_9_0 C12_9_0 Gs12_9 (hardB HL12 9) = true := ch1_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg12_10_0 : big Y12 W12_10_0 C12_10_0 Gs12_10 (hardB HL12 10) = true := ch1_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg12_11_0 : big Y12 W12_11_0 C12_11_0 Gs12_11 (hardB HL12 11) = true := ch1_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg13_0_0 : big Y13 W13_0_0 C13_0_0 Gs13_0 (hardB HL13 0) = true := ch1_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg13_1_1 : big Y13 W13_1_1 C13_1_1 Gs13_1 (hardB HL13 1) = true := ch1_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg13_3_0 : big Y13 W13_3_0 C13_3_0 Gs13_3 (hardB HL13 3) = true := ch1_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg13_4_1 : big Y13 W13_4_1 C13_4_1 Gs13_4 (hardB HL13 4) = true := ch1_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg13_6_0 : big Y13 W13_6_0 C13_6_0 Gs13_6 (hardB HL13 6) = true := ch1_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg13_7_1 : big Y13 W13_7_1 C13_7_1 Gs13_7 (hardB HL13 7) = true := ch1_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg13_9_0 : big Y13 W13_9_0 C13_9_0 Gs13_9 (hardB HL13 9) = true := ch1_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
set_option maxHeartbeats 40000000 in
theorem ch1_2 : (big Y13 W13_10_1 C13_10_1 Gs13_10 (hardB HL13 10) = true) ∧
    (big Y14 W14_0_0 C14_0_0 Gs14_0 (hardB HL14 0) = true) ∧
    (big Y14 W14_1_1 C14_1_1 Gs14_1 (hardB HL14 1) = true) ∧
    (big Y14 W14_10_0 C14_10_0 Gs14_10 (hardB HL14 10) = true) ∧
    (big Y15 W15_0_1 C15_0_1 Gs15_0 (hardB HL15 0) = true) ∧
    (big Y15 W15_2_0 C15_2_0 Gs15_2 (hardB HL15 2) = true) ∧
    (big Y15 W15_3_1 C15_3_1 Gs15_3 (hardB HL15 3) = true) ∧
    (big Y15 W15_5_0 C15_5_0 Gs15_5 (hardB HL15 5) = true) ∧
    (big Y15 W15_6_1 C15_6_1 Gs15_6 (hardB HL15 6) = true) ∧
    (big Y15 W15_8_0 C15_8_0 Gs15_8 (hardB HL15 8) = true) ∧
    (big Y15 W15_9_1 C15_9_1 Gs15_9 (hardB HL15 9) = true) ∧
    (big Y15 W15_11_0 C15_11_0 Gs15_11 (hardB HL15 11) = true) ∧
    (big Y16 W16_0_1 C16_0_1 Gs16_0 (hardB HL16 0) = true) ∧
    (big Y16 W16_3_0 C16_3_0 Gs16_3 (hardB HL16 3) = true) ∧
    (big Y16 W16_6_1 C16_6_1 Gs16_6 (hardB HL16 6) = true) ∧
    (big Y16 W16_9_0 C16_9_0 Gs16_9 (hardB HL16 9) = true) ∧
    (big Y16 W16_11_1 C16_11_1 Gs16_11 (hardB HL16 11) = true) ∧
    (okXs Tx1 1 Ds1) ∧
    (okU (UU[0]!) Tx0) ∧
    (okU (UU[3]!) Tx3) ∧
    (pc Tx0 D2.G.j = 8) ∧
    (pc Tx2 D5.G.j = 10) ∧
    (pc Tx3 D8.G.j = 10) ∧
    (okN Y4) ∧
    (okT Y4.T) ∧
    (∀ z ∈ HL4, z.x = 2 → okH Y4 Tx2 z) ∧
    (okXc Y4.p W4_0_1 Y4.T C4_0_1) ∧
    (okXc Y4.p W4_1_1 Y4.T C4_1_1) ∧
    (okXc Y4.p W4_2_1 Y4.T C4_2_1) ∧
    (okXc Y4.p W4_3_1 Y4.T C4_3_1) ∧
    (okXc Y4.p W4_4_1 Y4.T C4_4_1) ∧
    (okXc Y4.p W4_5_1 Y4.T C4_5_1) ∧
    (okXc Y4.p W4_6_1 Y4.T C4_6_1) ∧
    (okXc Y4.p W4_7_1 Y4.T C4_7_1) ∧
    (okXc Y4.p W4_8_1 Y4.T C4_8_1) ∧
    (okXc Y4.p W4_9_1 Y4.T C4_9_1) ∧
    (okXc Y4.p W4_10_1 Y4.T C4_10_1) ∧
    (okXc Y4.p W4_11_1 Y4.T C4_11_1) ∧
    (pc Y4.T 1 = 10) ∧
    (pc Y4.T 4 = 10) := by
  have h0 : big Y13 W13_10_1 C13_10_1 Gs13_10 (hardB HL13 10) = true := by decide +kernel
  have h1 : big Y14 W14_0_0 C14_0_0 Gs14_0 (hardB HL14 0) = true := by decide +kernel
  have h2 : big Y14 W14_1_1 C14_1_1 Gs14_1 (hardB HL14 1) = true := by decide +kernel
  have h3 : big Y14 W14_10_0 C14_10_0 Gs14_10 (hardB HL14 10) = true := by decide +kernel
  have h4 : big Y15 W15_0_1 C15_0_1 Gs15_0 (hardB HL15 0) = true := by decide +kernel
  have h5 : big Y15 W15_2_0 C15_2_0 Gs15_2 (hardB HL15 2) = true := by decide +kernel
  have h6 : big Y15 W15_3_1 C15_3_1 Gs15_3 (hardB HL15 3) = true := by decide +kernel
  have h7 : big Y15 W15_5_0 C15_5_0 Gs15_5 (hardB HL15 5) = true := by decide +kernel
  have h8 : big Y15 W15_6_1 C15_6_1 Gs15_6 (hardB HL15 6) = true := by decide +kernel
  have h9 : big Y15 W15_8_0 C15_8_0 Gs15_8 (hardB HL15 8) = true := by decide +kernel
  have h10 : big Y15 W15_9_1 C15_9_1 Gs15_9 (hardB HL15 9) = true := by decide +kernel
  have h11 : big Y15 W15_11_0 C15_11_0 Gs15_11 (hardB HL15 11) = true := by decide +kernel
  have h12 : big Y16 W16_0_1 C16_0_1 Gs16_0 (hardB HL16 0) = true := by decide +kernel
  have h13 : big Y16 W16_3_0 C16_3_0 Gs16_3 (hardB HL16 3) = true := by decide +kernel
  have h14 : big Y16 W16_6_1 C16_6_1 Gs16_6 (hardB HL16 6) = true := by decide +kernel
  have h15 : big Y16 W16_9_0 C16_9_0 Gs16_9 (hardB HL16 9) = true := by decide +kernel
  have h16 : big Y16 W16_11_1 C16_11_1 Gs16_11 (hardB HL16 11) = true := by decide +kernel
  have h17 : okXs Tx1 1 Ds1 := by decide +kernel
  have h18 : okU (UU[0]!) Tx0 := by decide +kernel
  have h19 : okU (UU[3]!) Tx3 := by decide +kernel
  have h20 : pc Tx0 D2.G.j = 8 := by decide +kernel
  have h21 : pc Tx2 D5.G.j = 10 := by decide +kernel
  have h22 : pc Tx3 D8.G.j = 10 := by decide +kernel
  have h23 : okN Y4 := by decide +kernel
  have h24 : okT Y4.T := by decide +kernel
  have h25 : ∀ z ∈ HL4, z.x = 2 → okH Y4 Tx2 z := by decide +kernel
  have h26 : okXc Y4.p W4_0_1 Y4.T C4_0_1 := by decide +kernel
  have h27 : okXc Y4.p W4_1_1 Y4.T C4_1_1 := by decide +kernel
  have h28 : okXc Y4.p W4_2_1 Y4.T C4_2_1 := by decide +kernel
  have h29 : okXc Y4.p W4_3_1 Y4.T C4_3_1 := by decide +kernel
  have h30 : okXc Y4.p W4_4_1 Y4.T C4_4_1 := by decide +kernel
  have h31 : okXc Y4.p W4_5_1 Y4.T C4_5_1 := by decide +kernel
  have h32 : okXc Y4.p W4_6_1 Y4.T C4_6_1 := by decide +kernel
  have h33 : okXc Y4.p W4_7_1 Y4.T C4_7_1 := by decide +kernel
  have h34 : okXc Y4.p W4_8_1 Y4.T C4_8_1 := by decide +kernel
  have h35 : okXc Y4.p W4_9_1 Y4.T C4_9_1 := by decide +kernel
  have h36 : okXc Y4.p W4_10_1 Y4.T C4_10_1 := by decide +kernel
  have h37 : okXc Y4.p W4_11_1 Y4.T C4_11_1 := by decide +kernel
  have h38 : pc Y4.T 1 = 10 := by decide +kernel
  have h39 : pc Y4.T 4 = 10 := by decide +kernel
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39⟩
theorem bg13_10_1 : big Y13 W13_10_1 C13_10_1 Gs13_10 (hardB HL13 10) = true := ch1_2.1
theorem bg14_0_0 : big Y14 W14_0_0 C14_0_0 Gs14_0 (hardB HL14 0) = true := ch1_2.2.1
theorem bg14_1_1 : big Y14 W14_1_1 C14_1_1 Gs14_1 (hardB HL14 1) = true := ch1_2.2.2.1
theorem bg14_10_0 : big Y14 W14_10_0 C14_10_0 Gs14_10 (hardB HL14 10) = true := ch1_2.2.2.2.1
theorem bg15_0_1 : big Y15 W15_0_1 C15_0_1 Gs15_0 (hardB HL15 0) = true := ch1_2.2.2.2.2.1
theorem bg15_2_0 : big Y15 W15_2_0 C15_2_0 Gs15_2 (hardB HL15 2) = true := ch1_2.2.2.2.2.2.1
theorem bg15_3_1 : big Y15 W15_3_1 C15_3_1 Gs15_3 (hardB HL15 3) = true := ch1_2.2.2.2.2.2.2.1
theorem bg15_5_0 : big Y15 W15_5_0 C15_5_0 Gs15_5 (hardB HL15 5) = true := ch1_2.2.2.2.2.2.2.2.1
theorem bg15_6_1 : big Y15 W15_6_1 C15_6_1 Gs15_6 (hardB HL15 6) = true := ch1_2.2.2.2.2.2.2.2.2.1
theorem bg15_8_0 : big Y15 W15_8_0 C15_8_0 Gs15_8 (hardB HL15 8) = true := ch1_2.2.2.2.2.2.2.2.2.2.1
theorem bg15_9_1 : big Y15 W15_9_1 C15_9_1 Gs15_9 (hardB HL15 9) = true := ch1_2.2.2.2.2.2.2.2.2.2.2.1
theorem bg15_11_0 : big Y15 W15_11_0 C15_11_0 Gs15_11 (hardB HL15 11) = true := ch1_2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg16_0_1 : big Y16 W16_0_1 C16_0_1 Gs16_0 (hardB HL16 0) = true := ch1_2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg16_3_0 : big Y16 W16_3_0 C16_3_0 Gs16_3 (hardB HL16 3) = true := ch1_2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg16_6_1 : big Y16 W16_6_1 C16_6_1 Gs16_6 (hardB HL16 6) = true := ch1_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg16_9_0 : big Y16 W16_9_0 C16_9_0 Gs16_9 (hardB HL16 9) = true := ch1_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg16_11_1 : big Y16 W16_11_1 C16_11_1 Gs16_11 (hardB HL16 11) = true := ch1_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem okx1 : okXs Tx1 1 Ds1 := ch1_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ux0 : okU (UU[0]!) Tx0 := ch1_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ux3 : okU (UU[3]!) Tx3 := ch1_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcx2 : pc Tx0 D2.G.j = 8 := ch1_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcx5 : pc Tx2 D5.G.j = 10 := ch1_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcx8 : pc Tx3 D8.G.j = 10 := ch1_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y4N : okN Y4 := ch1_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y4T : okT Y4.T := ch1_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hl4_2 : ∀ z ∈ HL4, z.x = 2 → okH Y4 Tx2 z := ch1_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc4_0_1 : okXc Y4.p W4_0_1 Y4.T C4_0_1 := ch1_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc4_1_1 : okXc Y4.p W4_1_1 Y4.T C4_1_1 := ch1_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc4_2_1 : okXc Y4.p W4_2_1 Y4.T C4_2_1 := ch1_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc4_3_1 : okXc Y4.p W4_3_1 Y4.T C4_3_1 := ch1_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc4_4_1 : okXc Y4.p W4_4_1 Y4.T C4_4_1 := ch1_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc4_5_1 : okXc Y4.p W4_5_1 Y4.T C4_5_1 := ch1_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc4_6_1 : okXc Y4.p W4_6_1 Y4.T C4_6_1 := ch1_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc4_7_1 : okXc Y4.p W4_7_1 Y4.T C4_7_1 := ch1_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc4_8_1 : okXc Y4.p W4_8_1 Y4.T C4_8_1 := ch1_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc4_9_1 : okXc Y4.p W4_9_1 Y4.T C4_9_1 := ch1_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc4_10_1 : okXc Y4.p W4_10_1 Y4.T C4_10_1 := ch1_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc4_11_1 : okXc Y4.p W4_11_1 Y4.T C4_11_1 := ch1_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy4_1 : pc Y4.T 1 = 10 := ch1_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy4_4 : pc Y4.T 4 = 10 := ch1_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
set_option maxHeartbeats 40000000 in
theorem ch1_3 : (pc Y4.T 7 = 10) ∧
    (pc Y4.T 10 = 8) ∧
    (okU (UU[4]!) Y4.T) ∧
    (∀ D ∈ Ds2, Y4.T.length + D.G.bd ≤ 53) ∧
    (okN Y5) ∧
    (okT Y5.T) ∧
    (∀ z ∈ HL5, z.x = 2 → okH Y5 Tx2 z) ∧
    (okXc Y5.p W5_0_1 Y5.T C5_0_1) ∧
    (okXc Y5.p W5_3_1 Y5.T C5_3_1) ∧
    (okXc Y5.p W5_6_1 Y5.T C5_6_1) ∧
    (okXc Y5.p W5_9_1 Y5.T C5_9_1) ∧
    (pc Y5.T 3 = 10) ∧
    ((∀ L ∈ Ls5, okG Y5.T L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp5, e < 12 ∧ ∃ L ∈ Ls5, gl L e = v) ∧
    (∀ D ∈ Ds1, Y5.T.length + D.G.bd ≤ 53) ∧
    (okF Y6) ∧
    (okD Y6) ∧
    (∀ z ∈ HL6, z.x = 1 → okH Y6 Tx1 z) ∧
    (okXc Y6.p W6_0_0 Y6.T C6_0_0) ∧
    (okXc Y6.p W6_0_3 Y6.T C6_0_3) ∧
    (okXc Y6.p W6_3_1 Y6.T C6_3_1) ∧
    (okXc Y6.p W6_3_4 Y6.T C6_3_4) ∧
    (okXc Y6.p W6_6_2 Y6.T C6_6_2) ∧
    (okXc Y6.p W6_9_0 Y6.T C6_9_0) ∧
    (okXc Y6.p W6_9_3 Y6.T C6_9_3) ∧
    (pc Y6.T 3 = 10) ∧
    ((∀ L ∈ Ls6, okG Y6.T L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp6, e < 12 ∧ ∃ L ∈ Ls6, gl L e = v) ∧
    (∀ D ∈ Ds1, Y6.T.length + D.G.bd ≤ 53) ∧
    (okF Y7) ∧
    (okD Y7) ∧
    (∀ z ∈ HL7, z.x = 1 → okH Y7 Tx1 z) ∧
    (okXc Y7.p W7_0_0 Y7.T C7_0_0) ∧
    (okXc Y7.p W7_3_0 Y7.T C7_3_0) ∧
    (okXc Y7.p W7_6_0 Y7.T C7_6_0) ∧
    (okXc Y7.p W7_9_0 Y7.T C7_9_0) ∧
    (pc Y7.T 0 = 8) ∧
    (pc Y7.T 9 = 8) ∧
    (∀ D ∈ Ds0, Y7.T.length + D.G.bd ≤ 53) ∧
    (∀ D ∈ Ds3, Y7.T.length + D.G.bd ≤ 53) ∧
    (okA Y8) ∧
    (∀ z ∈ HL8, z.x = 0 → okH Y8 Tx0 z) := by
  have h0 : pc Y4.T 7 = 10 := by decide +kernel
  have h1 : pc Y4.T 10 = 8 := by decide +kernel
  have h2 : okU (UU[4]!) Y4.T := by decide +kernel
  have h3 : ∀ D ∈ Ds2, Y4.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h4 : okN Y5 := by decide +kernel
  have h5 : okT Y5.T := by decide +kernel
  have h6 : ∀ z ∈ HL5, z.x = 2 → okH Y5 Tx2 z := by decide +kernel
  have h7 : okXc Y5.p W5_0_1 Y5.T C5_0_1 := by decide +kernel
  have h8 : okXc Y5.p W5_3_1 Y5.T C5_3_1 := by decide +kernel
  have h9 : okXc Y5.p W5_6_1 Y5.T C5_6_1 := by decide +kernel
  have h10 : okXc Y5.p W5_9_1 Y5.T C5_9_1 := by decide +kernel
  have h11 : pc Y5.T 3 = 10 := by decide +kernel
  have h12 : (∀ L ∈ Ls5, okG Y5.T L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp5, e < 12 ∧ ∃ L ∈ Ls5, gl L e = v := by decide +kernel
  have h13 : ∀ D ∈ Ds1, Y5.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h14 : okF Y6 := by decide +kernel
  have h15 : okD Y6 := by decide +kernel
  have h16 : ∀ z ∈ HL6, z.x = 1 → okH Y6 Tx1 z := by decide +kernel
  have h17 : okXc Y6.p W6_0_0 Y6.T C6_0_0 := by decide +kernel
  have h18 : okXc Y6.p W6_0_3 Y6.T C6_0_3 := by decide +kernel
  have h19 : okXc Y6.p W6_3_1 Y6.T C6_3_1 := by decide +kernel
  have h20 : okXc Y6.p W6_3_4 Y6.T C6_3_4 := by decide +kernel
  have h21 : okXc Y6.p W6_6_2 Y6.T C6_6_2 := by decide +kernel
  have h22 : okXc Y6.p W6_9_0 Y6.T C6_9_0 := by decide +kernel
  have h23 : okXc Y6.p W6_9_3 Y6.T C6_9_3 := by decide +kernel
  have h24 : pc Y6.T 3 = 10 := by decide +kernel
  have h25 : (∀ L ∈ Ls6, okG Y6.T L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp6, e < 12 ∧ ∃ L ∈ Ls6, gl L e = v := by decide +kernel
  have h26 : ∀ D ∈ Ds1, Y6.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h27 : okF Y7 := by decide +kernel
  have h28 : okD Y7 := by decide +kernel
  have h29 : ∀ z ∈ HL7, z.x = 1 → okH Y7 Tx1 z := by decide +kernel
  have h30 : okXc Y7.p W7_0_0 Y7.T C7_0_0 := by decide +kernel
  have h31 : okXc Y7.p W7_3_0 Y7.T C7_3_0 := by decide +kernel
  have h32 : okXc Y7.p W7_6_0 Y7.T C7_6_0 := by decide +kernel
  have h33 : okXc Y7.p W7_9_0 Y7.T C7_9_0 := by decide +kernel
  have h34 : pc Y7.T 0 = 8 := by decide +kernel
  have h35 : pc Y7.T 9 = 8 := by decide +kernel
  have h36 : ∀ D ∈ Ds0, Y7.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h37 : ∀ D ∈ Ds3, Y7.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h38 : okA Y8 := by decide +kernel
  have h39 : ∀ z ∈ HL8, z.x = 0 → okH Y8 Tx0 z := by decide +kernel
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39⟩
theorem pcy4_7 : pc Y4.T 7 = 10 := ch1_3.1
theorem pcy4_10 : pc Y4.T 10 = 8 := ch1_3.2.1
theorem uy4 : okU (UU[4]!) Y4.T := ch1_3.2.2.1
theorem bd4_2 : ∀ D ∈ Ds2, Y4.T.length + D.G.bd ≤ 53 := ch1_3.2.2.2.1
theorem y5N : okN Y5 := ch1_3.2.2.2.2.1
theorem y5T : okT Y5.T := ch1_3.2.2.2.2.2.1
theorem hl5_2 : ∀ z ∈ HL5, z.x = 2 → okH Y5 Tx2 z := ch1_3.2.2.2.2.2.2.1
theorem xc5_0_1 : okXc Y5.p W5_0_1 Y5.T C5_0_1 := ch1_3.2.2.2.2.2.2.2.1
theorem xc5_3_1 : okXc Y5.p W5_3_1 Y5.T C5_3_1 := ch1_3.2.2.2.2.2.2.2.2.1
theorem xc5_6_1 : okXc Y5.p W5_6_1 Y5.T C5_6_1 := ch1_3.2.2.2.2.2.2.2.2.2.1
theorem xc5_9_1 : okXc Y5.p W5_9_1 Y5.T C5_9_1 := ch1_3.2.2.2.2.2.2.2.2.2.2.1
theorem pcy5_3 : pc Y5.T 3 = 10 := ch1_3.2.2.2.2.2.2.2.2.2.2.2.1
theorem hrp5 : (∀ L ∈ Ls5, okG Y5.T L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp5, e < 12 ∧ ∃ L ∈ Ls5, gl L e = v := ch1_3.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bd5_1 : ∀ D ∈ Ds1, Y5.T.length + D.G.bd ≤ 53 := ch1_3.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y6F : okF Y6 := ch1_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y6D : okD Y6 := ch1_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hl6_1 : ∀ z ∈ HL6, z.x = 1 → okH Y6 Tx1 z := ch1_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc6_0_0 : okXc Y6.p W6_0_0 Y6.T C6_0_0 := ch1_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc6_0_3 : okXc Y6.p W6_0_3 Y6.T C6_0_3 := ch1_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc6_3_1 : okXc Y6.p W6_3_1 Y6.T C6_3_1 := ch1_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc6_3_4 : okXc Y6.p W6_3_4 Y6.T C6_3_4 := ch1_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc6_6_2 : okXc Y6.p W6_6_2 Y6.T C6_6_2 := ch1_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc6_9_0 : okXc Y6.p W6_9_0 Y6.T C6_9_0 := ch1_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc6_9_3 : okXc Y6.p W6_9_3 Y6.T C6_9_3 := ch1_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy6_3 : pc Y6.T 3 = 10 := ch1_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hrp6 : (∀ L ∈ Ls6, okG Y6.T L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp6, e < 12 ∧ ∃ L ∈ Ls6, gl L e = v := ch1_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bd6_1 : ∀ D ∈ Ds1, Y6.T.length + D.G.bd ≤ 53 := ch1_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y7F : okF Y7 := ch1_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y7D : okD Y7 := ch1_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hl7_1 : ∀ z ∈ HL7, z.x = 1 → okH Y7 Tx1 z := ch1_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc7_0_0 : okXc Y7.p W7_0_0 Y7.T C7_0_0 := ch1_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc7_3_0 : okXc Y7.p W7_3_0 Y7.T C7_3_0 := ch1_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc7_6_0 : okXc Y7.p W7_6_0 Y7.T C7_6_0 := ch1_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc7_9_0 : okXc Y7.p W7_9_0 Y7.T C7_9_0 := ch1_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy7_0 : pc Y7.T 0 = 8 := ch1_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy7_9 : pc Y7.T 9 = 8 := ch1_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bd7_0 : ∀ D ∈ Ds0, Y7.T.length + D.G.bd ≤ 53 := ch1_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bd7_3 : ∀ D ∈ Ds3, Y7.T.length + D.G.bd ≤ 53 := ch1_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y8A : okA Y8 := ch1_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hl8_0 : ∀ z ∈ HL8, z.x = 0 → okH Y8 Tx0 z := ch1_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
set_option maxHeartbeats 40000000 in
theorem ch1_4 : (∀ z ∈ HL8, z.x = 3 → okH Y8 Tx3 z) ∧
    (okXc Y8.p W8_0_2 Y8.T C8_0_2) ∧
    (okXc Y8.p W8_3_2 Y8.T C8_3_2) ∧
    (okXc Y8.p W8_6_2 Y8.T C8_6_2) ∧
    (okXc Y8.p W8_9_2 Y8.T C8_9_2) ∧
    (pc Y8.T 6 = 10) ∧
    (okU (UU[8]!) Y8.T) ∧
    (∀ D ∈ Ds2, Y8.T.length + D.G.bd ≤ 53) ∧
    (okN Y9) ∧
    (okT Y9.T) ∧
    (∀ z ∈ HL9, z.x = 2 → okH Y9 Tx2 z) ∧
    (okXc Y9.p W9_0_1 Y9.T C9_0_1) ∧
    (okXc Y9.p W9_6_0 Y9.T C9_6_0) ∧
    (okXc Y9.p W9_9_1 Y9.T C9_9_1) ∧
    (pc Y9.T 6 = 10) ∧
    (okU (UU[9]!) Y9.T) ∧
    (∀ D ∈ Ds2, Y9.T.length + D.G.bd ≤ 53) ∧
    (okN Y10) ∧
    (okT Y10.T) ∧
    (∀ z ∈ HL10, z.x = 2 → okH Y10 Tx2 z) ∧
    (okXc Y10.p W10_0_1 Y10.T C10_0_1) ∧
    (okXc Y10.p W10_0_4 Y10.T C10_0_4) ∧
    (okXc Y10.p W10_1_2 Y10.T C10_1_2) ∧
    (okXc Y10.p W10_2_0 Y10.T C10_2_0) ∧
    (okXc Y10.p W10_2_3 Y10.T C10_2_3) ∧
    (okXc Y10.p W10_3_1 Y10.T C10_3_1) ∧
    (okXc Y10.p W10_3_4 Y10.T C10_3_4) ∧
    (okXc Y10.p W10_4_2 Y10.T C10_4_2) ∧
    (okXc Y10.p W10_5_0 Y10.T C10_5_0) ∧
    (okXc Y10.p W10_5_3 Y10.T C10_5_3) ∧
    (okXc Y10.p W10_6_1 Y10.T C10_6_1) ∧
    (okXc Y10.p W10_6_4 Y10.T C10_6_4) ∧
    (okXc Y10.p W10_7_2 Y10.T C10_7_2) ∧
    (okXc Y10.p W10_8_0 Y10.T C10_8_0) ∧
    (okXc Y10.p W10_8_3 Y10.T C10_8_3) ∧
    (okXc Y10.p W10_9_1 Y10.T C10_9_1) ∧
    (okXc Y10.p W10_9_4 Y10.T C10_9_4) ∧
    (okXc Y10.p W10_10_2 Y10.T C10_10_2) ∧
    (okXc Y10.p W10_11_0 Y10.T C10_11_0) ∧
    (okXc Y10.p W10_11_3 Y10.T C10_11_3) := by
  have h0 : ∀ z ∈ HL8, z.x = 3 → okH Y8 Tx3 z := by decide +kernel
  have h1 : okXc Y8.p W8_0_2 Y8.T C8_0_2 := by decide +kernel
  have h2 : okXc Y8.p W8_3_2 Y8.T C8_3_2 := by decide +kernel
  have h3 : okXc Y8.p W8_6_2 Y8.T C8_6_2 := by decide +kernel
  have h4 : okXc Y8.p W8_9_2 Y8.T C8_9_2 := by decide +kernel
  have h5 : pc Y8.T 6 = 10 := by decide +kernel
  have h6 : okU (UU[8]!) Y8.T := by decide +kernel
  have h7 : ∀ D ∈ Ds2, Y8.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h8 : okN Y9 := by decide +kernel
  have h9 : okT Y9.T := by decide +kernel
  have h10 : ∀ z ∈ HL9, z.x = 2 → okH Y9 Tx2 z := by decide +kernel
  have h11 : okXc Y9.p W9_0_1 Y9.T C9_0_1 := by decide +kernel
  have h12 : okXc Y9.p W9_6_0 Y9.T C9_6_0 := by decide +kernel
  have h13 : okXc Y9.p W9_9_1 Y9.T C9_9_1 := by decide +kernel
  have h14 : pc Y9.T 6 = 10 := by decide +kernel
  have h15 : okU (UU[9]!) Y9.T := by decide +kernel
  have h16 : ∀ D ∈ Ds2, Y9.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h17 : okN Y10 := by decide +kernel
  have h18 : okT Y10.T := by decide +kernel
  have h19 : ∀ z ∈ HL10, z.x = 2 → okH Y10 Tx2 z := by decide +kernel
  have h20 : okXc Y10.p W10_0_1 Y10.T C10_0_1 := by decide +kernel
  have h21 : okXc Y10.p W10_0_4 Y10.T C10_0_4 := by decide +kernel
  have h22 : okXc Y10.p W10_1_2 Y10.T C10_1_2 := by decide +kernel
  have h23 : okXc Y10.p W10_2_0 Y10.T C10_2_0 := by decide +kernel
  have h24 : okXc Y10.p W10_2_3 Y10.T C10_2_3 := by decide +kernel
  have h25 : okXc Y10.p W10_3_1 Y10.T C10_3_1 := by decide +kernel
  have h26 : okXc Y10.p W10_3_4 Y10.T C10_3_4 := by decide +kernel
  have h27 : okXc Y10.p W10_4_2 Y10.T C10_4_2 := by decide +kernel
  have h28 : okXc Y10.p W10_5_0 Y10.T C10_5_0 := by decide +kernel
  have h29 : okXc Y10.p W10_5_3 Y10.T C10_5_3 := by decide +kernel
  have h30 : okXc Y10.p W10_6_1 Y10.T C10_6_1 := by decide +kernel
  have h31 : okXc Y10.p W10_6_4 Y10.T C10_6_4 := by decide +kernel
  have h32 : okXc Y10.p W10_7_2 Y10.T C10_7_2 := by decide +kernel
  have h33 : okXc Y10.p W10_8_0 Y10.T C10_8_0 := by decide +kernel
  have h34 : okXc Y10.p W10_8_3 Y10.T C10_8_3 := by decide +kernel
  have h35 : okXc Y10.p W10_9_1 Y10.T C10_9_1 := by decide +kernel
  have h36 : okXc Y10.p W10_9_4 Y10.T C10_9_4 := by decide +kernel
  have h37 : okXc Y10.p W10_10_2 Y10.T C10_10_2 := by decide +kernel
  have h38 : okXc Y10.p W10_11_0 Y10.T C10_11_0 := by decide +kernel
  have h39 : okXc Y10.p W10_11_3 Y10.T C10_11_3 := by decide +kernel
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39⟩
theorem hl8_3 : ∀ z ∈ HL8, z.x = 3 → okH Y8 Tx3 z := ch1_4.1
theorem xc8_0_2 : okXc Y8.p W8_0_2 Y8.T C8_0_2 := ch1_4.2.1
theorem xc8_3_2 : okXc Y8.p W8_3_2 Y8.T C8_3_2 := ch1_4.2.2.1
theorem xc8_6_2 : okXc Y8.p W8_6_2 Y8.T C8_6_2 := ch1_4.2.2.2.1
theorem xc8_9_2 : okXc Y8.p W8_9_2 Y8.T C8_9_2 := ch1_4.2.2.2.2.1
theorem pcy8_6 : pc Y8.T 6 = 10 := ch1_4.2.2.2.2.2.1
theorem uy8 : okU (UU[8]!) Y8.T := ch1_4.2.2.2.2.2.2.1
theorem bd8_2 : ∀ D ∈ Ds2, Y8.T.length + D.G.bd ≤ 53 := ch1_4.2.2.2.2.2.2.2.1
theorem y9N : okN Y9 := ch1_4.2.2.2.2.2.2.2.2.1
theorem y9T : okT Y9.T := ch1_4.2.2.2.2.2.2.2.2.2.1
theorem hl9_2 : ∀ z ∈ HL9, z.x = 2 → okH Y9 Tx2 z := ch1_4.2.2.2.2.2.2.2.2.2.2.1
theorem xc9_0_1 : okXc Y9.p W9_0_1 Y9.T C9_0_1 := ch1_4.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc9_6_0 : okXc Y9.p W9_6_0 Y9.T C9_6_0 := ch1_4.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc9_9_1 : okXc Y9.p W9_9_1 Y9.T C9_9_1 := ch1_4.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy9_6 : pc Y9.T 6 = 10 := ch1_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem uy9 : okU (UU[9]!) Y9.T := ch1_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bd9_2 : ∀ D ∈ Ds2, Y9.T.length + D.G.bd ≤ 53 := ch1_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y10N : okN Y10 := ch1_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y10T : okT Y10.T := ch1_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hl10_2 : ∀ z ∈ HL10, z.x = 2 → okH Y10 Tx2 z := ch1_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_0_1 : okXc Y10.p W10_0_1 Y10.T C10_0_1 := ch1_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_0_4 : okXc Y10.p W10_0_4 Y10.T C10_0_4 := ch1_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_1_2 : okXc Y10.p W10_1_2 Y10.T C10_1_2 := ch1_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_2_0 : okXc Y10.p W10_2_0 Y10.T C10_2_0 := ch1_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_2_3 : okXc Y10.p W10_2_3 Y10.T C10_2_3 := ch1_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_3_1 : okXc Y10.p W10_3_1 Y10.T C10_3_1 := ch1_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_3_4 : okXc Y10.p W10_3_4 Y10.T C10_3_4 := ch1_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_4_2 : okXc Y10.p W10_4_2 Y10.T C10_4_2 := ch1_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_5_0 : okXc Y10.p W10_5_0 Y10.T C10_5_0 := ch1_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_5_3 : okXc Y10.p W10_5_3 Y10.T C10_5_3 := ch1_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_6_1 : okXc Y10.p W10_6_1 Y10.T C10_6_1 := ch1_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_6_4 : okXc Y10.p W10_6_4 Y10.T C10_6_4 := ch1_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_7_2 : okXc Y10.p W10_7_2 Y10.T C10_7_2 := ch1_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_8_0 : okXc Y10.p W10_8_0 Y10.T C10_8_0 := ch1_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_8_3 : okXc Y10.p W10_8_3 Y10.T C10_8_3 := ch1_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_9_1 : okXc Y10.p W10_9_1 Y10.T C10_9_1 := ch1_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_9_4 : okXc Y10.p W10_9_4 Y10.T C10_9_4 := ch1_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_10_2 : okXc Y10.p W10_10_2 Y10.T C10_10_2 := ch1_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_11_0 : okXc Y10.p W10_11_0 Y10.T C10_11_0 := ch1_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_11_3 : okXc Y10.p W10_11_3 Y10.T C10_11_3 := ch1_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
set_option maxHeartbeats 40000000 in
theorem ch1_5 : (pc Y10.T 1 = 8) ∧
    (pc Y10.T 4 = 10) ∧
    (pc Y10.T 7 = 10) ∧
    (pc Y10.T 10 = 8) ∧
    (okU (UU[10]!) Y10.T) ∧
    (∀ D ∈ Ds2, Y10.T.length + D.G.bd ≤ 53) ∧
    (okN Y11) ∧
    (okT Y11.T) ∧
    (∀ z ∈ HL11, z.x = 2 → okH Y11 Tx2 z) ∧
    (okXc Y11.p W11_0_1 Y11.T C11_0_1) ∧
    (okXc Y11.p W11_2_0 Y11.T C11_2_0) ∧
    (okXc Y11.p W11_3_1 Y11.T C11_3_1) ∧
    (okXc Y11.p W11_5_0 Y11.T C11_5_0) ∧
    (okXc Y11.p W11_6_1 Y11.T C11_6_1) ∧
    (okXc Y11.p W11_8_0 Y11.T C11_8_0) ∧
    (okXc Y11.p W11_9_1 Y11.T C11_9_1) ∧
    (okXc Y11.p W11_11_0 Y11.T C11_11_0) ∧
    (pc Y11.T 1 = 8) ∧
    (pc Y11.T 4 = 10) ∧
    (pc Y11.T 7 = 10) ∧
    (pc Y11.T 10 = 8) ∧
    (okU (UU[11]!) Y11.T) ∧
    (∀ D ∈ Ds2, Y11.T.length + D.G.bd ≤ 53) ∧
    (okN Y12) ∧
    (okT Y12.T) ∧
    (∀ z ∈ HL12, z.x = 2 → okH Y12 Tx2 z) ∧
    (okXc Y12.p W12_0_1 Y12.T C12_0_1) ∧
    (okXc Y12.p W12_1_1 Y12.T C12_1_1) ∧
    (okXc Y12.p W12_2_1 Y12.T C12_2_1) ∧
    (okXc Y12.p W12_3_1 Y12.T C12_3_1) ∧
    (okXc Y12.p W12_4_1 Y12.T C12_4_1) ∧
    (okXc Y12.p W12_5_1 Y12.T C12_5_1) ∧
    (okXc Y12.p W12_6_1 Y12.T C12_6_1) ∧
    (okXc Y12.p W12_7_1 Y12.T C12_7_1) ∧
    (okXc Y12.p W12_8_1 Y12.T C12_8_1) ∧
    (okXc Y12.p W12_9_1 Y12.T C12_9_1) ∧
    (okXc Y12.p W12_10_1 Y12.T C12_10_1) ∧
    (okXc Y12.p W12_11_1 Y12.T C12_11_1) ∧
    (pc Y12.T 1 = 8) ∧
    (pc Y12.T 4 = 10) := by
  have h0 : pc Y10.T 1 = 8 := by decide +kernel
  have h1 : pc Y10.T 4 = 10 := by decide +kernel
  have h2 : pc Y10.T 7 = 10 := by decide +kernel
  have h3 : pc Y10.T 10 = 8 := by decide +kernel
  have h4 : okU (UU[10]!) Y10.T := by decide +kernel
  have h5 : ∀ D ∈ Ds2, Y10.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h6 : okN Y11 := by decide +kernel
  have h7 : okT Y11.T := by decide +kernel
  have h8 : ∀ z ∈ HL11, z.x = 2 → okH Y11 Tx2 z := by decide +kernel
  have h9 : okXc Y11.p W11_0_1 Y11.T C11_0_1 := by decide +kernel
  have h10 : okXc Y11.p W11_2_0 Y11.T C11_2_0 := by decide +kernel
  have h11 : okXc Y11.p W11_3_1 Y11.T C11_3_1 := by decide +kernel
  have h12 : okXc Y11.p W11_5_0 Y11.T C11_5_0 := by decide +kernel
  have h13 : okXc Y11.p W11_6_1 Y11.T C11_6_1 := by decide +kernel
  have h14 : okXc Y11.p W11_8_0 Y11.T C11_8_0 := by decide +kernel
  have h15 : okXc Y11.p W11_9_1 Y11.T C11_9_1 := by decide +kernel
  have h16 : okXc Y11.p W11_11_0 Y11.T C11_11_0 := by decide +kernel
  have h17 : pc Y11.T 1 = 8 := by decide +kernel
  have h18 : pc Y11.T 4 = 10 := by decide +kernel
  have h19 : pc Y11.T 7 = 10 := by decide +kernel
  have h20 : pc Y11.T 10 = 8 := by decide +kernel
  have h21 : okU (UU[11]!) Y11.T := by decide +kernel
  have h22 : ∀ D ∈ Ds2, Y11.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h23 : okN Y12 := by decide +kernel
  have h24 : okT Y12.T := by decide +kernel
  have h25 : ∀ z ∈ HL12, z.x = 2 → okH Y12 Tx2 z := by decide +kernel
  have h26 : okXc Y12.p W12_0_1 Y12.T C12_0_1 := by decide +kernel
  have h27 : okXc Y12.p W12_1_1 Y12.T C12_1_1 := by decide +kernel
  have h28 : okXc Y12.p W12_2_1 Y12.T C12_2_1 := by decide +kernel
  have h29 : okXc Y12.p W12_3_1 Y12.T C12_3_1 := by decide +kernel
  have h30 : okXc Y12.p W12_4_1 Y12.T C12_4_1 := by decide +kernel
  have h31 : okXc Y12.p W12_5_1 Y12.T C12_5_1 := by decide +kernel
  have h32 : okXc Y12.p W12_6_1 Y12.T C12_6_1 := by decide +kernel
  have h33 : okXc Y12.p W12_7_1 Y12.T C12_7_1 := by decide +kernel
  have h34 : okXc Y12.p W12_8_1 Y12.T C12_8_1 := by decide +kernel
  have h35 : okXc Y12.p W12_9_1 Y12.T C12_9_1 := by decide +kernel
  have h36 : okXc Y12.p W12_10_1 Y12.T C12_10_1 := by decide +kernel
  have h37 : okXc Y12.p W12_11_1 Y12.T C12_11_1 := by decide +kernel
  have h38 : pc Y12.T 1 = 8 := by decide +kernel
  have h39 : pc Y12.T 4 = 10 := by decide +kernel
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39⟩
theorem pcy10_1 : pc Y10.T 1 = 8 := ch1_5.1
theorem pcy10_4 : pc Y10.T 4 = 10 := ch1_5.2.1
theorem pcy10_7 : pc Y10.T 7 = 10 := ch1_5.2.2.1
theorem pcy10_10 : pc Y10.T 10 = 8 := ch1_5.2.2.2.1
theorem uy10 : okU (UU[10]!) Y10.T := ch1_5.2.2.2.2.1
theorem bd10_2 : ∀ D ∈ Ds2, Y10.T.length + D.G.bd ≤ 53 := ch1_5.2.2.2.2.2.1
theorem y11N : okN Y11 := ch1_5.2.2.2.2.2.2.1
theorem y11T : okT Y11.T := ch1_5.2.2.2.2.2.2.2.1
theorem hl11_2 : ∀ z ∈ HL11, z.x = 2 → okH Y11 Tx2 z := ch1_5.2.2.2.2.2.2.2.2.1
theorem xc11_0_1 : okXc Y11.p W11_0_1 Y11.T C11_0_1 := ch1_5.2.2.2.2.2.2.2.2.2.1
theorem xc11_2_0 : okXc Y11.p W11_2_0 Y11.T C11_2_0 := ch1_5.2.2.2.2.2.2.2.2.2.2.1
theorem xc11_3_1 : okXc Y11.p W11_3_1 Y11.T C11_3_1 := ch1_5.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc11_5_0 : okXc Y11.p W11_5_0 Y11.T C11_5_0 := ch1_5.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc11_6_1 : okXc Y11.p W11_6_1 Y11.T C11_6_1 := ch1_5.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc11_8_0 : okXc Y11.p W11_8_0 Y11.T C11_8_0 := ch1_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc11_9_1 : okXc Y11.p W11_9_1 Y11.T C11_9_1 := ch1_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc11_11_0 : okXc Y11.p W11_11_0 Y11.T C11_11_0 := ch1_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy11_1 : pc Y11.T 1 = 8 := ch1_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy11_4 : pc Y11.T 4 = 10 := ch1_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy11_7 : pc Y11.T 7 = 10 := ch1_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy11_10 : pc Y11.T 10 = 8 := ch1_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem uy11 : okU (UU[11]!) Y11.T := ch1_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bd11_2 : ∀ D ∈ Ds2, Y11.T.length + D.G.bd ≤ 53 := ch1_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y12N : okN Y12 := ch1_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y12T : okT Y12.T := ch1_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hl12_2 : ∀ z ∈ HL12, z.x = 2 → okH Y12 Tx2 z := ch1_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc12_0_1 : okXc Y12.p W12_0_1 Y12.T C12_0_1 := ch1_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc12_1_1 : okXc Y12.p W12_1_1 Y12.T C12_1_1 := ch1_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc12_2_1 : okXc Y12.p W12_2_1 Y12.T C12_2_1 := ch1_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc12_3_1 : okXc Y12.p W12_3_1 Y12.T C12_3_1 := ch1_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc12_4_1 : okXc Y12.p W12_4_1 Y12.T C12_4_1 := ch1_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc12_5_1 : okXc Y12.p W12_5_1 Y12.T C12_5_1 := ch1_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc12_6_1 : okXc Y12.p W12_6_1 Y12.T C12_6_1 := ch1_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc12_7_1 : okXc Y12.p W12_7_1 Y12.T C12_7_1 := ch1_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc12_8_1 : okXc Y12.p W12_8_1 Y12.T C12_8_1 := ch1_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc12_9_1 : okXc Y12.p W12_9_1 Y12.T C12_9_1 := ch1_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc12_10_1 : okXc Y12.p W12_10_1 Y12.T C12_10_1 := ch1_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc12_11_1 : okXc Y12.p W12_11_1 Y12.T C12_11_1 := ch1_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy12_1 : pc Y12.T 1 = 8 := ch1_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy12_4 : pc Y12.T 4 = 10 := ch1_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
set_option maxHeartbeats 40000000 in
theorem ch1_6 : (pc Y12.T 7 = 10) ∧
    (pc Y12.T 10 = 8) ∧
    (okU (UU[12]!) Y12.T) ∧
    (∀ D ∈ Ds2, Y12.T.length + D.G.bd ≤ 53) ∧
    (okN Y13) ∧
    (okT Y13.T) ∧
    (∀ z ∈ HL13, z.x = 2 → okH Y13 Tx2 z) ∧
    (okXc Y13.p W13_0_1 Y13.T C13_0_1) ∧
    (okXc Y13.p W13_2_0 Y13.T C13_2_0) ∧
    (okXc Y13.p W13_3_1 Y13.T C13_3_1) ∧
    (okXc Y13.p W13_5_0 Y13.T C13_5_0) ∧
    (okXc Y13.p W13_6_1 Y13.T C13_6_1) ∧
    (okXc Y13.p W13_8_0 Y13.T C13_8_0) ∧
    (okXc Y13.p W13_9_1 Y13.T C13_9_1) ∧
    (okXc Y13.p W13_11_0 Y13.T C13_11_0) ∧
    (pc Y13.T 1 = 8) ∧
    (pc Y13.T 4 = 10) ∧
    (pc Y13.T 7 = 10) ∧
    (pc Y13.T 10 = 8) ∧
    (okU (UU[13]!) Y13.T) ∧
    (∀ D ∈ Ds2, Y13.T.length + D.G.bd ≤ 53) ∧
    (okN Y14) ∧
    (okT Y14.T) ∧
    (∀ z ∈ HL14, z.x = 2 → okH Y14 Tx2 z) ∧
    (okXc Y14.p W14_0_1 Y14.T C14_0_1) ∧
    (okXc Y14.p W14_3_0 Y14.T C14_3_0) ∧
    (okXc Y14.p W14_10_1 Y14.T C14_10_1) ∧
    (pc Y14.T 3 = 10) ∧
    (okU (UU[14]!) Y14.T) ∧
    (∀ D ∈ Ds2, Y14.T.length + D.G.bd ≤ 53) ∧
    (okN Y15) ∧
    (okT Y15.T) ∧
    (∀ z ∈ HL15, z.x = 2 → okH Y15 Tx2 z) ∧
    (okXc Y15.p W15_0_1 Y15.T C15_0_1) ∧
    (okXc Y15.p W15_2_0 Y15.T C15_2_0) ∧
    (okXc Y15.p W15_3_1 Y15.T C15_3_1) ∧
    (okXc Y15.p W15_5_0 Y15.T C15_5_0) ∧
    (okXc Y15.p W15_6_1 Y15.T C15_6_1) ∧
    (okXc Y15.p W15_8_0 Y15.T C15_8_0) ∧
    (okXc Y15.p W15_9_1 Y15.T C15_9_1) := by
  have h0 : pc Y12.T 7 = 10 := by decide +kernel
  have h1 : pc Y12.T 10 = 8 := by decide +kernel
  have h2 : okU (UU[12]!) Y12.T := by decide +kernel
  have h3 : ∀ D ∈ Ds2, Y12.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h4 : okN Y13 := by decide +kernel
  have h5 : okT Y13.T := by decide +kernel
  have h6 : ∀ z ∈ HL13, z.x = 2 → okH Y13 Tx2 z := by decide +kernel
  have h7 : okXc Y13.p W13_0_1 Y13.T C13_0_1 := by decide +kernel
  have h8 : okXc Y13.p W13_2_0 Y13.T C13_2_0 := by decide +kernel
  have h9 : okXc Y13.p W13_3_1 Y13.T C13_3_1 := by decide +kernel
  have h10 : okXc Y13.p W13_5_0 Y13.T C13_5_0 := by decide +kernel
  have h11 : okXc Y13.p W13_6_1 Y13.T C13_6_1 := by decide +kernel
  have h12 : okXc Y13.p W13_8_0 Y13.T C13_8_0 := by decide +kernel
  have h13 : okXc Y13.p W13_9_1 Y13.T C13_9_1 := by decide +kernel
  have h14 : okXc Y13.p W13_11_0 Y13.T C13_11_0 := by decide +kernel
  have h15 : pc Y13.T 1 = 8 := by decide +kernel
  have h16 : pc Y13.T 4 = 10 := by decide +kernel
  have h17 : pc Y13.T 7 = 10 := by decide +kernel
  have h18 : pc Y13.T 10 = 8 := by decide +kernel
  have h19 : okU (UU[13]!) Y13.T := by decide +kernel
  have h20 : ∀ D ∈ Ds2, Y13.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h21 : okN Y14 := by decide +kernel
  have h22 : okT Y14.T := by decide +kernel
  have h23 : ∀ z ∈ HL14, z.x = 2 → okH Y14 Tx2 z := by decide +kernel
  have h24 : okXc Y14.p W14_0_1 Y14.T C14_0_1 := by decide +kernel
  have h25 : okXc Y14.p W14_3_0 Y14.T C14_3_0 := by decide +kernel
  have h26 : okXc Y14.p W14_10_1 Y14.T C14_10_1 := by decide +kernel
  have h27 : pc Y14.T 3 = 10 := by decide +kernel
  have h28 : okU (UU[14]!) Y14.T := by decide +kernel
  have h29 : ∀ D ∈ Ds2, Y14.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h30 : okN Y15 := by decide +kernel
  have h31 : okT Y15.T := by decide +kernel
  have h32 : ∀ z ∈ HL15, z.x = 2 → okH Y15 Tx2 z := by decide +kernel
  have h33 : okXc Y15.p W15_0_1 Y15.T C15_0_1 := by decide +kernel
  have h34 : okXc Y15.p W15_2_0 Y15.T C15_2_0 := by decide +kernel
  have h35 : okXc Y15.p W15_3_1 Y15.T C15_3_1 := by decide +kernel
  have h36 : okXc Y15.p W15_5_0 Y15.T C15_5_0 := by decide +kernel
  have h37 : okXc Y15.p W15_6_1 Y15.T C15_6_1 := by decide +kernel
  have h38 : okXc Y15.p W15_8_0 Y15.T C15_8_0 := by decide +kernel
  have h39 : okXc Y15.p W15_9_1 Y15.T C15_9_1 := by decide +kernel
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39⟩
theorem pcy12_7 : pc Y12.T 7 = 10 := ch1_6.1
theorem pcy12_10 : pc Y12.T 10 = 8 := ch1_6.2.1
theorem uy12 : okU (UU[12]!) Y12.T := ch1_6.2.2.1
theorem bd12_2 : ∀ D ∈ Ds2, Y12.T.length + D.G.bd ≤ 53 := ch1_6.2.2.2.1
theorem y13N : okN Y13 := ch1_6.2.2.2.2.1
theorem y13T : okT Y13.T := ch1_6.2.2.2.2.2.1
theorem hl13_2 : ∀ z ∈ HL13, z.x = 2 → okH Y13 Tx2 z := ch1_6.2.2.2.2.2.2.1
theorem xc13_0_1 : okXc Y13.p W13_0_1 Y13.T C13_0_1 := ch1_6.2.2.2.2.2.2.2.1
theorem xc13_2_0 : okXc Y13.p W13_2_0 Y13.T C13_2_0 := ch1_6.2.2.2.2.2.2.2.2.1
theorem xc13_3_1 : okXc Y13.p W13_3_1 Y13.T C13_3_1 := ch1_6.2.2.2.2.2.2.2.2.2.1
theorem xc13_5_0 : okXc Y13.p W13_5_0 Y13.T C13_5_0 := ch1_6.2.2.2.2.2.2.2.2.2.2.1
theorem xc13_6_1 : okXc Y13.p W13_6_1 Y13.T C13_6_1 := ch1_6.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc13_8_0 : okXc Y13.p W13_8_0 Y13.T C13_8_0 := ch1_6.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc13_9_1 : okXc Y13.p W13_9_1 Y13.T C13_9_1 := ch1_6.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc13_11_0 : okXc Y13.p W13_11_0 Y13.T C13_11_0 := ch1_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy13_1 : pc Y13.T 1 = 8 := ch1_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy13_4 : pc Y13.T 4 = 10 := ch1_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy13_7 : pc Y13.T 7 = 10 := ch1_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy13_10 : pc Y13.T 10 = 8 := ch1_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem uy13 : okU (UU[13]!) Y13.T := ch1_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bd13_2 : ∀ D ∈ Ds2, Y13.T.length + D.G.bd ≤ 53 := ch1_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y14N : okN Y14 := ch1_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y14T : okT Y14.T := ch1_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hl14_2 : ∀ z ∈ HL14, z.x = 2 → okH Y14 Tx2 z := ch1_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc14_0_1 : okXc Y14.p W14_0_1 Y14.T C14_0_1 := ch1_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc14_3_0 : okXc Y14.p W14_3_0 Y14.T C14_3_0 := ch1_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc14_10_1 : okXc Y14.p W14_10_1 Y14.T C14_10_1 := ch1_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy14_3 : pc Y14.T 3 = 10 := ch1_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem uy14 : okU (UU[14]!) Y14.T := ch1_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bd14_2 : ∀ D ∈ Ds2, Y14.T.length + D.G.bd ≤ 53 := ch1_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y15N : okN Y15 := ch1_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y15T : okT Y15.T := ch1_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hl15_2 : ∀ z ∈ HL15, z.x = 2 → okH Y15 Tx2 z := ch1_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc15_0_1 : okXc Y15.p W15_0_1 Y15.T C15_0_1 := ch1_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc15_2_0 : okXc Y15.p W15_2_0 Y15.T C15_2_0 := ch1_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc15_3_1 : okXc Y15.p W15_3_1 Y15.T C15_3_1 := ch1_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc15_5_0 : okXc Y15.p W15_5_0 Y15.T C15_5_0 := ch1_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc15_6_1 : okXc Y15.p W15_6_1 Y15.T C15_6_1 := ch1_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc15_8_0 : okXc Y15.p W15_8_0 Y15.T C15_8_0 := ch1_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc15_9_1 : okXc Y15.p W15_9_1 Y15.T C15_9_1 := ch1_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
set_option maxHeartbeats 40000000 in
theorem ch1_7 : (okXc Y15.p W15_11_0 Y15.T C15_11_0) ∧
    (pc Y15.T 1 = 10) ∧
    (pc Y15.T 4 = 10) ∧
    (pc Y15.T 7 = 10) ∧
    (pc Y15.T 10 = 8) ∧
    (okU (UU[15]!) Y15.T) ∧
    (∀ D ∈ Ds2, Y15.T.length + D.G.bd ≤ 53) ∧
    (okN Y16) ∧
    (okT Y16.T) ∧
    (∀ z ∈ HL16, z.x = 2 → okH Y16 Tx2 z) ∧
    (okXc Y16.p W16_0_1 Y16.T C16_0_1) ∧
    (okXc Y16.p W16_3_0 Y16.T C16_3_0) ∧
    (okXc Y16.p W16_6_1 Y16.T C16_6_1) ∧
    (okXc Y16.p W16_9_0 Y16.T C16_9_0) ∧
    (okXc Y16.p W16_11_1 Y16.T C16_11_1) ∧
    (pc Y16.T 3 = 10) ∧
    (pc Y16.T 9 = 8) ∧
    (okU (UU[16]!) Y16.T) ∧
    (∀ D ∈ Ds2, Y16.T.length + D.G.bd ≤ 53) := by
  have h0 : okXc Y15.p W15_11_0 Y15.T C15_11_0 := by decide +kernel
  have h1 : pc Y15.T 1 = 10 := by decide +kernel
  have h2 : pc Y15.T 4 = 10 := by decide +kernel
  have h3 : pc Y15.T 7 = 10 := by decide +kernel
  have h4 : pc Y15.T 10 = 8 := by decide +kernel
  have h5 : okU (UU[15]!) Y15.T := by decide +kernel
  have h6 : ∀ D ∈ Ds2, Y15.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h7 : okN Y16 := by decide +kernel
  have h8 : okT Y16.T := by decide +kernel
  have h9 : ∀ z ∈ HL16, z.x = 2 → okH Y16 Tx2 z := by decide +kernel
  have h10 : okXc Y16.p W16_0_1 Y16.T C16_0_1 := by decide +kernel
  have h11 : okXc Y16.p W16_3_0 Y16.T C16_3_0 := by decide +kernel
  have h12 : okXc Y16.p W16_6_1 Y16.T C16_6_1 := by decide +kernel
  have h13 : okXc Y16.p W16_9_0 Y16.T C16_9_0 := by decide +kernel
  have h14 : okXc Y16.p W16_11_1 Y16.T C16_11_1 := by decide +kernel
  have h15 : pc Y16.T 3 = 10 := by decide +kernel
  have h16 : pc Y16.T 9 = 8 := by decide +kernel
  have h17 : okU (UU[16]!) Y16.T := by decide +kernel
  have h18 : ∀ D ∈ Ds2, Y16.T.length + D.G.bd ≤ 53 := by decide +kernel
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩
theorem xc15_11_0 : okXc Y15.p W15_11_0 Y15.T C15_11_0 := ch1_7.1
theorem pcy15_1 : pc Y15.T 1 = 10 := ch1_7.2.1
theorem pcy15_4 : pc Y15.T 4 = 10 := ch1_7.2.2.1
theorem pcy15_7 : pc Y15.T 7 = 10 := ch1_7.2.2.2.1
theorem pcy15_10 : pc Y15.T 10 = 8 := ch1_7.2.2.2.2.1
theorem uy15 : okU (UU[15]!) Y15.T := ch1_7.2.2.2.2.2.1
theorem bd15_2 : ∀ D ∈ Ds2, Y15.T.length + D.G.bd ≤ 53 := ch1_7.2.2.2.2.2.2.1
theorem y16N : okN Y16 := ch1_7.2.2.2.2.2.2.2.1
theorem y16T : okT Y16.T := ch1_7.2.2.2.2.2.2.2.2.1
theorem hl16_2 : ∀ z ∈ HL16, z.x = 2 → okH Y16 Tx2 z := ch1_7.2.2.2.2.2.2.2.2.2.1
theorem xc16_0_1 : okXc Y16.p W16_0_1 Y16.T C16_0_1 := ch1_7.2.2.2.2.2.2.2.2.2.2.1
theorem xc16_3_0 : okXc Y16.p W16_3_0 Y16.T C16_3_0 := ch1_7.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc16_6_1 : okXc Y16.p W16_6_1 Y16.T C16_6_1 := ch1_7.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc16_9_0 : okXc Y16.p W16_9_0 Y16.T C16_9_0 := ch1_7.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc16_11_1 : okXc Y16.p W16_11_1 Y16.T C16_11_1 := ch1_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy16_3 : pc Y16.T 3 = 10 := ch1_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy16_9 : pc Y16.T 9 = 8 := ch1_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem uy16 : okU (UU[16]!) Y16.T := ch1_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bd16_2 : ∀ D ∈ Ds2, Y16.T.length + D.G.bd ≤ 53 := ch1_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
set_option maxHeartbeats 40000000 in
theorem ch2_0 : (big Y4 W4_0_2 C4_0_2 Gs4_0 (hardB HL4 0) = true) ∧
    (big Y4 W4_1_2 C4_1_2 Gs4_1 (hardB HL4 1) = true) ∧
    (big Y4 W4_2_2 C4_2_2 Gs4_2 (hardB HL4 2) = true) ∧
    (big Y4 W4_3_2 C4_3_2 Gs4_3 (hardB HL4 3) = true) ∧
    (big Y4 W4_4_2 C4_4_2 Gs4_4 (hardB HL4 4) = true) ∧
    (big Y4 W4_5_2 C4_5_2 Gs4_5 (hardB HL4 5) = true) ∧
    (big Y4 W4_6_2 C4_6_2 Gs4_6 (hardB HL4 6) = true) ∧
    (big Y4 W4_7_2 C4_7_2 Gs4_7 (hardB HL4 7) = true) ∧
    (big Y4 W4_8_2 C4_8_2 Gs4_8 (hardB HL4 8) = true) ∧
    (big Y4 W4_9_2 C4_9_2 Gs4_9 (hardB HL4 9) = true) ∧
    (big Y4 W4_10_2 C4_10_2 Gs4_10 (hardB HL4 10) = true) ∧
    (big Y4 W4_11_2 C4_11_2 Gs4_11 (hardB HL4 11) = true) ∧
    (big Y5 W5_0_2 C5_0_2 Gs5_0 (hardB HL5 0) = true) ∧
    (big Y5 W5_3_2 C5_3_2 Gs5_3 (hardB HL5 3) = true) ∧
    (big Y5 W5_6_2 C5_6_2 Gs5_6 (hardB HL5 6) = true) ∧
    (big Y5 W5_9_2 C5_9_2 Gs5_9 (hardB HL5 9) = true) ∧
    (big Y6 W6_0_2 C6_0_2 Gs6_0 (hardB HL6 0) = true) ∧
    (big Y6 W6_3_0 C6_3_0 Gs6_3 (hardB HL6 3) = true) ∧
    (big Y6 W6_3_3 C6_3_3 Gs6_3 (hardB HL6 3) = true) ∧
    (big Y6 W6_6_1 C6_6_1 Gs6_6 (hardB HL6 6) = true) ∧
    (big Y6 W6_6_4 C6_6_4 Gs6_6 (hardB HL6 6) = true) ∧
    (big Y6 W6_9_2 C6_9_2 Gs6_9 (hardB HL6 9) = true) ∧
    (big Y7 W7_0_0 C7_0_0 Gs7_0 (hardB HL7 0) = true) ∧
    (big Y7 W7_3_0 C7_3_0 Gs7_3 (hardB HL7 3) = true) ∧
    (big Y7 W7_6_0 C7_6_0 Gs7_6 (hardB HL7 6) = true) ∧
    (big Y7 W7_9_0 C7_9_0 Gs7_9 (hardB HL7 9) = true) ∧
    (big Y8 W8_0_0 C8_0_0 Gs8_0 (hardB HL8 0) = true) ∧
    (big Y8 W8_3_0 C8_3_0 Gs8_3 (hardB HL8 3) = true) ∧
    (big Y8 W8_6_0 C8_6_0 Gs8_6 (hardB HL8 6) = true) ∧
    (big Y8 W8_9_0 C8_9_0 Gs8_9 (hardB HL8 9) = true) ∧
    (big Y9 W9_0_0 C9_0_0 Gs9_0 (hardB HL9 0) = true) ∧
    (big Y9 W9_3_1 C9_3_1 Gs9_3 (hardB HL9 3) = true) ∧
    (big Y9 W9_9_0 C9_9_0 Gs9_9 (hardB HL9 9) = true) ∧
    (big Y10 W10_0_1 C10_0_1 Gs10_0 (hardB HL10 0) = true) ∧
    (big Y10 W10_0_4 C10_0_4 Gs10_0 (hardB HL10 0) = true) ∧
    (big Y10 W10_1_2 C10_1_2 Gs10_1 (hardB HL10 1) = true) ∧
    (big Y10 W10_2_0 C10_2_0 Gs10_2 (hardB HL10 2) = true) ∧
    (big Y10 W10_2_3 C10_2_3 Gs10_2 (hardB HL10 2) = true) ∧
    (big Y10 W10_3_1 C10_3_1 Gs10_3 (hardB HL10 3) = true) ∧
    (big Y10 W10_3_4 C10_3_4 Gs10_3 (hardB HL10 3) = true) := by
  have h0 : big Y4 W4_0_2 C4_0_2 Gs4_0 (hardB HL4 0) = true := by decide +kernel
  have h1 : big Y4 W4_1_2 C4_1_2 Gs4_1 (hardB HL4 1) = true := by decide +kernel
  have h2 : big Y4 W4_2_2 C4_2_2 Gs4_2 (hardB HL4 2) = true := by decide +kernel
  have h3 : big Y4 W4_3_2 C4_3_2 Gs4_3 (hardB HL4 3) = true := by decide +kernel
  have h4 : big Y4 W4_4_2 C4_4_2 Gs4_4 (hardB HL4 4) = true := by decide +kernel
  have h5 : big Y4 W4_5_2 C4_5_2 Gs4_5 (hardB HL4 5) = true := by decide +kernel
  have h6 : big Y4 W4_6_2 C4_6_2 Gs4_6 (hardB HL4 6) = true := by decide +kernel
  have h7 : big Y4 W4_7_2 C4_7_2 Gs4_7 (hardB HL4 7) = true := by decide +kernel
  have h8 : big Y4 W4_8_2 C4_8_2 Gs4_8 (hardB HL4 8) = true := by decide +kernel
  have h9 : big Y4 W4_9_2 C4_9_2 Gs4_9 (hardB HL4 9) = true := by decide +kernel
  have h10 : big Y4 W4_10_2 C4_10_2 Gs4_10 (hardB HL4 10) = true := by decide +kernel
  have h11 : big Y4 W4_11_2 C4_11_2 Gs4_11 (hardB HL4 11) = true := by decide +kernel
  have h12 : big Y5 W5_0_2 C5_0_2 Gs5_0 (hardB HL5 0) = true := by decide +kernel
  have h13 : big Y5 W5_3_2 C5_3_2 Gs5_3 (hardB HL5 3) = true := by decide +kernel
  have h14 : big Y5 W5_6_2 C5_6_2 Gs5_6 (hardB HL5 6) = true := by decide +kernel
  have h15 : big Y5 W5_9_2 C5_9_2 Gs5_9 (hardB HL5 9) = true := by decide +kernel
  have h16 : big Y6 W6_0_2 C6_0_2 Gs6_0 (hardB HL6 0) = true := by decide +kernel
  have h17 : big Y6 W6_3_0 C6_3_0 Gs6_3 (hardB HL6 3) = true := by decide +kernel
  have h18 : big Y6 W6_3_3 C6_3_3 Gs6_3 (hardB HL6 3) = true := by decide +kernel
  have h19 : big Y6 W6_6_1 C6_6_1 Gs6_6 (hardB HL6 6) = true := by decide +kernel
  have h20 : big Y6 W6_6_4 C6_6_4 Gs6_6 (hardB HL6 6) = true := by decide +kernel
  have h21 : big Y6 W6_9_2 C6_9_2 Gs6_9 (hardB HL6 9) = true := by decide +kernel
  have h22 : big Y7 W7_0_0 C7_0_0 Gs7_0 (hardB HL7 0) = true := by decide +kernel
  have h23 : big Y7 W7_3_0 C7_3_0 Gs7_3 (hardB HL7 3) = true := by decide +kernel
  have h24 : big Y7 W7_6_0 C7_6_0 Gs7_6 (hardB HL7 6) = true := by decide +kernel
  have h25 : big Y7 W7_9_0 C7_9_0 Gs7_9 (hardB HL7 9) = true := by decide +kernel
  have h26 : big Y8 W8_0_0 C8_0_0 Gs8_0 (hardB HL8 0) = true := by decide +kernel
  have h27 : big Y8 W8_3_0 C8_3_0 Gs8_3 (hardB HL8 3) = true := by decide +kernel
  have h28 : big Y8 W8_6_0 C8_6_0 Gs8_6 (hardB HL8 6) = true := by decide +kernel
  have h29 : big Y8 W8_9_0 C8_9_0 Gs8_9 (hardB HL8 9) = true := by decide +kernel
  have h30 : big Y9 W9_0_0 C9_0_0 Gs9_0 (hardB HL9 0) = true := by decide +kernel
  have h31 : big Y9 W9_3_1 C9_3_1 Gs9_3 (hardB HL9 3) = true := by decide +kernel
  have h32 : big Y9 W9_9_0 C9_9_0 Gs9_9 (hardB HL9 9) = true := by decide +kernel
  have h33 : big Y10 W10_0_1 C10_0_1 Gs10_0 (hardB HL10 0) = true := by decide +kernel
  have h34 : big Y10 W10_0_4 C10_0_4 Gs10_0 (hardB HL10 0) = true := by decide +kernel
  have h35 : big Y10 W10_1_2 C10_1_2 Gs10_1 (hardB HL10 1) = true := by decide +kernel
  have h36 : big Y10 W10_2_0 C10_2_0 Gs10_2 (hardB HL10 2) = true := by decide +kernel
  have h37 : big Y10 W10_2_3 C10_2_3 Gs10_2 (hardB HL10 2) = true := by decide +kernel
  have h38 : big Y10 W10_3_1 C10_3_1 Gs10_3 (hardB HL10 3) = true := by decide +kernel
  have h39 : big Y10 W10_3_4 C10_3_4 Gs10_3 (hardB HL10 3) = true := by decide +kernel
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39⟩
theorem bg4_0_2 : big Y4 W4_0_2 C4_0_2 Gs4_0 (hardB HL4 0) = true := ch2_0.1
theorem bg4_1_2 : big Y4 W4_1_2 C4_1_2 Gs4_1 (hardB HL4 1) = true := ch2_0.2.1
theorem bg4_2_2 : big Y4 W4_2_2 C4_2_2 Gs4_2 (hardB HL4 2) = true := ch2_0.2.2.1
theorem bg4_3_2 : big Y4 W4_3_2 C4_3_2 Gs4_3 (hardB HL4 3) = true := ch2_0.2.2.2.1
theorem bg4_4_2 : big Y4 W4_4_2 C4_4_2 Gs4_4 (hardB HL4 4) = true := ch2_0.2.2.2.2.1
theorem bg4_5_2 : big Y4 W4_5_2 C4_5_2 Gs4_5 (hardB HL4 5) = true := ch2_0.2.2.2.2.2.1
theorem bg4_6_2 : big Y4 W4_6_2 C4_6_2 Gs4_6 (hardB HL4 6) = true := ch2_0.2.2.2.2.2.2.1
theorem bg4_7_2 : big Y4 W4_7_2 C4_7_2 Gs4_7 (hardB HL4 7) = true := ch2_0.2.2.2.2.2.2.2.1
theorem bg4_8_2 : big Y4 W4_8_2 C4_8_2 Gs4_8 (hardB HL4 8) = true := ch2_0.2.2.2.2.2.2.2.2.1
theorem bg4_9_2 : big Y4 W4_9_2 C4_9_2 Gs4_9 (hardB HL4 9) = true := ch2_0.2.2.2.2.2.2.2.2.2.1
theorem bg4_10_2 : big Y4 W4_10_2 C4_10_2 Gs4_10 (hardB HL4 10) = true := ch2_0.2.2.2.2.2.2.2.2.2.2.1
theorem bg4_11_2 : big Y4 W4_11_2 C4_11_2 Gs4_11 (hardB HL4 11) = true := ch2_0.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg5_0_2 : big Y5 W5_0_2 C5_0_2 Gs5_0 (hardB HL5 0) = true := ch2_0.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg5_3_2 : big Y5 W5_3_2 C5_3_2 Gs5_3 (hardB HL5 3) = true := ch2_0.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg5_6_2 : big Y5 W5_6_2 C5_6_2 Gs5_6 (hardB HL5 6) = true := ch2_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg5_9_2 : big Y5 W5_9_2 C5_9_2 Gs5_9 (hardB HL5 9) = true := ch2_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg6_0_2 : big Y6 W6_0_2 C6_0_2 Gs6_0 (hardB HL6 0) = true := ch2_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg6_3_0 : big Y6 W6_3_0 C6_3_0 Gs6_3 (hardB HL6 3) = true := ch2_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg6_3_3 : big Y6 W6_3_3 C6_3_3 Gs6_3 (hardB HL6 3) = true := ch2_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg6_6_1 : big Y6 W6_6_1 C6_6_1 Gs6_6 (hardB HL6 6) = true := ch2_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg6_6_4 : big Y6 W6_6_4 C6_6_4 Gs6_6 (hardB HL6 6) = true := ch2_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg6_9_2 : big Y6 W6_9_2 C6_9_2 Gs6_9 (hardB HL6 9) = true := ch2_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg7_0_0 : big Y7 W7_0_0 C7_0_0 Gs7_0 (hardB HL7 0) = true := ch2_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg7_3_0 : big Y7 W7_3_0 C7_3_0 Gs7_3 (hardB HL7 3) = true := ch2_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg7_6_0 : big Y7 W7_6_0 C7_6_0 Gs7_6 (hardB HL7 6) = true := ch2_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg7_9_0 : big Y7 W7_9_0 C7_9_0 Gs7_9 (hardB HL7 9) = true := ch2_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg8_0_0 : big Y8 W8_0_0 C8_0_0 Gs8_0 (hardB HL8 0) = true := ch2_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg8_3_0 : big Y8 W8_3_0 C8_3_0 Gs8_3 (hardB HL8 3) = true := ch2_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg8_6_0 : big Y8 W8_6_0 C8_6_0 Gs8_6 (hardB HL8 6) = true := ch2_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg8_9_0 : big Y8 W8_9_0 C8_9_0 Gs8_9 (hardB HL8 9) = true := ch2_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg9_0_0 : big Y9 W9_0_0 C9_0_0 Gs9_0 (hardB HL9 0) = true := ch2_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg9_3_1 : big Y9 W9_3_1 C9_3_1 Gs9_3 (hardB HL9 3) = true := ch2_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg9_9_0 : big Y9 W9_9_0 C9_9_0 Gs9_9 (hardB HL9 9) = true := ch2_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg10_0_1 : big Y10 W10_0_1 C10_0_1 Gs10_0 (hardB HL10 0) = true := ch2_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg10_0_4 : big Y10 W10_0_4 C10_0_4 Gs10_0 (hardB HL10 0) = true := ch2_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg10_1_2 : big Y10 W10_1_2 C10_1_2 Gs10_1 (hardB HL10 1) = true := ch2_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg10_2_0 : big Y10 W10_2_0 C10_2_0 Gs10_2 (hardB HL10 2) = true := ch2_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg10_2_3 : big Y10 W10_2_3 C10_2_3 Gs10_2 (hardB HL10 2) = true := ch2_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg10_3_1 : big Y10 W10_3_1 C10_3_1 Gs10_3 (hardB HL10 3) = true := ch2_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg10_3_4 : big Y10 W10_3_4 C10_3_4 Gs10_3 (hardB HL10 3) = true := ch2_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
set_option maxHeartbeats 40000000 in
theorem ch2_1 : (big Y10 W10_4_2 C10_4_2 Gs10_4 (hardB HL10 4) = true) ∧
    (big Y10 W10_5_0 C10_5_0 Gs10_5 (hardB HL10 5) = true) ∧
    (big Y10 W10_5_3 C10_5_3 Gs10_5 (hardB HL10 5) = true) ∧
    (big Y10 W10_6_1 C10_6_1 Gs10_6 (hardB HL10 6) = true) ∧
    (big Y10 W10_6_4 C10_6_4 Gs10_6 (hardB HL10 6) = true) ∧
    (big Y10 W10_7_2 C10_7_2 Gs10_7 (hardB HL10 7) = true) ∧
    (big Y10 W10_8_0 C10_8_0 Gs10_8 (hardB HL10 8) = true) ∧
    (big Y10 W10_8_3 C10_8_3 Gs10_8 (hardB HL10 8) = true) ∧
    (big Y10 W10_9_1 C10_9_1 Gs10_9 (hardB HL10 9) = true) ∧
    (big Y10 W10_9_4 C10_9_4 Gs10_9 (hardB HL10 9) = true) ∧
    (big Y10 W10_10_2 C10_10_2 Gs10_10 (hardB HL10 10) = true) ∧
    (big Y10 W10_11_0 C10_11_0 Gs10_11 (hardB HL10 11) = true) ∧
    (big Y10 W10_11_3 C10_11_3 Gs10_11 (hardB HL10 11) = true) ∧
    (big Y11 W11_0_1 C11_0_1 Gs11_0 (hardB HL11 0) = true) ∧
    (big Y11 W11_2_0 C11_2_0 Gs11_2 (hardB HL11 2) = true) ∧
    (big Y11 W11_3_1 C11_3_1 Gs11_3 (hardB HL11 3) = true) ∧
    (big Y11 W11_5_0 C11_5_0 Gs11_5 (hardB HL11 5) = true) ∧
    (big Y11 W11_6_1 C11_6_1 Gs11_6 (hardB HL11 6) = true) ∧
    (big Y11 W11_8_0 C11_8_0 Gs11_8 (hardB HL11 8) = true) ∧
    (big Y11 W11_9_1 C11_9_1 Gs11_9 (hardB HL11 9) = true) ∧
    (big Y11 W11_11_0 C11_11_0 Gs11_11 (hardB HL11 11) = true) ∧
    (big Y12 W12_0_1 C12_0_1 Gs12_0 (hardB HL12 0) = true) ∧
    (big Y12 W12_1_1 C12_1_1 Gs12_1 (hardB HL12 1) = true) ∧
    (big Y12 W12_2_1 C12_2_1 Gs12_2 (hardB HL12 2) = true) ∧
    (big Y12 W12_3_1 C12_3_1 Gs12_3 (hardB HL12 3) = true) ∧
    (big Y12 W12_4_1 C12_4_1 Gs12_4 (hardB HL12 4) = true) ∧
    (big Y12 W12_5_1 C12_5_1 Gs12_5 (hardB HL12 5) = true) ∧
    (big Y12 W12_6_1 C12_6_1 Gs12_6 (hardB HL12 6) = true) ∧
    (big Y12 W12_7_1 C12_7_1 Gs12_7 (hardB HL12 7) = true) ∧
    (big Y12 W12_8_1 C12_8_1 Gs12_8 (hardB HL12 8) = true) ∧
    (big Y12 W12_9_1 C12_9_1 Gs12_9 (hardB HL12 9) = true) ∧
    (big Y12 W12_10_1 C12_10_1 Gs12_10 (hardB HL12 10) = true) ∧
    (big Y12 W12_11_1 C12_11_1 Gs12_11 (hardB HL12 11) = true) ∧
    (big Y13 W13_0_1 C13_0_1 Gs13_0 (hardB HL13 0) = true) ∧
    (big Y13 W13_2_0 C13_2_0 Gs13_2 (hardB HL13 2) = true) ∧
    (big Y13 W13_3_1 C13_3_1 Gs13_3 (hardB HL13 3) = true) ∧
    (big Y13 W13_5_0 C13_5_0 Gs13_5 (hardB HL13 5) = true) ∧
    (big Y13 W13_6_1 C13_6_1 Gs13_6 (hardB HL13 6) = true) ∧
    (big Y13 W13_8_0 C13_8_0 Gs13_8 (hardB HL13 8) = true) ∧
    (big Y13 W13_9_1 C13_9_1 Gs13_9 (hardB HL13 9) = true) := by
  have h0 : big Y10 W10_4_2 C10_4_2 Gs10_4 (hardB HL10 4) = true := by decide +kernel
  have h1 : big Y10 W10_5_0 C10_5_0 Gs10_5 (hardB HL10 5) = true := by decide +kernel
  have h2 : big Y10 W10_5_3 C10_5_3 Gs10_5 (hardB HL10 5) = true := by decide +kernel
  have h3 : big Y10 W10_6_1 C10_6_1 Gs10_6 (hardB HL10 6) = true := by decide +kernel
  have h4 : big Y10 W10_6_4 C10_6_4 Gs10_6 (hardB HL10 6) = true := by decide +kernel
  have h5 : big Y10 W10_7_2 C10_7_2 Gs10_7 (hardB HL10 7) = true := by decide +kernel
  have h6 : big Y10 W10_8_0 C10_8_0 Gs10_8 (hardB HL10 8) = true := by decide +kernel
  have h7 : big Y10 W10_8_3 C10_8_3 Gs10_8 (hardB HL10 8) = true := by decide +kernel
  have h8 : big Y10 W10_9_1 C10_9_1 Gs10_9 (hardB HL10 9) = true := by decide +kernel
  have h9 : big Y10 W10_9_4 C10_9_4 Gs10_9 (hardB HL10 9) = true := by decide +kernel
  have h10 : big Y10 W10_10_2 C10_10_2 Gs10_10 (hardB HL10 10) = true := by decide +kernel
  have h11 : big Y10 W10_11_0 C10_11_0 Gs10_11 (hardB HL10 11) = true := by decide +kernel
  have h12 : big Y10 W10_11_3 C10_11_3 Gs10_11 (hardB HL10 11) = true := by decide +kernel
  have h13 : big Y11 W11_0_1 C11_0_1 Gs11_0 (hardB HL11 0) = true := by decide +kernel
  have h14 : big Y11 W11_2_0 C11_2_0 Gs11_2 (hardB HL11 2) = true := by decide +kernel
  have h15 : big Y11 W11_3_1 C11_3_1 Gs11_3 (hardB HL11 3) = true := by decide +kernel
  have h16 : big Y11 W11_5_0 C11_5_0 Gs11_5 (hardB HL11 5) = true := by decide +kernel
  have h17 : big Y11 W11_6_1 C11_6_1 Gs11_6 (hardB HL11 6) = true := by decide +kernel
  have h18 : big Y11 W11_8_0 C11_8_0 Gs11_8 (hardB HL11 8) = true := by decide +kernel
  have h19 : big Y11 W11_9_1 C11_9_1 Gs11_9 (hardB HL11 9) = true := by decide +kernel
  have h20 : big Y11 W11_11_0 C11_11_0 Gs11_11 (hardB HL11 11) = true := by decide +kernel
  have h21 : big Y12 W12_0_1 C12_0_1 Gs12_0 (hardB HL12 0) = true := by decide +kernel
  have h22 : big Y12 W12_1_1 C12_1_1 Gs12_1 (hardB HL12 1) = true := by decide +kernel
  have h23 : big Y12 W12_2_1 C12_2_1 Gs12_2 (hardB HL12 2) = true := by decide +kernel
  have h24 : big Y12 W12_3_1 C12_3_1 Gs12_3 (hardB HL12 3) = true := by decide +kernel
  have h25 : big Y12 W12_4_1 C12_4_1 Gs12_4 (hardB HL12 4) = true := by decide +kernel
  have h26 : big Y12 W12_5_1 C12_5_1 Gs12_5 (hardB HL12 5) = true := by decide +kernel
  have h27 : big Y12 W12_6_1 C12_6_1 Gs12_6 (hardB HL12 6) = true := by decide +kernel
  have h28 : big Y12 W12_7_1 C12_7_1 Gs12_7 (hardB HL12 7) = true := by decide +kernel
  have h29 : big Y12 W12_8_1 C12_8_1 Gs12_8 (hardB HL12 8) = true := by decide +kernel
  have h30 : big Y12 W12_9_1 C12_9_1 Gs12_9 (hardB HL12 9) = true := by decide +kernel
  have h31 : big Y12 W12_10_1 C12_10_1 Gs12_10 (hardB HL12 10) = true := by decide +kernel
  have h32 : big Y12 W12_11_1 C12_11_1 Gs12_11 (hardB HL12 11) = true := by decide +kernel
  have h33 : big Y13 W13_0_1 C13_0_1 Gs13_0 (hardB HL13 0) = true := by decide +kernel
  have h34 : big Y13 W13_2_0 C13_2_0 Gs13_2 (hardB HL13 2) = true := by decide +kernel
  have h35 : big Y13 W13_3_1 C13_3_1 Gs13_3 (hardB HL13 3) = true := by decide +kernel
  have h36 : big Y13 W13_5_0 C13_5_0 Gs13_5 (hardB HL13 5) = true := by decide +kernel
  have h37 : big Y13 W13_6_1 C13_6_1 Gs13_6 (hardB HL13 6) = true := by decide +kernel
  have h38 : big Y13 W13_8_0 C13_8_0 Gs13_8 (hardB HL13 8) = true := by decide +kernel
  have h39 : big Y13 W13_9_1 C13_9_1 Gs13_9 (hardB HL13 9) = true := by decide +kernel
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39⟩
theorem bg10_4_2 : big Y10 W10_4_2 C10_4_2 Gs10_4 (hardB HL10 4) = true := ch2_1.1
theorem bg10_5_0 : big Y10 W10_5_0 C10_5_0 Gs10_5 (hardB HL10 5) = true := ch2_1.2.1
theorem bg10_5_3 : big Y10 W10_5_3 C10_5_3 Gs10_5 (hardB HL10 5) = true := ch2_1.2.2.1
theorem bg10_6_1 : big Y10 W10_6_1 C10_6_1 Gs10_6 (hardB HL10 6) = true := ch2_1.2.2.2.1
theorem bg10_6_4 : big Y10 W10_6_4 C10_6_4 Gs10_6 (hardB HL10 6) = true := ch2_1.2.2.2.2.1
theorem bg10_7_2 : big Y10 W10_7_2 C10_7_2 Gs10_7 (hardB HL10 7) = true := ch2_1.2.2.2.2.2.1
theorem bg10_8_0 : big Y10 W10_8_0 C10_8_0 Gs10_8 (hardB HL10 8) = true := ch2_1.2.2.2.2.2.2.1
theorem bg10_8_3 : big Y10 W10_8_3 C10_8_3 Gs10_8 (hardB HL10 8) = true := ch2_1.2.2.2.2.2.2.2.1
theorem bg10_9_1 : big Y10 W10_9_1 C10_9_1 Gs10_9 (hardB HL10 9) = true := ch2_1.2.2.2.2.2.2.2.2.1
theorem bg10_9_4 : big Y10 W10_9_4 C10_9_4 Gs10_9 (hardB HL10 9) = true := ch2_1.2.2.2.2.2.2.2.2.2.1
theorem bg10_10_2 : big Y10 W10_10_2 C10_10_2 Gs10_10 (hardB HL10 10) = true := ch2_1.2.2.2.2.2.2.2.2.2.2.1
theorem bg10_11_0 : big Y10 W10_11_0 C10_11_0 Gs10_11 (hardB HL10 11) = true := ch2_1.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg10_11_3 : big Y10 W10_11_3 C10_11_3 Gs10_11 (hardB HL10 11) = true := ch2_1.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg11_0_1 : big Y11 W11_0_1 C11_0_1 Gs11_0 (hardB HL11 0) = true := ch2_1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg11_2_0 : big Y11 W11_2_0 C11_2_0 Gs11_2 (hardB HL11 2) = true := ch2_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg11_3_1 : big Y11 W11_3_1 C11_3_1 Gs11_3 (hardB HL11 3) = true := ch2_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg11_5_0 : big Y11 W11_5_0 C11_5_0 Gs11_5 (hardB HL11 5) = true := ch2_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg11_6_1 : big Y11 W11_6_1 C11_6_1 Gs11_6 (hardB HL11 6) = true := ch2_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg11_8_0 : big Y11 W11_8_0 C11_8_0 Gs11_8 (hardB HL11 8) = true := ch2_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg11_9_1 : big Y11 W11_9_1 C11_9_1 Gs11_9 (hardB HL11 9) = true := ch2_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg11_11_0 : big Y11 W11_11_0 C11_11_0 Gs11_11 (hardB HL11 11) = true := ch2_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg12_0_1 : big Y12 W12_0_1 C12_0_1 Gs12_0 (hardB HL12 0) = true := ch2_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg12_1_1 : big Y12 W12_1_1 C12_1_1 Gs12_1 (hardB HL12 1) = true := ch2_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg12_2_1 : big Y12 W12_2_1 C12_2_1 Gs12_2 (hardB HL12 2) = true := ch2_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg12_3_1 : big Y12 W12_3_1 C12_3_1 Gs12_3 (hardB HL12 3) = true := ch2_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg12_4_1 : big Y12 W12_4_1 C12_4_1 Gs12_4 (hardB HL12 4) = true := ch2_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg12_5_1 : big Y12 W12_5_1 C12_5_1 Gs12_5 (hardB HL12 5) = true := ch2_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg12_6_1 : big Y12 W12_6_1 C12_6_1 Gs12_6 (hardB HL12 6) = true := ch2_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg12_7_1 : big Y12 W12_7_1 C12_7_1 Gs12_7 (hardB HL12 7) = true := ch2_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg12_8_1 : big Y12 W12_8_1 C12_8_1 Gs12_8 (hardB HL12 8) = true := ch2_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg12_9_1 : big Y12 W12_9_1 C12_9_1 Gs12_9 (hardB HL12 9) = true := ch2_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg12_10_1 : big Y12 W12_10_1 C12_10_1 Gs12_10 (hardB HL12 10) = true := ch2_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg12_11_1 : big Y12 W12_11_1 C12_11_1 Gs12_11 (hardB HL12 11) = true := ch2_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg13_0_1 : big Y13 W13_0_1 C13_0_1 Gs13_0 (hardB HL13 0) = true := ch2_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg13_2_0 : big Y13 W13_2_0 C13_2_0 Gs13_2 (hardB HL13 2) = true := ch2_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg13_3_1 : big Y13 W13_3_1 C13_3_1 Gs13_3 (hardB HL13 3) = true := ch2_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg13_5_0 : big Y13 W13_5_0 C13_5_0 Gs13_5 (hardB HL13 5) = true := ch2_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg13_6_1 : big Y13 W13_6_1 C13_6_1 Gs13_6 (hardB HL13 6) = true := ch2_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg13_8_0 : big Y13 W13_8_0 C13_8_0 Gs13_8 (hardB HL13 8) = true := ch2_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg13_9_1 : big Y13 W13_9_1 C13_9_1 Gs13_9 (hardB HL13 9) = true := ch2_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
set_option maxHeartbeats 40000000 in
theorem ch2_2 : (big Y13 W13_11_0 C13_11_0 Gs13_11 (hardB HL13 11) = true) ∧
    (big Y14 W14_0_1 C14_0_1 Gs14_0 (hardB HL14 0) = true) ∧
    (big Y14 W14_3_0 C14_3_0 Gs14_3 (hardB HL14 3) = true) ∧
    (big Y14 W14_10_1 C14_10_1 Gs14_10 (hardB HL14 10) = true) ∧
    (big Y15 W15_1_0 C15_1_0 Gs15_1 (hardB HL15 1) = true) ∧
    (big Y15 W15_2_1 C15_2_1 Gs15_2 (hardB HL15 2) = true) ∧
    (big Y15 W15_4_0 C15_4_0 Gs15_4 (hardB HL15 4) = true) ∧
    (big Y15 W15_5_1 C15_5_1 Gs15_5 (hardB HL15 5) = true) ∧
    (big Y15 W15_7_0 C15_7_0 Gs15_7 (hardB HL15 7) = true) ∧
    (big Y15 W15_8_1 C15_8_1 Gs15_8 (hardB HL15 8) = true) ∧
    (big Y15 W15_10_0 C15_10_0 Gs15_10 (hardB HL15 10) = true) ∧
    (big Y15 W15_11_1 C15_11_1 Gs15_11 (hardB HL15 11) = true) ∧
    (big Y16 W16_2_0 C16_2_0 Gs16_2 (hardB HL16 2) = true) ∧
    (big Y16 W16_3_1 C16_3_1 Gs16_3 (hardB HL16 3) = true) ∧
    (big Y16 W16_7_0 C16_7_0 Gs16_7 (hardB HL16 7) = true) ∧
    (big Y16 W16_9_1 C16_9_1 Gs16_9 (hardB HL16 9) = true) ∧
    (okXs Tx2 2 Ds2) ∧
    (okU (UU[1]!) Tx1) ∧
    (pc Tx0 D0.G.j = 8) ∧
    (pc Tx1 D3.G.j = 10) ∧
    (pc Tx2 D6.G.j = 10) ∧
    (pc Tx3 D9.G.j = 8) ∧
    (okA Y4) ∧
    (∀ z ∈ HL4, z.x = 0 → okH Y4 Tx0 z) ∧
    (∀ z ∈ HL4, z.x = 3 → okH Y4 Tx3 z) ∧
    (okXc Y4.p W4_0_2 Y4.T C4_0_2) ∧
    (okXc Y4.p W4_1_2 Y4.T C4_1_2) ∧
    (okXc Y4.p W4_2_2 Y4.T C4_2_2) ∧
    (okXc Y4.p W4_3_2 Y4.T C4_3_2) ∧
    (okXc Y4.p W4_4_2 Y4.T C4_4_2) ∧
    (okXc Y4.p W4_5_2 Y4.T C4_5_2) ∧
    (okXc Y4.p W4_6_2 Y4.T C4_6_2) ∧
    (okXc Y4.p W4_7_2 Y4.T C4_7_2) ∧
    (okXc Y4.p W4_8_2 Y4.T C4_8_2) ∧
    (okXc Y4.p W4_9_2 Y4.T C4_9_2) ∧
    (okXc Y4.p W4_10_2 Y4.T C4_10_2) ∧
    (okXc Y4.p W4_11_2 Y4.T C4_11_2) ∧
    (pc Y4.T 2 = 8) ∧
    (pc Y4.T 5 = 10) ∧
    (pc Y4.T 8 = 8) := by
  have h0 : big Y13 W13_11_0 C13_11_0 Gs13_11 (hardB HL13 11) = true := by decide +kernel
  have h1 : big Y14 W14_0_1 C14_0_1 Gs14_0 (hardB HL14 0) = true := by decide +kernel
  have h2 : big Y14 W14_3_0 C14_3_0 Gs14_3 (hardB HL14 3) = true := by decide +kernel
  have h3 : big Y14 W14_10_1 C14_10_1 Gs14_10 (hardB HL14 10) = true := by decide +kernel
  have h4 : big Y15 W15_1_0 C15_1_0 Gs15_1 (hardB HL15 1) = true := by decide +kernel
  have h5 : big Y15 W15_2_1 C15_2_1 Gs15_2 (hardB HL15 2) = true := by decide +kernel
  have h6 : big Y15 W15_4_0 C15_4_0 Gs15_4 (hardB HL15 4) = true := by decide +kernel
  have h7 : big Y15 W15_5_1 C15_5_1 Gs15_5 (hardB HL15 5) = true := by decide +kernel
  have h8 : big Y15 W15_7_0 C15_7_0 Gs15_7 (hardB HL15 7) = true := by decide +kernel
  have h9 : big Y15 W15_8_1 C15_8_1 Gs15_8 (hardB HL15 8) = true := by decide +kernel
  have h10 : big Y15 W15_10_0 C15_10_0 Gs15_10 (hardB HL15 10) = true := by decide +kernel
  have h11 : big Y15 W15_11_1 C15_11_1 Gs15_11 (hardB HL15 11) = true := by decide +kernel
  have h12 : big Y16 W16_2_0 C16_2_0 Gs16_2 (hardB HL16 2) = true := by decide +kernel
  have h13 : big Y16 W16_3_1 C16_3_1 Gs16_3 (hardB HL16 3) = true := by decide +kernel
  have h14 : big Y16 W16_7_0 C16_7_0 Gs16_7 (hardB HL16 7) = true := by decide +kernel
  have h15 : big Y16 W16_9_1 C16_9_1 Gs16_9 (hardB HL16 9) = true := by decide +kernel
  have h16 : okXs Tx2 2 Ds2 := by decide +kernel
  have h17 : okU (UU[1]!) Tx1 := by decide +kernel
  have h18 : pc Tx0 D0.G.j = 8 := by decide +kernel
  have h19 : pc Tx1 D3.G.j = 10 := by decide +kernel
  have h20 : pc Tx2 D6.G.j = 10 := by decide +kernel
  have h21 : pc Tx3 D9.G.j = 8 := by decide +kernel
  have h22 : okA Y4 := by decide +kernel
  have h23 : ∀ z ∈ HL4, z.x = 0 → okH Y4 Tx0 z := by decide +kernel
  have h24 : ∀ z ∈ HL4, z.x = 3 → okH Y4 Tx3 z := by decide +kernel
  have h25 : okXc Y4.p W4_0_2 Y4.T C4_0_2 := by decide +kernel
  have h26 : okXc Y4.p W4_1_2 Y4.T C4_1_2 := by decide +kernel
  have h27 : okXc Y4.p W4_2_2 Y4.T C4_2_2 := by decide +kernel
  have h28 : okXc Y4.p W4_3_2 Y4.T C4_3_2 := by decide +kernel
  have h29 : okXc Y4.p W4_4_2 Y4.T C4_4_2 := by decide +kernel
  have h30 : okXc Y4.p W4_5_2 Y4.T C4_5_2 := by decide +kernel
  have h31 : okXc Y4.p W4_6_2 Y4.T C4_6_2 := by decide +kernel
  have h32 : okXc Y4.p W4_7_2 Y4.T C4_7_2 := by decide +kernel
  have h33 : okXc Y4.p W4_8_2 Y4.T C4_8_2 := by decide +kernel
  have h34 : okXc Y4.p W4_9_2 Y4.T C4_9_2 := by decide +kernel
  have h35 : okXc Y4.p W4_10_2 Y4.T C4_10_2 := by decide +kernel
  have h36 : okXc Y4.p W4_11_2 Y4.T C4_11_2 := by decide +kernel
  have h37 : pc Y4.T 2 = 8 := by decide +kernel
  have h38 : pc Y4.T 5 = 10 := by decide +kernel
  have h39 : pc Y4.T 8 = 8 := by decide +kernel
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39⟩
theorem bg13_11_0 : big Y13 W13_11_0 C13_11_0 Gs13_11 (hardB HL13 11) = true := ch2_2.1
theorem bg14_0_1 : big Y14 W14_0_1 C14_0_1 Gs14_0 (hardB HL14 0) = true := ch2_2.2.1
theorem bg14_3_0 : big Y14 W14_3_0 C14_3_0 Gs14_3 (hardB HL14 3) = true := ch2_2.2.2.1
theorem bg14_10_1 : big Y14 W14_10_1 C14_10_1 Gs14_10 (hardB HL14 10) = true := ch2_2.2.2.2.1
theorem bg15_1_0 : big Y15 W15_1_0 C15_1_0 Gs15_1 (hardB HL15 1) = true := ch2_2.2.2.2.2.1
theorem bg15_2_1 : big Y15 W15_2_1 C15_2_1 Gs15_2 (hardB HL15 2) = true := ch2_2.2.2.2.2.2.1
theorem bg15_4_0 : big Y15 W15_4_0 C15_4_0 Gs15_4 (hardB HL15 4) = true := ch2_2.2.2.2.2.2.2.1
theorem bg15_5_1 : big Y15 W15_5_1 C15_5_1 Gs15_5 (hardB HL15 5) = true := ch2_2.2.2.2.2.2.2.2.1
theorem bg15_7_0 : big Y15 W15_7_0 C15_7_0 Gs15_7 (hardB HL15 7) = true := ch2_2.2.2.2.2.2.2.2.2.1
theorem bg15_8_1 : big Y15 W15_8_1 C15_8_1 Gs15_8 (hardB HL15 8) = true := ch2_2.2.2.2.2.2.2.2.2.2.1
theorem bg15_10_0 : big Y15 W15_10_0 C15_10_0 Gs15_10 (hardB HL15 10) = true := ch2_2.2.2.2.2.2.2.2.2.2.2.1
theorem bg15_11_1 : big Y15 W15_11_1 C15_11_1 Gs15_11 (hardB HL15 11) = true := ch2_2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg16_2_0 : big Y16 W16_2_0 C16_2_0 Gs16_2 (hardB HL16 2) = true := ch2_2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg16_3_1 : big Y16 W16_3_1 C16_3_1 Gs16_3 (hardB HL16 3) = true := ch2_2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg16_7_0 : big Y16 W16_7_0 C16_7_0 Gs16_7 (hardB HL16 7) = true := ch2_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bg16_9_1 : big Y16 W16_9_1 C16_9_1 Gs16_9 (hardB HL16 9) = true := ch2_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem okx2 : okXs Tx2 2 Ds2 := ch2_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ux1 : okU (UU[1]!) Tx1 := ch2_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcx0 : pc Tx0 D0.G.j = 8 := ch2_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcx3 : pc Tx1 D3.G.j = 10 := ch2_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcx6 : pc Tx2 D6.G.j = 10 := ch2_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcx9 : pc Tx3 D9.G.j = 8 := ch2_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y4A : okA Y4 := ch2_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hl4_0 : ∀ z ∈ HL4, z.x = 0 → okH Y4 Tx0 z := ch2_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hl4_3 : ∀ z ∈ HL4, z.x = 3 → okH Y4 Tx3 z := ch2_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc4_0_2 : okXc Y4.p W4_0_2 Y4.T C4_0_2 := ch2_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc4_1_2 : okXc Y4.p W4_1_2 Y4.T C4_1_2 := ch2_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc4_2_2 : okXc Y4.p W4_2_2 Y4.T C4_2_2 := ch2_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc4_3_2 : okXc Y4.p W4_3_2 Y4.T C4_3_2 := ch2_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc4_4_2 : okXc Y4.p W4_4_2 Y4.T C4_4_2 := ch2_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc4_5_2 : okXc Y4.p W4_5_2 Y4.T C4_5_2 := ch2_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc4_6_2 : okXc Y4.p W4_6_2 Y4.T C4_6_2 := ch2_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc4_7_2 : okXc Y4.p W4_7_2 Y4.T C4_7_2 := ch2_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc4_8_2 : okXc Y4.p W4_8_2 Y4.T C4_8_2 := ch2_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc4_9_2 : okXc Y4.p W4_9_2 Y4.T C4_9_2 := ch2_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc4_10_2 : okXc Y4.p W4_10_2 Y4.T C4_10_2 := ch2_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc4_11_2 : okXc Y4.p W4_11_2 Y4.T C4_11_2 := ch2_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy4_2 : pc Y4.T 2 = 8 := ch2_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy4_5 : pc Y4.T 5 = 10 := ch2_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy4_8 : pc Y4.T 8 = 8 := ch2_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
set_option maxHeartbeats 40000000 in
theorem ch2_3 : (pc Y4.T 11 = 8) ∧
    (∀ D ∈ Ds0, Y4.T.length + D.G.bd ≤ 53) ∧
    (∀ D ∈ Ds3, Y4.T.length + D.G.bd ≤ 53) ∧
    (okA Y5) ∧
    (∀ z ∈ HL5, z.x = 0 → okH Y5 Tx0 z) ∧
    (∀ z ∈ HL5, z.x = 3 → okH Y5 Tx3 z) ∧
    (okXc Y5.p W5_0_2 Y5.T C5_0_2) ∧
    (okXc Y5.p W5_3_2 Y5.T C5_3_2) ∧
    (okXc Y5.p W5_6_2 Y5.T C5_6_2) ∧
    (okXc Y5.p W5_9_2 Y5.T C5_9_2) ∧
    (pc Y5.T 6 = 10) ∧
    (okU (UU[5]!) Y5.T) ∧
    (∀ D ∈ Ds2, Y5.T.length + D.G.bd ≤ 53) ∧
    (okN Y6) ∧
    (okT Y6.T) ∧
    (∀ z ∈ HL6, z.x = 2 → okH Y6 Tx2 z) ∧
    (okXc Y6.p W6_0_1 Y6.T C6_0_1) ∧
    (okXc Y6.p W6_0_4 Y6.T C6_0_4) ∧
    (okXc Y6.p W6_3_2 Y6.T C6_3_2) ∧
    (okXc Y6.p W6_6_0 Y6.T C6_6_0) ∧
    (okXc Y6.p W6_6_3 Y6.T C6_6_3) ∧
    (okXc Y6.p W6_9_1 Y6.T C6_9_1) ∧
    (okXc Y6.p W6_9_4 Y6.T C6_9_4) ∧
    (pc Y6.T 6 = 10) ∧
    (okU (UU[6]!) Y6.T) ∧
    (∀ D ∈ Ds2, Y6.T.length + D.G.bd ≤ 53) ∧
    (okN Y7) ∧
    (okT Y7.T) ∧
    (∀ z ∈ HL7, z.x = 2 → okH Y7 Tx2 z) ∧
    (okXc Y7.p W7_0_1 Y7.T C7_0_1) ∧
    (okXc Y7.p W7_3_1 Y7.T C7_3_1) ∧
    (okXc Y7.p W7_6_1 Y7.T C7_6_1) ∧
    (okXc Y7.p W7_9_1 Y7.T C7_9_1) ∧
    (pc Y7.T 3 = 10) ∧
    ((∀ L ∈ Ls7, okG Y7.T L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp7, e < 12 ∧ ∃ L ∈ Ls7, gl L e = v) ∧
    (∀ D ∈ Ds1, Y7.T.length + D.G.bd ≤ 53) ∧
    (okF Y8) ∧
    (okD Y8) ∧
    (∀ z ∈ HL8, z.x = 1 → okH Y8 Tx1 z) ∧
    (okXc Y8.p W8_0_0 Y8.T C8_0_0) := by
  have h0 : pc Y4.T 11 = 8 := by decide +kernel
  have h1 : ∀ D ∈ Ds0, Y4.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h2 : ∀ D ∈ Ds3, Y4.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h3 : okA Y5 := by decide +kernel
  have h4 : ∀ z ∈ HL5, z.x = 0 → okH Y5 Tx0 z := by decide +kernel
  have h5 : ∀ z ∈ HL5, z.x = 3 → okH Y5 Tx3 z := by decide +kernel
  have h6 : okXc Y5.p W5_0_2 Y5.T C5_0_2 := by decide +kernel
  have h7 : okXc Y5.p W5_3_2 Y5.T C5_3_2 := by decide +kernel
  have h8 : okXc Y5.p W5_6_2 Y5.T C5_6_2 := by decide +kernel
  have h9 : okXc Y5.p W5_9_2 Y5.T C5_9_2 := by decide +kernel
  have h10 : pc Y5.T 6 = 10 := by decide +kernel
  have h11 : okU (UU[5]!) Y5.T := by decide +kernel
  have h12 : ∀ D ∈ Ds2, Y5.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h13 : okN Y6 := by decide +kernel
  have h14 : okT Y6.T := by decide +kernel
  have h15 : ∀ z ∈ HL6, z.x = 2 → okH Y6 Tx2 z := by decide +kernel
  have h16 : okXc Y6.p W6_0_1 Y6.T C6_0_1 := by decide +kernel
  have h17 : okXc Y6.p W6_0_4 Y6.T C6_0_4 := by decide +kernel
  have h18 : okXc Y6.p W6_3_2 Y6.T C6_3_2 := by decide +kernel
  have h19 : okXc Y6.p W6_6_0 Y6.T C6_6_0 := by decide +kernel
  have h20 : okXc Y6.p W6_6_3 Y6.T C6_6_3 := by decide +kernel
  have h21 : okXc Y6.p W6_9_1 Y6.T C6_9_1 := by decide +kernel
  have h22 : okXc Y6.p W6_9_4 Y6.T C6_9_4 := by decide +kernel
  have h23 : pc Y6.T 6 = 10 := by decide +kernel
  have h24 : okU (UU[6]!) Y6.T := by decide +kernel
  have h25 : ∀ D ∈ Ds2, Y6.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h26 : okN Y7 := by decide +kernel
  have h27 : okT Y7.T := by decide +kernel
  have h28 : ∀ z ∈ HL7, z.x = 2 → okH Y7 Tx2 z := by decide +kernel
  have h29 : okXc Y7.p W7_0_1 Y7.T C7_0_1 := by decide +kernel
  have h30 : okXc Y7.p W7_3_1 Y7.T C7_3_1 := by decide +kernel
  have h31 : okXc Y7.p W7_6_1 Y7.T C7_6_1 := by decide +kernel
  have h32 : okXc Y7.p W7_9_1 Y7.T C7_9_1 := by decide +kernel
  have h33 : pc Y7.T 3 = 10 := by decide +kernel
  have h34 : (∀ L ∈ Ls7, okG Y7.T L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp7, e < 12 ∧ ∃ L ∈ Ls7, gl L e = v := by decide +kernel
  have h35 : ∀ D ∈ Ds1, Y7.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h36 : okF Y8 := by decide +kernel
  have h37 : okD Y8 := by decide +kernel
  have h38 : ∀ z ∈ HL8, z.x = 1 → okH Y8 Tx1 z := by decide +kernel
  have h39 : okXc Y8.p W8_0_0 Y8.T C8_0_0 := by decide +kernel
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39⟩
theorem pcy4_11 : pc Y4.T 11 = 8 := ch2_3.1
theorem bd4_0 : ∀ D ∈ Ds0, Y4.T.length + D.G.bd ≤ 53 := ch2_3.2.1
theorem bd4_3 : ∀ D ∈ Ds3, Y4.T.length + D.G.bd ≤ 53 := ch2_3.2.2.1
theorem y5A : okA Y5 := ch2_3.2.2.2.1
theorem hl5_0 : ∀ z ∈ HL5, z.x = 0 → okH Y5 Tx0 z := ch2_3.2.2.2.2.1
theorem hl5_3 : ∀ z ∈ HL5, z.x = 3 → okH Y5 Tx3 z := ch2_3.2.2.2.2.2.1
theorem xc5_0_2 : okXc Y5.p W5_0_2 Y5.T C5_0_2 := ch2_3.2.2.2.2.2.2.1
theorem xc5_3_2 : okXc Y5.p W5_3_2 Y5.T C5_3_2 := ch2_3.2.2.2.2.2.2.2.1
theorem xc5_6_2 : okXc Y5.p W5_6_2 Y5.T C5_6_2 := ch2_3.2.2.2.2.2.2.2.2.1
theorem xc5_9_2 : okXc Y5.p W5_9_2 Y5.T C5_9_2 := ch2_3.2.2.2.2.2.2.2.2.2.1
theorem pcy5_6 : pc Y5.T 6 = 10 := ch2_3.2.2.2.2.2.2.2.2.2.2.1
theorem uy5 : okU (UU[5]!) Y5.T := ch2_3.2.2.2.2.2.2.2.2.2.2.2.1
theorem bd5_2 : ∀ D ∈ Ds2, Y5.T.length + D.G.bd ≤ 53 := ch2_3.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y6N : okN Y6 := ch2_3.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y6T : okT Y6.T := ch2_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hl6_2 : ∀ z ∈ HL6, z.x = 2 → okH Y6 Tx2 z := ch2_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc6_0_1 : okXc Y6.p W6_0_1 Y6.T C6_0_1 := ch2_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc6_0_4 : okXc Y6.p W6_0_4 Y6.T C6_0_4 := ch2_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc6_3_2 : okXc Y6.p W6_3_2 Y6.T C6_3_2 := ch2_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc6_6_0 : okXc Y6.p W6_6_0 Y6.T C6_6_0 := ch2_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc6_6_3 : okXc Y6.p W6_6_3 Y6.T C6_6_3 := ch2_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc6_9_1 : okXc Y6.p W6_9_1 Y6.T C6_9_1 := ch2_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc6_9_4 : okXc Y6.p W6_9_4 Y6.T C6_9_4 := ch2_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy6_6 : pc Y6.T 6 = 10 := ch2_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem uy6 : okU (UU[6]!) Y6.T := ch2_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bd6_2 : ∀ D ∈ Ds2, Y6.T.length + D.G.bd ≤ 53 := ch2_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y7N : okN Y7 := ch2_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y7T : okT Y7.T := ch2_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hl7_2 : ∀ z ∈ HL7, z.x = 2 → okH Y7 Tx2 z := ch2_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc7_0_1 : okXc Y7.p W7_0_1 Y7.T C7_0_1 := ch2_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc7_3_1 : okXc Y7.p W7_3_1 Y7.T C7_3_1 := ch2_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc7_6_1 : okXc Y7.p W7_6_1 Y7.T C7_6_1 := ch2_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc7_9_1 : okXc Y7.p W7_9_1 Y7.T C7_9_1 := ch2_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy7_3 : pc Y7.T 3 = 10 := ch2_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hrp7 : (∀ L ∈ Ls7, okG Y7.T L) ∧ ∀ v ∈ List.range 12, ∃ e ∈ rp7, e < 12 ∧ ∃ L ∈ Ls7, gl L e = v := ch2_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bd7_1 : ∀ D ∈ Ds1, Y7.T.length + D.G.bd ≤ 53 := ch2_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y8F : okF Y8 := ch2_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y8D : okD Y8 := ch2_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hl8_1 : ∀ z ∈ HL8, z.x = 1 → okH Y8 Tx1 z := ch2_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc8_0_0 : okXc Y8.p W8_0_0 Y8.T C8_0_0 := ch2_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
set_option maxHeartbeats 40000000 in
theorem ch2_4 : (okXc Y8.p W8_3_0 Y8.T C8_3_0) ∧
    (okXc Y8.p W8_6_0 Y8.T C8_6_0) ∧
    (okXc Y8.p W8_9_0 Y8.T C8_9_0) ∧
    (pc Y8.T 0 = 8) ∧
    (pc Y8.T 9 = 8) ∧
    (∀ D ∈ Ds0, Y8.T.length + D.G.bd ≤ 53) ∧
    (∀ D ∈ Ds3, Y8.T.length + D.G.bd ≤ 53) ∧
    (okA Y9) ∧
    (∀ z ∈ HL9, z.x = 0 → okH Y9 Tx0 z) ∧
    (∀ z ∈ HL9, z.x = 3 → okH Y9 Tx3 z) ∧
    (okXc Y9.p W9_3_0 Y9.T C9_3_0) ∧
    (okXc Y9.p W9_6_1 Y9.T C9_6_1) ∧
    (pc Y9.T 0 = 8) ∧
    (pc Y9.T 9 = 8) ∧
    (∀ D ∈ Ds0, Y9.T.length + D.G.bd ≤ 53) ∧
    (∀ D ∈ Ds3, Y9.T.length + D.G.bd ≤ 53) ∧
    (okA Y10) ∧
    (∀ z ∈ HL10, z.x = 0 → okH Y10 Tx0 z) ∧
    (∀ z ∈ HL10, z.x = 3 → okH Y10 Tx3 z) ∧
    (okXc Y10.p W10_0_2 Y10.T C10_0_2) ∧
    (okXc Y10.p W10_1_0 Y10.T C10_1_0) ∧
    (okXc Y10.p W10_1_3 Y10.T C10_1_3) ∧
    (okXc Y10.p W10_2_1 Y10.T C10_2_1) ∧
    (okXc Y10.p W10_2_4 Y10.T C10_2_4) ∧
    (okXc Y10.p W10_3_2 Y10.T C10_3_2) ∧
    (okXc Y10.p W10_4_0 Y10.T C10_4_0) ∧
    (okXc Y10.p W10_4_3 Y10.T C10_4_3) ∧
    (okXc Y10.p W10_5_1 Y10.T C10_5_1) ∧
    (okXc Y10.p W10_5_4 Y10.T C10_5_4) ∧
    (okXc Y10.p W10_6_2 Y10.T C10_6_2) ∧
    (okXc Y10.p W10_7_0 Y10.T C10_7_0) ∧
    (okXc Y10.p W10_7_3 Y10.T C10_7_3) ∧
    (okXc Y10.p W10_8_1 Y10.T C10_8_1) ∧
    (okXc Y10.p W10_8_4 Y10.T C10_8_4) ∧
    (okXc Y10.p W10_9_2 Y10.T C10_9_2) ∧
    (okXc Y10.p W10_10_0 Y10.T C10_10_0) ∧
    (okXc Y10.p W10_10_3 Y10.T C10_10_3) ∧
    (okXc Y10.p W10_11_1 Y10.T C10_11_1) ∧
    (okXc Y10.p W10_11_4 Y10.T C10_11_4) ∧
    (pc Y10.T 2 = 10) := by
  have h0 : okXc Y8.p W8_3_0 Y8.T C8_3_0 := by decide +kernel
  have h1 : okXc Y8.p W8_6_0 Y8.T C8_6_0 := by decide +kernel
  have h2 : okXc Y8.p W8_9_0 Y8.T C8_9_0 := by decide +kernel
  have h3 : pc Y8.T 0 = 8 := by decide +kernel
  have h4 : pc Y8.T 9 = 8 := by decide +kernel
  have h5 : ∀ D ∈ Ds0, Y8.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h6 : ∀ D ∈ Ds3, Y8.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h7 : okA Y9 := by decide +kernel
  have h8 : ∀ z ∈ HL9, z.x = 0 → okH Y9 Tx0 z := by decide +kernel
  have h9 : ∀ z ∈ HL9, z.x = 3 → okH Y9 Tx3 z := by decide +kernel
  have h10 : okXc Y9.p W9_3_0 Y9.T C9_3_0 := by decide +kernel
  have h11 : okXc Y9.p W9_6_1 Y9.T C9_6_1 := by decide +kernel
  have h12 : pc Y9.T 0 = 8 := by decide +kernel
  have h13 : pc Y9.T 9 = 8 := by decide +kernel
  have h14 : ∀ D ∈ Ds0, Y9.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h15 : ∀ D ∈ Ds3, Y9.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h16 : okA Y10 := by decide +kernel
  have h17 : ∀ z ∈ HL10, z.x = 0 → okH Y10 Tx0 z := by decide +kernel
  have h18 : ∀ z ∈ HL10, z.x = 3 → okH Y10 Tx3 z := by decide +kernel
  have h19 : okXc Y10.p W10_0_2 Y10.T C10_0_2 := by decide +kernel
  have h20 : okXc Y10.p W10_1_0 Y10.T C10_1_0 := by decide +kernel
  have h21 : okXc Y10.p W10_1_3 Y10.T C10_1_3 := by decide +kernel
  have h22 : okXc Y10.p W10_2_1 Y10.T C10_2_1 := by decide +kernel
  have h23 : okXc Y10.p W10_2_4 Y10.T C10_2_4 := by decide +kernel
  have h24 : okXc Y10.p W10_3_2 Y10.T C10_3_2 := by decide +kernel
  have h25 : okXc Y10.p W10_4_0 Y10.T C10_4_0 := by decide +kernel
  have h26 : okXc Y10.p W10_4_3 Y10.T C10_4_3 := by decide +kernel
  have h27 : okXc Y10.p W10_5_1 Y10.T C10_5_1 := by decide +kernel
  have h28 : okXc Y10.p W10_5_4 Y10.T C10_5_4 := by decide +kernel
  have h29 : okXc Y10.p W10_6_2 Y10.T C10_6_2 := by decide +kernel
  have h30 : okXc Y10.p W10_7_0 Y10.T C10_7_0 := by decide +kernel
  have h31 : okXc Y10.p W10_7_3 Y10.T C10_7_3 := by decide +kernel
  have h32 : okXc Y10.p W10_8_1 Y10.T C10_8_1 := by decide +kernel
  have h33 : okXc Y10.p W10_8_4 Y10.T C10_8_4 := by decide +kernel
  have h34 : okXc Y10.p W10_9_2 Y10.T C10_9_2 := by decide +kernel
  have h35 : okXc Y10.p W10_10_0 Y10.T C10_10_0 := by decide +kernel
  have h36 : okXc Y10.p W10_10_3 Y10.T C10_10_3 := by decide +kernel
  have h37 : okXc Y10.p W10_11_1 Y10.T C10_11_1 := by decide +kernel
  have h38 : okXc Y10.p W10_11_4 Y10.T C10_11_4 := by decide +kernel
  have h39 : pc Y10.T 2 = 10 := by decide +kernel
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39⟩
theorem xc8_3_0 : okXc Y8.p W8_3_0 Y8.T C8_3_0 := ch2_4.1
theorem xc8_6_0 : okXc Y8.p W8_6_0 Y8.T C8_6_0 := ch2_4.2.1
theorem xc8_9_0 : okXc Y8.p W8_9_0 Y8.T C8_9_0 := ch2_4.2.2.1
theorem pcy8_0 : pc Y8.T 0 = 8 := ch2_4.2.2.2.1
theorem pcy8_9 : pc Y8.T 9 = 8 := ch2_4.2.2.2.2.1
theorem bd8_0 : ∀ D ∈ Ds0, Y8.T.length + D.G.bd ≤ 53 := ch2_4.2.2.2.2.2.1
theorem bd8_3 : ∀ D ∈ Ds3, Y8.T.length + D.G.bd ≤ 53 := ch2_4.2.2.2.2.2.2.1
theorem y9A : okA Y9 := ch2_4.2.2.2.2.2.2.2.1
theorem hl9_0 : ∀ z ∈ HL9, z.x = 0 → okH Y9 Tx0 z := ch2_4.2.2.2.2.2.2.2.2.1
theorem hl9_3 : ∀ z ∈ HL9, z.x = 3 → okH Y9 Tx3 z := ch2_4.2.2.2.2.2.2.2.2.2.1
theorem xc9_3_0 : okXc Y9.p W9_3_0 Y9.T C9_3_0 := ch2_4.2.2.2.2.2.2.2.2.2.2.1
theorem xc9_6_1 : okXc Y9.p W9_6_1 Y9.T C9_6_1 := ch2_4.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy9_0 : pc Y9.T 0 = 8 := ch2_4.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy9_9 : pc Y9.T 9 = 8 := ch2_4.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bd9_0 : ∀ D ∈ Ds0, Y9.T.length + D.G.bd ≤ 53 := ch2_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bd9_3 : ∀ D ∈ Ds3, Y9.T.length + D.G.bd ≤ 53 := ch2_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y10A : okA Y10 := ch2_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hl10_0 : ∀ z ∈ HL10, z.x = 0 → okH Y10 Tx0 z := ch2_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hl10_3 : ∀ z ∈ HL10, z.x = 3 → okH Y10 Tx3 z := ch2_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_0_2 : okXc Y10.p W10_0_2 Y10.T C10_0_2 := ch2_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_1_0 : okXc Y10.p W10_1_0 Y10.T C10_1_0 := ch2_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_1_3 : okXc Y10.p W10_1_3 Y10.T C10_1_3 := ch2_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_2_1 : okXc Y10.p W10_2_1 Y10.T C10_2_1 := ch2_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_2_4 : okXc Y10.p W10_2_4 Y10.T C10_2_4 := ch2_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_3_2 : okXc Y10.p W10_3_2 Y10.T C10_3_2 := ch2_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_4_0 : okXc Y10.p W10_4_0 Y10.T C10_4_0 := ch2_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_4_3 : okXc Y10.p W10_4_3 Y10.T C10_4_3 := ch2_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_5_1 : okXc Y10.p W10_5_1 Y10.T C10_5_1 := ch2_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_5_4 : okXc Y10.p W10_5_4 Y10.T C10_5_4 := ch2_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_6_2 : okXc Y10.p W10_6_2 Y10.T C10_6_2 := ch2_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_7_0 : okXc Y10.p W10_7_0 Y10.T C10_7_0 := ch2_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_7_3 : okXc Y10.p W10_7_3 Y10.T C10_7_3 := ch2_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_8_1 : okXc Y10.p W10_8_1 Y10.T C10_8_1 := ch2_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_8_4 : okXc Y10.p W10_8_4 Y10.T C10_8_4 := ch2_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_9_2 : okXc Y10.p W10_9_2 Y10.T C10_9_2 := ch2_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_10_0 : okXc Y10.p W10_10_0 Y10.T C10_10_0 := ch2_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_10_3 : okXc Y10.p W10_10_3 Y10.T C10_10_3 := ch2_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_11_1 : okXc Y10.p W10_11_1 Y10.T C10_11_1 := ch2_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc10_11_4 : okXc Y10.p W10_11_4 Y10.T C10_11_4 := ch2_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy10_2 : pc Y10.T 2 = 10 := ch2_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
set_option maxHeartbeats 40000000 in
theorem ch2_5 : (pc Y10.T 5 = 10) ∧
    (pc Y10.T 8 = 8) ∧
    (pc Y10.T 11 = 6) ∧
    (∀ D ∈ Ds0, Y10.T.length + D.G.bd ≤ 53) ∧
    (∀ D ∈ Ds3, Y10.T.length + D.G.bd ≤ 53) ∧
    (okA Y11) ∧
    (∀ z ∈ HL11, z.x = 0 → okH Y11 Tx0 z) ∧
    (∀ z ∈ HL11, z.x = 3 → okH Y11 Tx3 z) ∧
    (okXc Y11.p W11_1_0 Y11.T C11_1_0) ∧
    (okXc Y11.p W11_2_1 Y11.T C11_2_1) ∧
    (okXc Y11.p W11_4_0 Y11.T C11_4_0) ∧
    (okXc Y11.p W11_5_1 Y11.T C11_5_1) ∧
    (okXc Y11.p W11_7_0 Y11.T C11_7_0) ∧
    (okXc Y11.p W11_8_1 Y11.T C11_8_1) ∧
    (okXc Y11.p W11_10_0 Y11.T C11_10_0) ∧
    (okXc Y11.p W11_11_1 Y11.T C11_11_1) ∧
    (pc Y11.T 2 = 10) ∧
    (pc Y11.T 5 = 10) ∧
    (pc Y11.T 8 = 8) ∧
    (pc Y11.T 11 = 6) ∧
    (∀ D ∈ Ds0, Y11.T.length + D.G.bd ≤ 53) ∧
    (∀ D ∈ Ds3, Y11.T.length + D.G.bd ≤ 53) ∧
    (okA Y12) ∧
    (∀ z ∈ HL12, z.x = 0 → okH Y12 Tx0 z) ∧
    (∀ z ∈ HL12, z.x = 3 → okH Y12 Tx3 z) ∧
    (okXc Y12.p W12_0_2 Y12.T C12_0_2) ∧
    (okXc Y12.p W12_1_2 Y12.T C12_1_2) ∧
    (okXc Y12.p W12_2_2 Y12.T C12_2_2) ∧
    (okXc Y12.p W12_3_2 Y12.T C12_3_2) ∧
    (okXc Y12.p W12_4_2 Y12.T C12_4_2) ∧
    (okXc Y12.p W12_5_2 Y12.T C12_5_2) ∧
    (okXc Y12.p W12_6_2 Y12.T C12_6_2) ∧
    (okXc Y12.p W12_7_2 Y12.T C12_7_2) ∧
    (okXc Y12.p W12_8_2 Y12.T C12_8_2) ∧
    (okXc Y12.p W12_9_2 Y12.T C12_9_2) ∧
    (okXc Y12.p W12_10_2 Y12.T C12_10_2) ∧
    (okXc Y12.p W12_11_2 Y12.T C12_11_2) ∧
    (pc Y12.T 2 = 10) ∧
    (pc Y12.T 5 = 10) ∧
    (pc Y12.T 8 = 8) := by
  have h0 : pc Y10.T 5 = 10 := by decide +kernel
  have h1 : pc Y10.T 8 = 8 := by decide +kernel
  have h2 : pc Y10.T 11 = 6 := by decide +kernel
  have h3 : ∀ D ∈ Ds0, Y10.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h4 : ∀ D ∈ Ds3, Y10.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h5 : okA Y11 := by decide +kernel
  have h6 : ∀ z ∈ HL11, z.x = 0 → okH Y11 Tx0 z := by decide +kernel
  have h7 : ∀ z ∈ HL11, z.x = 3 → okH Y11 Tx3 z := by decide +kernel
  have h8 : okXc Y11.p W11_1_0 Y11.T C11_1_0 := by decide +kernel
  have h9 : okXc Y11.p W11_2_1 Y11.T C11_2_1 := by decide +kernel
  have h10 : okXc Y11.p W11_4_0 Y11.T C11_4_0 := by decide +kernel
  have h11 : okXc Y11.p W11_5_1 Y11.T C11_5_1 := by decide +kernel
  have h12 : okXc Y11.p W11_7_0 Y11.T C11_7_0 := by decide +kernel
  have h13 : okXc Y11.p W11_8_1 Y11.T C11_8_1 := by decide +kernel
  have h14 : okXc Y11.p W11_10_0 Y11.T C11_10_0 := by decide +kernel
  have h15 : okXc Y11.p W11_11_1 Y11.T C11_11_1 := by decide +kernel
  have h16 : pc Y11.T 2 = 10 := by decide +kernel
  have h17 : pc Y11.T 5 = 10 := by decide +kernel
  have h18 : pc Y11.T 8 = 8 := by decide +kernel
  have h19 : pc Y11.T 11 = 6 := by decide +kernel
  have h20 : ∀ D ∈ Ds0, Y11.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h21 : ∀ D ∈ Ds3, Y11.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h22 : okA Y12 := by decide +kernel
  have h23 : ∀ z ∈ HL12, z.x = 0 → okH Y12 Tx0 z := by decide +kernel
  have h24 : ∀ z ∈ HL12, z.x = 3 → okH Y12 Tx3 z := by decide +kernel
  have h25 : okXc Y12.p W12_0_2 Y12.T C12_0_2 := by decide +kernel
  have h26 : okXc Y12.p W12_1_2 Y12.T C12_1_2 := by decide +kernel
  have h27 : okXc Y12.p W12_2_2 Y12.T C12_2_2 := by decide +kernel
  have h28 : okXc Y12.p W12_3_2 Y12.T C12_3_2 := by decide +kernel
  have h29 : okXc Y12.p W12_4_2 Y12.T C12_4_2 := by decide +kernel
  have h30 : okXc Y12.p W12_5_2 Y12.T C12_5_2 := by decide +kernel
  have h31 : okXc Y12.p W12_6_2 Y12.T C12_6_2 := by decide +kernel
  have h32 : okXc Y12.p W12_7_2 Y12.T C12_7_2 := by decide +kernel
  have h33 : okXc Y12.p W12_8_2 Y12.T C12_8_2 := by decide +kernel
  have h34 : okXc Y12.p W12_9_2 Y12.T C12_9_2 := by decide +kernel
  have h35 : okXc Y12.p W12_10_2 Y12.T C12_10_2 := by decide +kernel
  have h36 : okXc Y12.p W12_11_2 Y12.T C12_11_2 := by decide +kernel
  have h37 : pc Y12.T 2 = 10 := by decide +kernel
  have h38 : pc Y12.T 5 = 10 := by decide +kernel
  have h39 : pc Y12.T 8 = 8 := by decide +kernel
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39⟩
theorem pcy10_5 : pc Y10.T 5 = 10 := ch2_5.1
theorem pcy10_8 : pc Y10.T 8 = 8 := ch2_5.2.1
theorem pcy10_11 : pc Y10.T 11 = 6 := ch2_5.2.2.1
theorem bd10_0 : ∀ D ∈ Ds0, Y10.T.length + D.G.bd ≤ 53 := ch2_5.2.2.2.1
theorem bd10_3 : ∀ D ∈ Ds3, Y10.T.length + D.G.bd ≤ 53 := ch2_5.2.2.2.2.1
theorem y11A : okA Y11 := ch2_5.2.2.2.2.2.1
theorem hl11_0 : ∀ z ∈ HL11, z.x = 0 → okH Y11 Tx0 z := ch2_5.2.2.2.2.2.2.1
theorem hl11_3 : ∀ z ∈ HL11, z.x = 3 → okH Y11 Tx3 z := ch2_5.2.2.2.2.2.2.2.1
theorem xc11_1_0 : okXc Y11.p W11_1_0 Y11.T C11_1_0 := ch2_5.2.2.2.2.2.2.2.2.1
theorem xc11_2_1 : okXc Y11.p W11_2_1 Y11.T C11_2_1 := ch2_5.2.2.2.2.2.2.2.2.2.1
theorem xc11_4_0 : okXc Y11.p W11_4_0 Y11.T C11_4_0 := ch2_5.2.2.2.2.2.2.2.2.2.2.1
theorem xc11_5_1 : okXc Y11.p W11_5_1 Y11.T C11_5_1 := ch2_5.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc11_7_0 : okXc Y11.p W11_7_0 Y11.T C11_7_0 := ch2_5.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc11_8_1 : okXc Y11.p W11_8_1 Y11.T C11_8_1 := ch2_5.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc11_10_0 : okXc Y11.p W11_10_0 Y11.T C11_10_0 := ch2_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc11_11_1 : okXc Y11.p W11_11_1 Y11.T C11_11_1 := ch2_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy11_2 : pc Y11.T 2 = 10 := ch2_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy11_5 : pc Y11.T 5 = 10 := ch2_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy11_8 : pc Y11.T 8 = 8 := ch2_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy11_11 : pc Y11.T 11 = 6 := ch2_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bd11_0 : ∀ D ∈ Ds0, Y11.T.length + D.G.bd ≤ 53 := ch2_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bd11_3 : ∀ D ∈ Ds3, Y11.T.length + D.G.bd ≤ 53 := ch2_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y12A : okA Y12 := ch2_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hl12_0 : ∀ z ∈ HL12, z.x = 0 → okH Y12 Tx0 z := ch2_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hl12_3 : ∀ z ∈ HL12, z.x = 3 → okH Y12 Tx3 z := ch2_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc12_0_2 : okXc Y12.p W12_0_2 Y12.T C12_0_2 := ch2_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc12_1_2 : okXc Y12.p W12_1_2 Y12.T C12_1_2 := ch2_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc12_2_2 : okXc Y12.p W12_2_2 Y12.T C12_2_2 := ch2_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc12_3_2 : okXc Y12.p W12_3_2 Y12.T C12_3_2 := ch2_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc12_4_2 : okXc Y12.p W12_4_2 Y12.T C12_4_2 := ch2_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc12_5_2 : okXc Y12.p W12_5_2 Y12.T C12_5_2 := ch2_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc12_6_2 : okXc Y12.p W12_6_2 Y12.T C12_6_2 := ch2_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc12_7_2 : okXc Y12.p W12_7_2 Y12.T C12_7_2 := ch2_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc12_8_2 : okXc Y12.p W12_8_2 Y12.T C12_8_2 := ch2_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc12_9_2 : okXc Y12.p W12_9_2 Y12.T C12_9_2 := ch2_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc12_10_2 : okXc Y12.p W12_10_2 Y12.T C12_10_2 := ch2_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc12_11_2 : okXc Y12.p W12_11_2 Y12.T C12_11_2 := ch2_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy12_2 : pc Y12.T 2 = 10 := ch2_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy12_5 : pc Y12.T 5 = 10 := ch2_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy12_8 : pc Y12.T 8 = 8 := ch2_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
set_option maxHeartbeats 40000000 in
theorem ch2_6 : (pc Y12.T 11 = 6) ∧
    (∀ D ∈ Ds0, Y12.T.length + D.G.bd ≤ 53) ∧
    (∀ D ∈ Ds3, Y12.T.length + D.G.bd ≤ 53) ∧
    (okA Y13) ∧
    (∀ z ∈ HL13, z.x = 0 → okH Y13 Tx0 z) ∧
    (∀ z ∈ HL13, z.x = 3 → okH Y13 Tx3 z) ∧
    (okXc Y13.p W13_1_0 Y13.T C13_1_0) ∧
    (okXc Y13.p W13_2_1 Y13.T C13_2_1) ∧
    (okXc Y13.p W13_4_0 Y13.T C13_4_0) ∧
    (okXc Y13.p W13_5_1 Y13.T C13_5_1) ∧
    (okXc Y13.p W13_7_0 Y13.T C13_7_0) ∧
    (okXc Y13.p W13_8_1 Y13.T C13_8_1) ∧
    (okXc Y13.p W13_10_0 Y13.T C13_10_0) ∧
    (okXc Y13.p W13_11_1 Y13.T C13_11_1) ∧
    (pc Y13.T 2 = 10) ∧
    (pc Y13.T 5 = 10) ∧
    (pc Y13.T 8 = 10) ∧
    (pc Y13.T 11 = 6) ∧
    (∀ D ∈ Ds0, Y13.T.length + D.G.bd ≤ 53) ∧
    (∀ D ∈ Ds3, Y13.T.length + D.G.bd ≤ 53) ∧
    (okA Y14) ∧
    (∀ z ∈ HL14, z.x = 0 → okH Y14 Tx0 z) ∧
    (∀ z ∈ HL14, z.x = 3 → okH Y14 Tx3 z) ∧
    (okXc Y14.p W14_1_0 Y14.T C14_1_0) ∧
    (okXc Y14.p W14_3_1 Y14.T C14_3_1) ∧
    (pc Y14.T 0 = 8) ∧
    (pc Y14.T 10 = 6) ∧
    (∀ D ∈ Ds0, Y14.T.length + D.G.bd ≤ 53) ∧
    (∀ D ∈ Ds3, Y14.T.length + D.G.bd ≤ 53) ∧
    (okA Y15) ∧
    (∀ z ∈ HL15, z.x = 0 → okH Y15 Tx0 z) ∧
    (∀ z ∈ HL15, z.x = 3 → okH Y15 Tx3 z) ∧
    (okXc Y15.p W15_1_0 Y15.T C15_1_0) ∧
    (okXc Y15.p W15_2_1 Y15.T C15_2_1) ∧
    (okXc Y15.p W15_4_0 Y15.T C15_4_0) ∧
    (okXc Y15.p W15_5_1 Y15.T C15_5_1) ∧
    (okXc Y15.p W15_7_0 Y15.T C15_7_0) ∧
    (okXc Y15.p W15_8_1 Y15.T C15_8_1) ∧
    (okXc Y15.p W15_10_0 Y15.T C15_10_0) ∧
    (okXc Y15.p W15_11_1 Y15.T C15_11_1) := by
  have h0 : pc Y12.T 11 = 6 := by decide +kernel
  have h1 : ∀ D ∈ Ds0, Y12.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h2 : ∀ D ∈ Ds3, Y12.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h3 : okA Y13 := by decide +kernel
  have h4 : ∀ z ∈ HL13, z.x = 0 → okH Y13 Tx0 z := by decide +kernel
  have h5 : ∀ z ∈ HL13, z.x = 3 → okH Y13 Tx3 z := by decide +kernel
  have h6 : okXc Y13.p W13_1_0 Y13.T C13_1_0 := by decide +kernel
  have h7 : okXc Y13.p W13_2_1 Y13.T C13_2_1 := by decide +kernel
  have h8 : okXc Y13.p W13_4_0 Y13.T C13_4_0 := by decide +kernel
  have h9 : okXc Y13.p W13_5_1 Y13.T C13_5_1 := by decide +kernel
  have h10 : okXc Y13.p W13_7_0 Y13.T C13_7_0 := by decide +kernel
  have h11 : okXc Y13.p W13_8_1 Y13.T C13_8_1 := by decide +kernel
  have h12 : okXc Y13.p W13_10_0 Y13.T C13_10_0 := by decide +kernel
  have h13 : okXc Y13.p W13_11_1 Y13.T C13_11_1 := by decide +kernel
  have h14 : pc Y13.T 2 = 10 := by decide +kernel
  have h15 : pc Y13.T 5 = 10 := by decide +kernel
  have h16 : pc Y13.T 8 = 10 := by decide +kernel
  have h17 : pc Y13.T 11 = 6 := by decide +kernel
  have h18 : ∀ D ∈ Ds0, Y13.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h19 : ∀ D ∈ Ds3, Y13.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h20 : okA Y14 := by decide +kernel
  have h21 : ∀ z ∈ HL14, z.x = 0 → okH Y14 Tx0 z := by decide +kernel
  have h22 : ∀ z ∈ HL14, z.x = 3 → okH Y14 Tx3 z := by decide +kernel
  have h23 : okXc Y14.p W14_1_0 Y14.T C14_1_0 := by decide +kernel
  have h24 : okXc Y14.p W14_3_1 Y14.T C14_3_1 := by decide +kernel
  have h25 : pc Y14.T 0 = 8 := by decide +kernel
  have h26 : pc Y14.T 10 = 6 := by decide +kernel
  have h27 : ∀ D ∈ Ds0, Y14.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h28 : ∀ D ∈ Ds3, Y14.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h29 : okA Y15 := by decide +kernel
  have h30 : ∀ z ∈ HL15, z.x = 0 → okH Y15 Tx0 z := by decide +kernel
  have h31 : ∀ z ∈ HL15, z.x = 3 → okH Y15 Tx3 z := by decide +kernel
  have h32 : okXc Y15.p W15_1_0 Y15.T C15_1_0 := by decide +kernel
  have h33 : okXc Y15.p W15_2_1 Y15.T C15_2_1 := by decide +kernel
  have h34 : okXc Y15.p W15_4_0 Y15.T C15_4_0 := by decide +kernel
  have h35 : okXc Y15.p W15_5_1 Y15.T C15_5_1 := by decide +kernel
  have h36 : okXc Y15.p W15_7_0 Y15.T C15_7_0 := by decide +kernel
  have h37 : okXc Y15.p W15_8_1 Y15.T C15_8_1 := by decide +kernel
  have h38 : okXc Y15.p W15_10_0 Y15.T C15_10_0 := by decide +kernel
  have h39 : okXc Y15.p W15_11_1 Y15.T C15_11_1 := by decide +kernel
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39⟩
theorem pcy12_11 : pc Y12.T 11 = 6 := ch2_6.1
theorem bd12_0 : ∀ D ∈ Ds0, Y12.T.length + D.G.bd ≤ 53 := ch2_6.2.1
theorem bd12_3 : ∀ D ∈ Ds3, Y12.T.length + D.G.bd ≤ 53 := ch2_6.2.2.1
theorem y13A : okA Y13 := ch2_6.2.2.2.1
theorem hl13_0 : ∀ z ∈ HL13, z.x = 0 → okH Y13 Tx0 z := ch2_6.2.2.2.2.1
theorem hl13_3 : ∀ z ∈ HL13, z.x = 3 → okH Y13 Tx3 z := ch2_6.2.2.2.2.2.1
theorem xc13_1_0 : okXc Y13.p W13_1_0 Y13.T C13_1_0 := ch2_6.2.2.2.2.2.2.1
theorem xc13_2_1 : okXc Y13.p W13_2_1 Y13.T C13_2_1 := ch2_6.2.2.2.2.2.2.2.1
theorem xc13_4_0 : okXc Y13.p W13_4_0 Y13.T C13_4_0 := ch2_6.2.2.2.2.2.2.2.2.1
theorem xc13_5_1 : okXc Y13.p W13_5_1 Y13.T C13_5_1 := ch2_6.2.2.2.2.2.2.2.2.2.1
theorem xc13_7_0 : okXc Y13.p W13_7_0 Y13.T C13_7_0 := ch2_6.2.2.2.2.2.2.2.2.2.2.1
theorem xc13_8_1 : okXc Y13.p W13_8_1 Y13.T C13_8_1 := ch2_6.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc13_10_0 : okXc Y13.p W13_10_0 Y13.T C13_10_0 := ch2_6.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc13_11_1 : okXc Y13.p W13_11_1 Y13.T C13_11_1 := ch2_6.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy13_2 : pc Y13.T 2 = 10 := ch2_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy13_5 : pc Y13.T 5 = 10 := ch2_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy13_8 : pc Y13.T 8 = 10 := ch2_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy13_11 : pc Y13.T 11 = 6 := ch2_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bd13_0 : ∀ D ∈ Ds0, Y13.T.length + D.G.bd ≤ 53 := ch2_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bd13_3 : ∀ D ∈ Ds3, Y13.T.length + D.G.bd ≤ 53 := ch2_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y14A : okA Y14 := ch2_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hl14_0 : ∀ z ∈ HL14, z.x = 0 → okH Y14 Tx0 z := ch2_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hl14_3 : ∀ z ∈ HL14, z.x = 3 → okH Y14 Tx3 z := ch2_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc14_1_0 : okXc Y14.p W14_1_0 Y14.T C14_1_0 := ch2_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc14_3_1 : okXc Y14.p W14_3_1 Y14.T C14_3_1 := ch2_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy14_0 : pc Y14.T 0 = 8 := ch2_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy14_10 : pc Y14.T 10 = 6 := ch2_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bd14_0 : ∀ D ∈ Ds0, Y14.T.length + D.G.bd ≤ 53 := ch2_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bd14_3 : ∀ D ∈ Ds3, Y14.T.length + D.G.bd ≤ 53 := ch2_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem y15A : okA Y15 := ch2_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hl15_0 : ∀ z ∈ HL15, z.x = 0 → okH Y15 Tx0 z := ch2_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem hl15_3 : ∀ z ∈ HL15, z.x = 3 → okH Y15 Tx3 z := ch2_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc15_1_0 : okXc Y15.p W15_1_0 Y15.T C15_1_0 := ch2_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc15_2_1 : okXc Y15.p W15_2_1 Y15.T C15_2_1 := ch2_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc15_4_0 : okXc Y15.p W15_4_0 Y15.T C15_4_0 := ch2_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc15_5_1 : okXc Y15.p W15_5_1 Y15.T C15_5_1 := ch2_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc15_7_0 : okXc Y15.p W15_7_0 Y15.T C15_7_0 := ch2_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc15_8_1 : okXc Y15.p W15_8_1 Y15.T C15_8_1 := ch2_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc15_10_0 : okXc Y15.p W15_10_0 Y15.T C15_10_0 := ch2_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc15_11_1 : okXc Y15.p W15_11_1 Y15.T C15_11_1 := ch2_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
set_option maxHeartbeats 40000000 in
theorem ch2_7 : (pc Y15.T 2 = 10) ∧
    (pc Y15.T 5 = 10) ∧
    (pc Y15.T 8 = 10) ∧
    (pc Y15.T 11 = 4) ∧
    (∀ D ∈ Ds0, Y15.T.length + D.G.bd ≤ 53) ∧
    (∀ D ∈ Ds3, Y15.T.length + D.G.bd ≤ 53) ∧
    (okA Y16) ∧
    (∀ z ∈ HL16, z.x = 0 → okH Y16 Tx0 z) ∧
    (∀ z ∈ HL16, z.x = 3 → okH Y16 Tx3 z) ∧
    (okXc Y16.p W16_2_0 Y16.T C16_2_0) ∧
    (okXc Y16.p W16_3_1 Y16.T C16_3_1) ∧
    (okXc Y16.p W16_7_0 Y16.T C16_7_0) ∧
    (okXc Y16.p W16_9_1 Y16.T C16_9_1) ∧
    (pc Y16.T 0 = 10) ∧
    (pc Y16.T 6 = 10) ∧
    (pc Y16.T 11 = 8) ∧
    (∀ D ∈ Ds0, Y16.T.length + D.G.bd ≤ 53) ∧
    (∀ D ∈ Ds3, Y16.T.length + D.G.bd ≤ 53) := by
  have h0 : pc Y15.T 2 = 10 := by decide +kernel
  have h1 : pc Y15.T 5 = 10 := by decide +kernel
  have h2 : pc Y15.T 8 = 10 := by decide +kernel
  have h3 : pc Y15.T 11 = 4 := by decide +kernel
  have h4 : ∀ D ∈ Ds0, Y15.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h5 : ∀ D ∈ Ds3, Y15.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h6 : okA Y16 := by decide +kernel
  have h7 : ∀ z ∈ HL16, z.x = 0 → okH Y16 Tx0 z := by decide +kernel
  have h8 : ∀ z ∈ HL16, z.x = 3 → okH Y16 Tx3 z := by decide +kernel
  have h9 : okXc Y16.p W16_2_0 Y16.T C16_2_0 := by decide +kernel
  have h10 : okXc Y16.p W16_3_1 Y16.T C16_3_1 := by decide +kernel
  have h11 : okXc Y16.p W16_7_0 Y16.T C16_7_0 := by decide +kernel
  have h12 : okXc Y16.p W16_9_1 Y16.T C16_9_1 := by decide +kernel
  have h13 : pc Y16.T 0 = 10 := by decide +kernel
  have h14 : pc Y16.T 6 = 10 := by decide +kernel
  have h15 : pc Y16.T 11 = 8 := by decide +kernel
  have h16 : ∀ D ∈ Ds0, Y16.T.length + D.G.bd ≤ 53 := by decide +kernel
  have h17 : ∀ D ∈ Ds3, Y16.T.length + D.G.bd ≤ 53 := by decide +kernel
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
theorem pcy15_2 : pc Y15.T 2 = 10 := ch2_7.1
theorem pcy15_5 : pc Y15.T 5 = 10 := ch2_7.2.1
theorem pcy15_8 : pc Y15.T 8 = 10 := ch2_7.2.2.1
theorem pcy15_11 : pc Y15.T 11 = 4 := ch2_7.2.2.2.1
theorem bd15_0 : ∀ D ∈ Ds0, Y15.T.length + D.G.bd ≤ 53 := ch2_7.2.2.2.2.1
theorem bd15_3 : ∀ D ∈ Ds3, Y15.T.length + D.G.bd ≤ 53 := ch2_7.2.2.2.2.2.1
theorem y16A : okA Y16 := ch2_7.2.2.2.2.2.2.1
theorem hl16_0 : ∀ z ∈ HL16, z.x = 0 → okH Y16 Tx0 z := ch2_7.2.2.2.2.2.2.2.1
theorem hl16_3 : ∀ z ∈ HL16, z.x = 3 → okH Y16 Tx3 z := ch2_7.2.2.2.2.2.2.2.2.1
theorem xc16_2_0 : okXc Y16.p W16_2_0 Y16.T C16_2_0 := ch2_7.2.2.2.2.2.2.2.2.2.1
theorem xc16_3_1 : okXc Y16.p W16_3_1 Y16.T C16_3_1 := ch2_7.2.2.2.2.2.2.2.2.2.2.1
theorem xc16_7_0 : okXc Y16.p W16_7_0 Y16.T C16_7_0 := ch2_7.2.2.2.2.2.2.2.2.2.2.2.1
theorem xc16_9_1 : okXc Y16.p W16_9_1 Y16.T C16_9_1 := ch2_7.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy16_0 : pc Y16.T 0 = 10 := ch2_7.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy16_6 : pc Y16.T 6 = 10 := ch2_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pcy16_11 : pc Y16.T 11 = 8 := ch2_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bd16_0 : ∀ D ∈ Ds0, Y16.T.length + D.G.bd ≤ 53 := ch2_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem bd16_3 : ∀ D ∈ Ds3, Y16.T.length + D.G.bd ≤ 53 := ch2_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
theorem run4_0 : ∀ w ∈ Y4.sols, ∃ C : XC, C.e = 0 ∧ okXc Y4.p w.2 Y4.T C ∧ big Y4 w.2 C Gs4_0 (hardB HL4 0) = true := by
  have h : Y4.sols.map Prod.snd = [W4_0_0, W4_0_1, W4_0_2] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h
  · rw [h]; exact ⟨C4_0_0, rfl, xc4_0_0, bg4_0_0⟩
  · rw [h]; exact ⟨C4_0_1, rfl, xc4_0_1, bg4_0_1⟩
  · rw [h]; exact ⟨C4_0_2, rfl, xc4_0_2, bg4_0_2⟩
theorem run4_1 : ∀ w ∈ Y4.sols, ∃ C : XC, C.e = 1 ∧ okXc Y4.p w.2 Y4.T C ∧ big Y4 w.2 C Gs4_1 (hardB HL4 1) = true := by
  have h : Y4.sols.map Prod.snd = [W4_1_0, W4_1_1, W4_1_2] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h
  · rw [h]; exact ⟨C4_1_0, rfl, xc4_1_0, bg4_1_0⟩
  · rw [h]; exact ⟨C4_1_1, rfl, xc4_1_1, bg4_1_1⟩
  · rw [h]; exact ⟨C4_1_2, rfl, xc4_1_2, bg4_1_2⟩
theorem run4_2 : ∀ w ∈ Y4.sols, ∃ C : XC, C.e = 2 ∧ okXc Y4.p w.2 Y4.T C ∧ big Y4 w.2 C Gs4_2 (hardB HL4 2) = true := by
  have h : Y4.sols.map Prod.snd = [W4_2_0, W4_2_1, W4_2_2] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h
  · rw [h]; exact ⟨C4_2_0, rfl, xc4_2_0, bg4_2_0⟩
  · rw [h]; exact ⟨C4_2_1, rfl, xc4_2_1, bg4_2_1⟩
  · rw [h]; exact ⟨C4_2_2, rfl, xc4_2_2, bg4_2_2⟩
theorem run4_3 : ∀ w ∈ Y4.sols, ∃ C : XC, C.e = 3 ∧ okXc Y4.p w.2 Y4.T C ∧ big Y4 w.2 C Gs4_3 (hardB HL4 3) = true := by
  have h : Y4.sols.map Prod.snd = [W4_3_0, W4_3_1, W4_3_2] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h
  · rw [h]; exact ⟨C4_3_0, rfl, xc4_3_0, bg4_3_0⟩
  · rw [h]; exact ⟨C4_3_1, rfl, xc4_3_1, bg4_3_1⟩
  · rw [h]; exact ⟨C4_3_2, rfl, xc4_3_2, bg4_3_2⟩
theorem run4_4 : ∀ w ∈ Y4.sols, ∃ C : XC, C.e = 4 ∧ okXc Y4.p w.2 Y4.T C ∧ big Y4 w.2 C Gs4_4 (hardB HL4 4) = true := by
  have h : Y4.sols.map Prod.snd = [W4_4_0, W4_4_1, W4_4_2] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h
  · rw [h]; exact ⟨C4_4_0, rfl, xc4_4_0, bg4_4_0⟩
  · rw [h]; exact ⟨C4_4_1, rfl, xc4_4_1, bg4_4_1⟩
  · rw [h]; exact ⟨C4_4_2, rfl, xc4_4_2, bg4_4_2⟩
theorem run4_5 : ∀ w ∈ Y4.sols, ∃ C : XC, C.e = 5 ∧ okXc Y4.p w.2 Y4.T C ∧ big Y4 w.2 C Gs4_5 (hardB HL4 5) = true := by
  have h : Y4.sols.map Prod.snd = [W4_5_0, W4_5_1, W4_5_2] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h
  · rw [h]; exact ⟨C4_5_0, rfl, xc4_5_0, bg4_5_0⟩
  · rw [h]; exact ⟨C4_5_1, rfl, xc4_5_1, bg4_5_1⟩
  · rw [h]; exact ⟨C4_5_2, rfl, xc4_5_2, bg4_5_2⟩
theorem run4_6 : ∀ w ∈ Y4.sols, ∃ C : XC, C.e = 6 ∧ okXc Y4.p w.2 Y4.T C ∧ big Y4 w.2 C Gs4_6 (hardB HL4 6) = true := by
  have h : Y4.sols.map Prod.snd = [W4_6_0, W4_6_1, W4_6_2] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h
  · rw [h]; exact ⟨C4_6_0, rfl, xc4_6_0, bg4_6_0⟩
  · rw [h]; exact ⟨C4_6_1, rfl, xc4_6_1, bg4_6_1⟩
  · rw [h]; exact ⟨C4_6_2, rfl, xc4_6_2, bg4_6_2⟩
theorem run4_7 : ∀ w ∈ Y4.sols, ∃ C : XC, C.e = 7 ∧ okXc Y4.p w.2 Y4.T C ∧ big Y4 w.2 C Gs4_7 (hardB HL4 7) = true := by
  have h : Y4.sols.map Prod.snd = [W4_7_0, W4_7_1, W4_7_2] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h
  · rw [h]; exact ⟨C4_7_0, rfl, xc4_7_0, bg4_7_0⟩
  · rw [h]; exact ⟨C4_7_1, rfl, xc4_7_1, bg4_7_1⟩
  · rw [h]; exact ⟨C4_7_2, rfl, xc4_7_2, bg4_7_2⟩
theorem run4_8 : ∀ w ∈ Y4.sols, ∃ C : XC, C.e = 8 ∧ okXc Y4.p w.2 Y4.T C ∧ big Y4 w.2 C Gs4_8 (hardB HL4 8) = true := by
  have h : Y4.sols.map Prod.snd = [W4_8_0, W4_8_1, W4_8_2] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h
  · rw [h]; exact ⟨C4_8_0, rfl, xc4_8_0, bg4_8_0⟩
  · rw [h]; exact ⟨C4_8_1, rfl, xc4_8_1, bg4_8_1⟩
  · rw [h]; exact ⟨C4_8_2, rfl, xc4_8_2, bg4_8_2⟩
theorem run4_9 : ∀ w ∈ Y4.sols, ∃ C : XC, C.e = 9 ∧ okXc Y4.p w.2 Y4.T C ∧ big Y4 w.2 C Gs4_9 (hardB HL4 9) = true := by
  have h : Y4.sols.map Prod.snd = [W4_9_0, W4_9_1, W4_9_2] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h
  · rw [h]; exact ⟨C4_9_0, rfl, xc4_9_0, bg4_9_0⟩
  · rw [h]; exact ⟨C4_9_1, rfl, xc4_9_1, bg4_9_1⟩
  · rw [h]; exact ⟨C4_9_2, rfl, xc4_9_2, bg4_9_2⟩
theorem run4_10 : ∀ w ∈ Y4.sols, ∃ C : XC, C.e = 10 ∧ okXc Y4.p w.2 Y4.T C ∧ big Y4 w.2 C Gs4_10 (hardB HL4 10) = true := by
  have h : Y4.sols.map Prod.snd = [W4_10_0, W4_10_1, W4_10_2] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h
  · rw [h]; exact ⟨C4_10_0, rfl, xc4_10_0, bg4_10_0⟩
  · rw [h]; exact ⟨C4_10_1, rfl, xc4_10_1, bg4_10_1⟩
  · rw [h]; exact ⟨C4_10_2, rfl, xc4_10_2, bg4_10_2⟩
theorem run4_11 : ∀ w ∈ Y4.sols, ∃ C : XC, C.e = 11 ∧ okXc Y4.p w.2 Y4.T C ∧ big Y4 w.2 C Gs4_11 (hardB HL4 11) = true := by
  have h : Y4.sols.map Prod.snd = [W4_11_0, W4_11_1, W4_11_2] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h
  · rw [h]; exact ⟨C4_11_0, rfl, xc4_11_0, bg4_11_0⟩
  · rw [h]; exact ⟨C4_11_1, rfl, xc4_11_1, bg4_11_1⟩
  · rw [h]; exact ⟨C4_11_2, rfl, xc4_11_2, bg4_11_2⟩
theorem gs4_0_0 : ∀ D ∈ Ds0, D.G ∈ Gs4_0 ∨ pc Tx0 D.G.j ≠ pc Y4.T 0 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D0, Gs4_0, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy4_0) (by decide))
  · exact Or.inl (by simp only [D2, Gs4_0, List.mem_cons, true_or, or_true])
theorem gs4_0_1 : ∀ D ∈ Ds1, D.G ∈ Gs4_0 ∨ pc Tx1 D.G.j ≠ pc Y4.T 0 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy4_0) (by decide))
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy4_0) (by decide))
theorem gs4_0_2 : ∀ D ∈ Ds2, D.G ∈ Gs4_0 ∨ pc Tx2 D.G.j ≠ pc Y4.T 0 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy4_0) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy4_0) (by decide))
  · exact Or.inl (by simp only [D7, Gs4_0, List.mem_cons, true_or, or_true])
theorem gs4_0_3 : ∀ D ∈ Ds3, D.G ∈ Gs4_0 ∨ pc Tx3 D.G.j ≠ pc Y4.T 0 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy4_0) (by decide))
  · exact Or.inl (by simp only [D9, Gs4_0, List.mem_cons, true_or, or_true])
theorem gs4_1_0 : ∀ D ∈ Ds0, D.G ∈ Gs4_1 ∨ pc Tx0 D.G.j ≠ pc Y4.T 1 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy4_1) (by decide))
  · exact Or.inl (by simp only [D1, Gs4_1, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy4_1) (by decide))
theorem gs4_1_1 : ∀ D ∈ Ds1, D.G ∈ Gs4_1 ∨ pc Tx1 D.G.j ≠ pc Y4.T 1 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs4_1, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy4_1) (by decide))
theorem gs4_1_2 : ∀ D ∈ Ds2, D.G ∈ Gs4_1 ∨ pc Tx2 D.G.j ≠ pc Y4.T 1 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs4_1, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs4_1, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy4_1) (by decide))
theorem gs4_1_3 : ∀ D ∈ Ds3, D.G ∈ Gs4_1 ∨ pc Tx3 D.G.j ≠ pc Y4.T 1 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs4_1, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy4_1) (by decide))
theorem gs4_2_0 : ∀ D ∈ Ds0, D.G ∈ Gs4_2 ∨ pc Tx0 D.G.j ≠ pc Y4.T 2 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D0, Gs4_2, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy4_2) (by decide))
  · exact Or.inl (by simp only [D2, Gs4_2, List.mem_cons, true_or, or_true])
theorem gs4_2_1 : ∀ D ∈ Ds1, D.G ∈ Gs4_2 ∨ pc Tx1 D.G.j ≠ pc Y4.T 2 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy4_2) (by decide))
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy4_2) (by decide))
theorem gs4_2_2 : ∀ D ∈ Ds2, D.G ∈ Gs4_2 ∨ pc Tx2 D.G.j ≠ pc Y4.T 2 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy4_2) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy4_2) (by decide))
  · exact Or.inl (by simp only [D7, Gs4_2, List.mem_cons, true_or, or_true])
theorem gs4_2_3 : ∀ D ∈ Ds3, D.G ∈ Gs4_2 ∨ pc Tx3 D.G.j ≠ pc Y4.T 2 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy4_2) (by decide))
  · exact Or.inl (by simp only [D9, Gs4_2, List.mem_cons, true_or, or_true])
theorem gs4_3_0 : ∀ D ∈ Ds0, D.G ∈ Gs4_3 ∨ pc Tx0 D.G.j ≠ pc Y4.T 3 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy4_3) (by decide))
  · exact Or.inl (by simp only [D1, Gs4_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy4_3) (by decide))
theorem gs4_3_1 : ∀ D ∈ Ds1, D.G ∈ Gs4_3 ∨ pc Tx1 D.G.j ≠ pc Y4.T 3 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs4_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy4_3) (by decide))
theorem gs4_3_2 : ∀ D ∈ Ds2, D.G ∈ Gs4_3 ∨ pc Tx2 D.G.j ≠ pc Y4.T 3 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs4_3, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs4_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy4_3) (by decide))
theorem gs4_3_3 : ∀ D ∈ Ds3, D.G ∈ Gs4_3 ∨ pc Tx3 D.G.j ≠ pc Y4.T 3 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs4_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy4_3) (by decide))
theorem gs4_4_0 : ∀ D ∈ Ds0, D.G ∈ Gs4_4 ∨ pc Tx0 D.G.j ≠ pc Y4.T 4 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy4_4) (by decide))
  · exact Or.inl (by simp only [D1, Gs4_4, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy4_4) (by decide))
theorem gs4_4_1 : ∀ D ∈ Ds1, D.G ∈ Gs4_4 ∨ pc Tx1 D.G.j ≠ pc Y4.T 4 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs4_4, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy4_4) (by decide))
theorem gs4_4_2 : ∀ D ∈ Ds2, D.G ∈ Gs4_4 ∨ pc Tx2 D.G.j ≠ pc Y4.T 4 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs4_4, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs4_4, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy4_4) (by decide))
theorem gs4_4_3 : ∀ D ∈ Ds3, D.G ∈ Gs4_4 ∨ pc Tx3 D.G.j ≠ pc Y4.T 4 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs4_4, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy4_4) (by decide))
theorem gs4_5_0 : ∀ D ∈ Ds0, D.G ∈ Gs4_5 ∨ pc Tx0 D.G.j ≠ pc Y4.T 5 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy4_5) (by decide))
  · exact Or.inl (by simp only [D1, Gs4_5, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy4_5) (by decide))
theorem gs4_5_1 : ∀ D ∈ Ds1, D.G ∈ Gs4_5 ∨ pc Tx1 D.G.j ≠ pc Y4.T 5 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs4_5, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy4_5) (by decide))
theorem gs4_5_2 : ∀ D ∈ Ds2, D.G ∈ Gs4_5 ∨ pc Tx2 D.G.j ≠ pc Y4.T 5 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs4_5, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs4_5, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy4_5) (by decide))
theorem gs4_5_3 : ∀ D ∈ Ds3, D.G ∈ Gs4_5 ∨ pc Tx3 D.G.j ≠ pc Y4.T 5 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs4_5, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy4_5) (by decide))
theorem gs4_6_0 : ∀ D ∈ Ds0, D.G ∈ Gs4_6 ∨ pc Tx0 D.G.j ≠ pc Y4.T 6 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy4_6) (by decide))
  · exact Or.inl (by simp only [D1, Gs4_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy4_6) (by decide))
theorem gs4_6_1 : ∀ D ∈ Ds1, D.G ∈ Gs4_6 ∨ pc Tx1 D.G.j ≠ pc Y4.T 6 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs4_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy4_6) (by decide))
theorem gs4_6_2 : ∀ D ∈ Ds2, D.G ∈ Gs4_6 ∨ pc Tx2 D.G.j ≠ pc Y4.T 6 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs4_6, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs4_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy4_6) (by decide))
theorem gs4_6_3 : ∀ D ∈ Ds3, D.G ∈ Gs4_6 ∨ pc Tx3 D.G.j ≠ pc Y4.T 6 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs4_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy4_6) (by decide))
theorem gs4_7_0 : ∀ D ∈ Ds0, D.G ∈ Gs4_7 ∨ pc Tx0 D.G.j ≠ pc Y4.T 7 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy4_7) (by decide))
  · exact Or.inl (by simp only [D1, Gs4_7, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy4_7) (by decide))
theorem gs4_7_1 : ∀ D ∈ Ds1, D.G ∈ Gs4_7 ∨ pc Tx1 D.G.j ≠ pc Y4.T 7 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs4_7, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy4_7) (by decide))
theorem gs4_7_2 : ∀ D ∈ Ds2, D.G ∈ Gs4_7 ∨ pc Tx2 D.G.j ≠ pc Y4.T 7 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs4_7, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs4_7, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy4_7) (by decide))
theorem gs4_7_3 : ∀ D ∈ Ds3, D.G ∈ Gs4_7 ∨ pc Tx3 D.G.j ≠ pc Y4.T 7 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs4_7, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy4_7) (by decide))
theorem gs4_8_0 : ∀ D ∈ Ds0, D.G ∈ Gs4_8 ∨ pc Tx0 D.G.j ≠ pc Y4.T 8 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D0, Gs4_8, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy4_8) (by decide))
  · exact Or.inl (by simp only [D2, Gs4_8, List.mem_cons, true_or, or_true])
theorem gs4_8_1 : ∀ D ∈ Ds1, D.G ∈ Gs4_8 ∨ pc Tx1 D.G.j ≠ pc Y4.T 8 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy4_8) (by decide))
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy4_8) (by decide))
theorem gs4_8_2 : ∀ D ∈ Ds2, D.G ∈ Gs4_8 ∨ pc Tx2 D.G.j ≠ pc Y4.T 8 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy4_8) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy4_8) (by decide))
  · exact Or.inl (by simp only [D7, Gs4_8, List.mem_cons, true_or, or_true])
theorem gs4_8_3 : ∀ D ∈ Ds3, D.G ∈ Gs4_8 ∨ pc Tx3 D.G.j ≠ pc Y4.T 8 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy4_8) (by decide))
  · exact Or.inl (by simp only [D9, Gs4_8, List.mem_cons, true_or, or_true])
theorem gs4_9_0 : ∀ D ∈ Ds0, D.G ∈ Gs4_9 ∨ pc Tx0 D.G.j ≠ pc Y4.T 9 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D0, Gs4_9, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy4_9) (by decide))
  · exact Or.inl (by simp only [D2, Gs4_9, List.mem_cons, true_or, or_true])
theorem gs4_9_1 : ∀ D ∈ Ds1, D.G ∈ Gs4_9 ∨ pc Tx1 D.G.j ≠ pc Y4.T 9 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy4_9) (by decide))
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy4_9) (by decide))
theorem gs4_9_2 : ∀ D ∈ Ds2, D.G ∈ Gs4_9 ∨ pc Tx2 D.G.j ≠ pc Y4.T 9 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy4_9) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy4_9) (by decide))
  · exact Or.inl (by simp only [D7, Gs4_9, List.mem_cons, true_or, or_true])
theorem gs4_9_3 : ∀ D ∈ Ds3, D.G ∈ Gs4_9 ∨ pc Tx3 D.G.j ≠ pc Y4.T 9 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy4_9) (by decide))
  · exact Or.inl (by simp only [D9, Gs4_9, List.mem_cons, true_or, or_true])
theorem gs4_10_0 : ∀ D ∈ Ds0, D.G ∈ Gs4_10 ∨ pc Tx0 D.G.j ≠ pc Y4.T 10 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D0, Gs4_10, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy4_10) (by decide))
  · exact Or.inl (by simp only [D2, Gs4_10, List.mem_cons, true_or, or_true])
theorem gs4_10_1 : ∀ D ∈ Ds1, D.G ∈ Gs4_10 ∨ pc Tx1 D.G.j ≠ pc Y4.T 10 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy4_10) (by decide))
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy4_10) (by decide))
theorem gs4_10_2 : ∀ D ∈ Ds2, D.G ∈ Gs4_10 ∨ pc Tx2 D.G.j ≠ pc Y4.T 10 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy4_10) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy4_10) (by decide))
  · exact Or.inl (by simp only [D7, Gs4_10, List.mem_cons, true_or, or_true])
theorem gs4_10_3 : ∀ D ∈ Ds3, D.G ∈ Gs4_10 ∨ pc Tx3 D.G.j ≠ pc Y4.T 10 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy4_10) (by decide))
  · exact Or.inl (by simp only [D9, Gs4_10, List.mem_cons, true_or, or_true])
theorem gs4_11_0 : ∀ D ∈ Ds0, D.G ∈ Gs4_11 ∨ pc Tx0 D.G.j ≠ pc Y4.T 11 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D0, Gs4_11, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy4_11) (by decide))
  · exact Or.inl (by simp only [D2, Gs4_11, List.mem_cons, true_or, or_true])
theorem gs4_11_1 : ∀ D ∈ Ds1, D.G ∈ Gs4_11 ∨ pc Tx1 D.G.j ≠ pc Y4.T 11 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy4_11) (by decide))
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy4_11) (by decide))
theorem gs4_11_2 : ∀ D ∈ Ds2, D.G ∈ Gs4_11 ∨ pc Tx2 D.G.j ≠ pc Y4.T 11 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy4_11) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy4_11) (by decide))
  · exact Or.inl (by simp only [D7, Gs4_11, List.mem_cons, true_or, or_true])
theorem gs4_11_3 : ∀ D ∈ Ds3, D.G ∈ Gs4_11 ∨ pc Tx3 D.G.j ≠ pc Y4.T 11 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy4_11) (by decide))
  · exact Or.inl (by simp only [D9, Gs4_11, List.mem_cons, true_or, or_true])
theorem hp4 : Y4.p.Prime := by
  show Nat.Prime 524389
  norm_num
theorem co4_0 : ∀ e ∈ rp4, ∀ q FF, Hyp q FF → Lab Y4.T 12 FF id → ∀ σ0, Lab Tx0 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp4, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx0 0 Ds0 okx0 0 (by norm_num) hl4_0 bd4_0 Gs4_0 run4_0 gs4_0_0 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx0 0 Ds0 okx0 1 (by norm_num) hl4_0 bd4_0 Gs4_1 run4_1 gs4_1_0 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx0 0 Ds0 okx0 2 (by norm_num) hl4_0 bd4_0 Gs4_2 run4_2 gs4_2_0 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx0 0 Ds0 okx0 3 (by norm_num) hl4_0 bd4_0 Gs4_3 run4_3 gs4_3_0 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx0 0 Ds0 okx0 4 (by norm_num) hl4_0 bd4_0 Gs4_4 run4_4 gs4_4_0 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx0 0 Ds0 okx0 5 (by norm_num) hl4_0 bd4_0 Gs4_5 run4_5 gs4_5_0 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx0 0 Ds0 okx0 6 (by norm_num) hl4_0 bd4_0 Gs4_6 run4_6 gs4_6_0 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx0 0 Ds0 okx0 7 (by norm_num) hl4_0 bd4_0 Gs4_7 run4_7 gs4_7_0 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx0 0 Ds0 okx0 8 (by norm_num) hl4_0 bd4_0 Gs4_8 run4_8 gs4_8_0 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx0 0 Ds0 okx0 9 (by norm_num) hl4_0 bd4_0 Gs4_9 run4_9 gs4_9_0 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx0 0 Ds0 okx0 10 (by norm_num) hl4_0 bd4_0 Gs4_10 run4_10 gs4_10_0 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx0 0 Ds0 okx0 11 (by norm_num) hl4_0 bd4_0 Gs4_11 run4_11 gs4_11_0 q FF H h1 σ0 h2
theorem co4_1 : ∀ e ∈ rp4, ∀ q FF, Hyp q FF → Lab Y4.T 12 FF id → ∀ σ0, Lab Tx1 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp4, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx1 1 Ds1 okx1 0 (by norm_num) hl4_1 bd4_1 Gs4_0 run4_0 gs4_0_1 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx1 1 Ds1 okx1 1 (by norm_num) hl4_1 bd4_1 Gs4_1 run4_1 gs4_1_1 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx1 1 Ds1 okx1 2 (by norm_num) hl4_1 bd4_1 Gs4_2 run4_2 gs4_2_1 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx1 1 Ds1 okx1 3 (by norm_num) hl4_1 bd4_1 Gs4_3 run4_3 gs4_3_1 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx1 1 Ds1 okx1 4 (by norm_num) hl4_1 bd4_1 Gs4_4 run4_4 gs4_4_1 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx1 1 Ds1 okx1 5 (by norm_num) hl4_1 bd4_1 Gs4_5 run4_5 gs4_5_1 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx1 1 Ds1 okx1 6 (by norm_num) hl4_1 bd4_1 Gs4_6 run4_6 gs4_6_1 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx1 1 Ds1 okx1 7 (by norm_num) hl4_1 bd4_1 Gs4_7 run4_7 gs4_7_1 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx1 1 Ds1 okx1 8 (by norm_num) hl4_1 bd4_1 Gs4_8 run4_8 gs4_8_1 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx1 1 Ds1 okx1 9 (by norm_num) hl4_1 bd4_1 Gs4_9 run4_9 gs4_9_1 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx1 1 Ds1 okx1 10 (by norm_num) hl4_1 bd4_1 Gs4_10 run4_10 gs4_10_1 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx1 1 Ds1 okx1 11 (by norm_num) hl4_1 bd4_1 Gs4_11 run4_11 gs4_11_1 q FF H h1 σ0 h2
theorem co4_2 : ∀ e ∈ rp4, ∀ q FF, Hyp q FF → Lab Y4.T 12 FF id → ∀ σ0, Lab Tx2 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp4, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx2 2 Ds2 okx2 0 (by norm_num) hl4_2 bd4_2 Gs4_0 run4_0 gs4_0_2 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx2 2 Ds2 okx2 1 (by norm_num) hl4_2 bd4_2 Gs4_1 run4_1 gs4_1_2 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx2 2 Ds2 okx2 2 (by norm_num) hl4_2 bd4_2 Gs4_2 run4_2 gs4_2_2 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx2 2 Ds2 okx2 3 (by norm_num) hl4_2 bd4_2 Gs4_3 run4_3 gs4_3_2 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx2 2 Ds2 okx2 4 (by norm_num) hl4_2 bd4_2 Gs4_4 run4_4 gs4_4_2 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx2 2 Ds2 okx2 5 (by norm_num) hl4_2 bd4_2 Gs4_5 run4_5 gs4_5_2 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx2 2 Ds2 okx2 6 (by norm_num) hl4_2 bd4_2 Gs4_6 run4_6 gs4_6_2 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx2 2 Ds2 okx2 7 (by norm_num) hl4_2 bd4_2 Gs4_7 run4_7 gs4_7_2 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx2 2 Ds2 okx2 8 (by norm_num) hl4_2 bd4_2 Gs4_8 run4_8 gs4_8_2 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx2 2 Ds2 okx2 9 (by norm_num) hl4_2 bd4_2 Gs4_9 run4_9 gs4_9_2 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx2 2 Ds2 okx2 10 (by norm_num) hl4_2 bd4_2 Gs4_10 run4_10 gs4_10_2 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx2 2 Ds2 okx2 11 (by norm_num) hl4_2 bd4_2 Gs4_11 run4_11 gs4_11_2 q FF H h1 σ0 h2
theorem co4_3 : ∀ e ∈ rp4, ∀ q FF, Hyp q FF → Lab Y4.T 12 FF id → ∀ σ0, Lab Tx3 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp4, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx3 3 Ds3 okx3 0 (by norm_num) hl4_3 bd4_3 Gs4_0 run4_0 gs4_0_3 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx3 3 Ds3 okx3 1 (by norm_num) hl4_3 bd4_3 Gs4_1 run4_1 gs4_1_3 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx3 3 Ds3 okx3 2 (by norm_num) hl4_3 bd4_3 Gs4_2 run4_2 gs4_2_3 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx3 3 Ds3 okx3 3 (by norm_num) hl4_3 bd4_3 Gs4_3 run4_3 gs4_3_3 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx3 3 Ds3 okx3 4 (by norm_num) hl4_3 bd4_3 Gs4_4 run4_4 gs4_4_3 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx3 3 Ds3 okx3 5 (by norm_num) hl4_3 bd4_3 Gs4_5 run4_5 gs4_5_3 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx3 3 Ds3 okx3 6 (by norm_num) hl4_3 bd4_3 Gs4_6 run4_6 gs4_6_3 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx3 3 Ds3 okx3 7 (by norm_num) hl4_3 bd4_3 Gs4_7 run4_7 gs4_7_3 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx3 3 Ds3 okx3 8 (by norm_num) hl4_3 bd4_3 Gs4_8 run4_8 gs4_8_3 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx3 3 Ds3 okx3 9 (by norm_num) hl4_3 bd4_3 Gs4_9 run4_9 gs4_9_3 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx3 3 Ds3 okx3 10 (by norm_num) hl4_3 bd4_3 Gs4_10 run4_10 gs4_10_3 q FF H h1 σ0 h2
  · exact core Y4 hp4 (by decide +kernel) y4F y4N y4A y4D y4T HL4 Tx3 3 Ds3 okx3 11 (by norm_num) hl4_3 bd4_3 Gs4_11 run4_11 gs4_11_3 q FF H h1 σ0 h2
theorem run5_0 : ∀ w ∈ Y5.sols, ∃ C : XC, C.e = 0 ∧ okXc Y5.p w.2 Y5.T C ∧ big Y5 w.2 C Gs5_0 (hardB HL5 0) = true := by
  have h : Y5.sols.map Prod.snd = [W5_0_0, W5_0_1, W5_0_2] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h
  · rw [h]; exact ⟨C5_0_0, rfl, xc5_0_0, bg5_0_0⟩
  · rw [h]; exact ⟨C5_0_1, rfl, xc5_0_1, bg5_0_1⟩
  · rw [h]; exact ⟨C5_0_2, rfl, xc5_0_2, bg5_0_2⟩
theorem run5_3 : ∀ w ∈ Y5.sols, ∃ C : XC, C.e = 3 ∧ okXc Y5.p w.2 Y5.T C ∧ big Y5 w.2 C Gs5_3 (hardB HL5 3) = true := by
  have h : Y5.sols.map Prod.snd = [W5_3_0, W5_3_1, W5_3_2] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h
  · rw [h]; exact ⟨C5_3_0, rfl, xc5_3_0, bg5_3_0⟩
  · rw [h]; exact ⟨C5_3_1, rfl, xc5_3_1, bg5_3_1⟩
  · rw [h]; exact ⟨C5_3_2, rfl, xc5_3_2, bg5_3_2⟩
theorem run5_6 : ∀ w ∈ Y5.sols, ∃ C : XC, C.e = 6 ∧ okXc Y5.p w.2 Y5.T C ∧ big Y5 w.2 C Gs5_6 (hardB HL5 6) = true := by
  have h : Y5.sols.map Prod.snd = [W5_6_0, W5_6_1, W5_6_2] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h
  · rw [h]; exact ⟨C5_6_0, rfl, xc5_6_0, bg5_6_0⟩
  · rw [h]; exact ⟨C5_6_1, rfl, xc5_6_1, bg5_6_1⟩
  · rw [h]; exact ⟨C5_6_2, rfl, xc5_6_2, bg5_6_2⟩
theorem run5_9 : ∀ w ∈ Y5.sols, ∃ C : XC, C.e = 9 ∧ okXc Y5.p w.2 Y5.T C ∧ big Y5 w.2 C Gs5_9 (hardB HL5 9) = true := by
  have h : Y5.sols.map Prod.snd = [W5_9_0, W5_9_1, W5_9_2] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h
  · rw [h]; exact ⟨C5_9_0, rfl, xc5_9_0, bg5_9_0⟩
  · rw [h]; exact ⟨C5_9_1, rfl, xc5_9_1, bg5_9_1⟩
  · rw [h]; exact ⟨C5_9_2, rfl, xc5_9_2, bg5_9_2⟩
theorem gs5_0_0 : ∀ D ∈ Ds0, D.G ∈ Gs5_0 ∨ pc Tx0 D.G.j ≠ pc Y5.T 0 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D0, Gs5_0, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy5_0) (by decide))
  · exact Or.inl (by simp only [D2, Gs5_0, List.mem_cons, true_or, or_true])
theorem gs5_0_1 : ∀ D ∈ Ds1, D.G ∈ Gs5_0 ∨ pc Tx1 D.G.j ≠ pc Y5.T 0 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy5_0) (by decide))
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy5_0) (by decide))
theorem gs5_0_2 : ∀ D ∈ Ds2, D.G ∈ Gs5_0 ∨ pc Tx2 D.G.j ≠ pc Y5.T 0 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy5_0) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy5_0) (by decide))
  · exact Or.inl (by simp only [D7, Gs5_0, List.mem_cons, true_or, or_true])
theorem gs5_0_3 : ∀ D ∈ Ds3, D.G ∈ Gs5_0 ∨ pc Tx3 D.G.j ≠ pc Y5.T 0 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy5_0) (by decide))
  · exact Or.inl (by simp only [D9, Gs5_0, List.mem_cons, true_or, or_true])
theorem gs5_3_0 : ∀ D ∈ Ds0, D.G ∈ Gs5_3 ∨ pc Tx0 D.G.j ≠ pc Y5.T 3 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy5_3) (by decide))
  · exact Or.inl (by simp only [D1, Gs5_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy5_3) (by decide))
theorem gs5_3_1 : ∀ D ∈ Ds1, D.G ∈ Gs5_3 ∨ pc Tx1 D.G.j ≠ pc Y5.T 3 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs5_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy5_3) (by decide))
theorem gs5_3_2 : ∀ D ∈ Ds2, D.G ∈ Gs5_3 ∨ pc Tx2 D.G.j ≠ pc Y5.T 3 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs5_3, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs5_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy5_3) (by decide))
theorem gs5_3_3 : ∀ D ∈ Ds3, D.G ∈ Gs5_3 ∨ pc Tx3 D.G.j ≠ pc Y5.T 3 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs5_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy5_3) (by decide))
theorem gs5_6_0 : ∀ D ∈ Ds0, D.G ∈ Gs5_6 ∨ pc Tx0 D.G.j ≠ pc Y5.T 6 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy5_6) (by decide))
  · exact Or.inl (by simp only [D1, Gs5_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy5_6) (by decide))
theorem gs5_6_1 : ∀ D ∈ Ds1, D.G ∈ Gs5_6 ∨ pc Tx1 D.G.j ≠ pc Y5.T 6 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs5_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy5_6) (by decide))
theorem gs5_6_2 : ∀ D ∈ Ds2, D.G ∈ Gs5_6 ∨ pc Tx2 D.G.j ≠ pc Y5.T 6 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs5_6, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs5_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy5_6) (by decide))
theorem gs5_6_3 : ∀ D ∈ Ds3, D.G ∈ Gs5_6 ∨ pc Tx3 D.G.j ≠ pc Y5.T 6 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs5_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy5_6) (by decide))
theorem gs5_9_0 : ∀ D ∈ Ds0, D.G ∈ Gs5_9 ∨ pc Tx0 D.G.j ≠ pc Y5.T 9 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D0, Gs5_9, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy5_9) (by decide))
  · exact Or.inl (by simp only [D2, Gs5_9, List.mem_cons, true_or, or_true])
theorem gs5_9_1 : ∀ D ∈ Ds1, D.G ∈ Gs5_9 ∨ pc Tx1 D.G.j ≠ pc Y5.T 9 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy5_9) (by decide))
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy5_9) (by decide))
theorem gs5_9_2 : ∀ D ∈ Ds2, D.G ∈ Gs5_9 ∨ pc Tx2 D.G.j ≠ pc Y5.T 9 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy5_9) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy5_9) (by decide))
  · exact Or.inl (by simp only [D7, Gs5_9, List.mem_cons, true_or, or_true])
theorem gs5_9_3 : ∀ D ∈ Ds3, D.G ∈ Gs5_9 ∨ pc Tx3 D.G.j ≠ pc Y5.T 9 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy5_9) (by decide))
  · exact Or.inl (by simp only [D9, Gs5_9, List.mem_cons, true_or, or_true])
theorem hp5 : Y5.p.Prime := by
  show Nat.Prime 524341
  norm_num
theorem co5_0 : ∀ e ∈ rp5, ∀ q FF, Hyp q FF → Lab Y5.T 12 FF id → ∀ σ0, Lab Tx0 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp5, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact core Y5 hp5 (by decide +kernel) y5F y5N y5A y5D y5T HL5 Tx0 0 Ds0 okx0 0 (by norm_num) hl5_0 bd5_0 Gs5_0 run5_0 gs5_0_0 q FF H h1 σ0 h2
  · exact core Y5 hp5 (by decide +kernel) y5F y5N y5A y5D y5T HL5 Tx0 0 Ds0 okx0 3 (by norm_num) hl5_0 bd5_0 Gs5_3 run5_3 gs5_3_0 q FF H h1 σ0 h2
  · exact core Y5 hp5 (by decide +kernel) y5F y5N y5A y5D y5T HL5 Tx0 0 Ds0 okx0 6 (by norm_num) hl5_0 bd5_0 Gs5_6 run5_6 gs5_6_0 q FF H h1 σ0 h2
  · exact core Y5 hp5 (by decide +kernel) y5F y5N y5A y5D y5T HL5 Tx0 0 Ds0 okx0 9 (by norm_num) hl5_0 bd5_0 Gs5_9 run5_9 gs5_9_0 q FF H h1 σ0 h2
theorem co5_1 : ∀ e ∈ rp5, ∀ q FF, Hyp q FF → Lab Y5.T 12 FF id → ∀ σ0, Lab Tx1 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp5, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact core Y5 hp5 (by decide +kernel) y5F y5N y5A y5D y5T HL5 Tx1 1 Ds1 okx1 0 (by norm_num) hl5_1 bd5_1 Gs5_0 run5_0 gs5_0_1 q FF H h1 σ0 h2
  · exact core Y5 hp5 (by decide +kernel) y5F y5N y5A y5D y5T HL5 Tx1 1 Ds1 okx1 3 (by norm_num) hl5_1 bd5_1 Gs5_3 run5_3 gs5_3_1 q FF H h1 σ0 h2
  · exact core Y5 hp5 (by decide +kernel) y5F y5N y5A y5D y5T HL5 Tx1 1 Ds1 okx1 6 (by norm_num) hl5_1 bd5_1 Gs5_6 run5_6 gs5_6_1 q FF H h1 σ0 h2
  · exact core Y5 hp5 (by decide +kernel) y5F y5N y5A y5D y5T HL5 Tx1 1 Ds1 okx1 9 (by norm_num) hl5_1 bd5_1 Gs5_9 run5_9 gs5_9_1 q FF H h1 σ0 h2
theorem co5_2 : ∀ e ∈ rp5, ∀ q FF, Hyp q FF → Lab Y5.T 12 FF id → ∀ σ0, Lab Tx2 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp5, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact core Y5 hp5 (by decide +kernel) y5F y5N y5A y5D y5T HL5 Tx2 2 Ds2 okx2 0 (by norm_num) hl5_2 bd5_2 Gs5_0 run5_0 gs5_0_2 q FF H h1 σ0 h2
  · exact core Y5 hp5 (by decide +kernel) y5F y5N y5A y5D y5T HL5 Tx2 2 Ds2 okx2 3 (by norm_num) hl5_2 bd5_2 Gs5_3 run5_3 gs5_3_2 q FF H h1 σ0 h2
  · exact core Y5 hp5 (by decide +kernel) y5F y5N y5A y5D y5T HL5 Tx2 2 Ds2 okx2 6 (by norm_num) hl5_2 bd5_2 Gs5_6 run5_6 gs5_6_2 q FF H h1 σ0 h2
  · exact core Y5 hp5 (by decide +kernel) y5F y5N y5A y5D y5T HL5 Tx2 2 Ds2 okx2 9 (by norm_num) hl5_2 bd5_2 Gs5_9 run5_9 gs5_9_2 q FF H h1 σ0 h2
theorem co5_3 : ∀ e ∈ rp5, ∀ q FF, Hyp q FF → Lab Y5.T 12 FF id → ∀ σ0, Lab Tx3 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp5, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact core Y5 hp5 (by decide +kernel) y5F y5N y5A y5D y5T HL5 Tx3 3 Ds3 okx3 0 (by norm_num) hl5_3 bd5_3 Gs5_0 run5_0 gs5_0_3 q FF H h1 σ0 h2
  · exact core Y5 hp5 (by decide +kernel) y5F y5N y5A y5D y5T HL5 Tx3 3 Ds3 okx3 3 (by norm_num) hl5_3 bd5_3 Gs5_3 run5_3 gs5_3_3 q FF H h1 σ0 h2
  · exact core Y5 hp5 (by decide +kernel) y5F y5N y5A y5D y5T HL5 Tx3 3 Ds3 okx3 6 (by norm_num) hl5_3 bd5_3 Gs5_6 run5_6 gs5_6_3 q FF H h1 σ0 h2
  · exact core Y5 hp5 (by decide +kernel) y5F y5N y5A y5D y5T HL5 Tx3 3 Ds3 okx3 9 (by norm_num) hl5_3 bd5_3 Gs5_9 run5_9 gs5_9_3 q FF H h1 σ0 h2
theorem run6_0 : ∀ w ∈ Y6.sols, ∃ C : XC, C.e = 0 ∧ okXc Y6.p w.2 Y6.T C ∧ big Y6 w.2 C Gs6_0 (hardB HL6 0) = true := by
  have h : Y6.sols.map Prod.snd = [W6_0_0, W6_0_1, W6_0_2, W6_0_3, W6_0_4] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h | h | h
  · rw [h]; exact ⟨C6_0_0, rfl, xc6_0_0, bg6_0_0⟩
  · rw [h]; exact ⟨C6_0_1, rfl, xc6_0_1, bg6_0_1⟩
  · rw [h]; exact ⟨C6_0_2, rfl, xc6_0_2, bg6_0_2⟩
  · rw [h]; exact ⟨C6_0_3, rfl, xc6_0_3, bg6_0_3⟩
  · rw [h]; exact ⟨C6_0_4, rfl, xc6_0_4, bg6_0_4⟩
theorem run6_3 : ∀ w ∈ Y6.sols, ∃ C : XC, C.e = 3 ∧ okXc Y6.p w.2 Y6.T C ∧ big Y6 w.2 C Gs6_3 (hardB HL6 3) = true := by
  have h : Y6.sols.map Prod.snd = [W6_3_0, W6_3_1, W6_3_2, W6_3_3, W6_3_4] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h | h | h
  · rw [h]; exact ⟨C6_3_0, rfl, xc6_3_0, bg6_3_0⟩
  · rw [h]; exact ⟨C6_3_1, rfl, xc6_3_1, bg6_3_1⟩
  · rw [h]; exact ⟨C6_3_2, rfl, xc6_3_2, bg6_3_2⟩
  · rw [h]; exact ⟨C6_3_3, rfl, xc6_3_3, bg6_3_3⟩
  · rw [h]; exact ⟨C6_3_4, rfl, xc6_3_4, bg6_3_4⟩
theorem run6_6 : ∀ w ∈ Y6.sols, ∃ C : XC, C.e = 6 ∧ okXc Y6.p w.2 Y6.T C ∧ big Y6 w.2 C Gs6_6 (hardB HL6 6) = true := by
  have h : Y6.sols.map Prod.snd = [W6_6_0, W6_6_1, W6_6_2, W6_6_3, W6_6_4] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h | h | h
  · rw [h]; exact ⟨C6_6_0, rfl, xc6_6_0, bg6_6_0⟩
  · rw [h]; exact ⟨C6_6_1, rfl, xc6_6_1, bg6_6_1⟩
  · rw [h]; exact ⟨C6_6_2, rfl, xc6_6_2, bg6_6_2⟩
  · rw [h]; exact ⟨C6_6_3, rfl, xc6_6_3, bg6_6_3⟩
  · rw [h]; exact ⟨C6_6_4, rfl, xc6_6_4, bg6_6_4⟩
theorem run6_9 : ∀ w ∈ Y6.sols, ∃ C : XC, C.e = 9 ∧ okXc Y6.p w.2 Y6.T C ∧ big Y6 w.2 C Gs6_9 (hardB HL6 9) = true := by
  have h : Y6.sols.map Prod.snd = [W6_9_0, W6_9_1, W6_9_2, W6_9_3, W6_9_4] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h | h | h
  · rw [h]; exact ⟨C6_9_0, rfl, xc6_9_0, bg6_9_0⟩
  · rw [h]; exact ⟨C6_9_1, rfl, xc6_9_1, bg6_9_1⟩
  · rw [h]; exact ⟨C6_9_2, rfl, xc6_9_2, bg6_9_2⟩
  · rw [h]; exact ⟨C6_9_3, rfl, xc6_9_3, bg6_9_3⟩
  · rw [h]; exact ⟨C6_9_4, rfl, xc6_9_4, bg6_9_4⟩
theorem gs6_0_0 : ∀ D ∈ Ds0, D.G ∈ Gs6_0 ∨ pc Tx0 D.G.j ≠ pc Y6.T 0 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D0, Gs6_0, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy6_0) (by decide))
  · exact Or.inl (by simp only [D2, Gs6_0, List.mem_cons, true_or, or_true])
theorem gs6_0_1 : ∀ D ∈ Ds1, D.G ∈ Gs6_0 ∨ pc Tx1 D.G.j ≠ pc Y6.T 0 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy6_0) (by decide))
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy6_0) (by decide))
theorem gs6_0_2 : ∀ D ∈ Ds2, D.G ∈ Gs6_0 ∨ pc Tx2 D.G.j ≠ pc Y6.T 0 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy6_0) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy6_0) (by decide))
  · exact Or.inl (by simp only [D7, Gs6_0, List.mem_cons, true_or, or_true])
theorem gs6_0_3 : ∀ D ∈ Ds3, D.G ∈ Gs6_0 ∨ pc Tx3 D.G.j ≠ pc Y6.T 0 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy6_0) (by decide))
  · exact Or.inl (by simp only [D9, Gs6_0, List.mem_cons, true_or, or_true])
theorem gs6_3_0 : ∀ D ∈ Ds0, D.G ∈ Gs6_3 ∨ pc Tx0 D.G.j ≠ pc Y6.T 3 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy6_3) (by decide))
  · exact Or.inl (by simp only [D1, Gs6_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy6_3) (by decide))
theorem gs6_3_1 : ∀ D ∈ Ds1, D.G ∈ Gs6_3 ∨ pc Tx1 D.G.j ≠ pc Y6.T 3 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs6_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy6_3) (by decide))
theorem gs6_3_2 : ∀ D ∈ Ds2, D.G ∈ Gs6_3 ∨ pc Tx2 D.G.j ≠ pc Y6.T 3 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs6_3, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs6_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy6_3) (by decide))
theorem gs6_3_3 : ∀ D ∈ Ds3, D.G ∈ Gs6_3 ∨ pc Tx3 D.G.j ≠ pc Y6.T 3 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs6_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy6_3) (by decide))
theorem gs6_6_0 : ∀ D ∈ Ds0, D.G ∈ Gs6_6 ∨ pc Tx0 D.G.j ≠ pc Y6.T 6 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy6_6) (by decide))
  · exact Or.inl (by simp only [D1, Gs6_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy6_6) (by decide))
theorem gs6_6_1 : ∀ D ∈ Ds1, D.G ∈ Gs6_6 ∨ pc Tx1 D.G.j ≠ pc Y6.T 6 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs6_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy6_6) (by decide))
theorem gs6_6_2 : ∀ D ∈ Ds2, D.G ∈ Gs6_6 ∨ pc Tx2 D.G.j ≠ pc Y6.T 6 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs6_6, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs6_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy6_6) (by decide))
theorem gs6_6_3 : ∀ D ∈ Ds3, D.G ∈ Gs6_6 ∨ pc Tx3 D.G.j ≠ pc Y6.T 6 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs6_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy6_6) (by decide))
theorem gs6_9_0 : ∀ D ∈ Ds0, D.G ∈ Gs6_9 ∨ pc Tx0 D.G.j ≠ pc Y6.T 9 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D0, Gs6_9, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy6_9) (by decide))
  · exact Or.inl (by simp only [D2, Gs6_9, List.mem_cons, true_or, or_true])
theorem gs6_9_1 : ∀ D ∈ Ds1, D.G ∈ Gs6_9 ∨ pc Tx1 D.G.j ≠ pc Y6.T 9 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy6_9) (by decide))
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy6_9) (by decide))
theorem gs6_9_2 : ∀ D ∈ Ds2, D.G ∈ Gs6_9 ∨ pc Tx2 D.G.j ≠ pc Y6.T 9 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy6_9) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy6_9) (by decide))
  · exact Or.inl (by simp only [D7, Gs6_9, List.mem_cons, true_or, or_true])
theorem gs6_9_3 : ∀ D ∈ Ds3, D.G ∈ Gs6_9 ∨ pc Tx3 D.G.j ≠ pc Y6.T 9 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy6_9) (by decide))
  · exact Or.inl (by simp only [D9, Gs6_9, List.mem_cons, true_or, or_true])
theorem hp6 : Y6.p.Prime := by
  show Nat.Prime 524369
  norm_num
theorem co6_0 : ∀ e ∈ rp6, ∀ q FF, Hyp q FF → Lab Y6.T 12 FF id → ∀ σ0, Lab Tx0 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp6, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact core Y6 hp6 (by decide +kernel) y6F y6N y6A y6D y6T HL6 Tx0 0 Ds0 okx0 0 (by norm_num) hl6_0 bd6_0 Gs6_0 run6_0 gs6_0_0 q FF H h1 σ0 h2
  · exact core Y6 hp6 (by decide +kernel) y6F y6N y6A y6D y6T HL6 Tx0 0 Ds0 okx0 3 (by norm_num) hl6_0 bd6_0 Gs6_3 run6_3 gs6_3_0 q FF H h1 σ0 h2
  · exact core Y6 hp6 (by decide +kernel) y6F y6N y6A y6D y6T HL6 Tx0 0 Ds0 okx0 6 (by norm_num) hl6_0 bd6_0 Gs6_6 run6_6 gs6_6_0 q FF H h1 σ0 h2
  · exact core Y6 hp6 (by decide +kernel) y6F y6N y6A y6D y6T HL6 Tx0 0 Ds0 okx0 9 (by norm_num) hl6_0 bd6_0 Gs6_9 run6_9 gs6_9_0 q FF H h1 σ0 h2
theorem co6_1 : ∀ e ∈ rp6, ∀ q FF, Hyp q FF → Lab Y6.T 12 FF id → ∀ σ0, Lab Tx1 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp6, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact core Y6 hp6 (by decide +kernel) y6F y6N y6A y6D y6T HL6 Tx1 1 Ds1 okx1 0 (by norm_num) hl6_1 bd6_1 Gs6_0 run6_0 gs6_0_1 q FF H h1 σ0 h2
  · exact core Y6 hp6 (by decide +kernel) y6F y6N y6A y6D y6T HL6 Tx1 1 Ds1 okx1 3 (by norm_num) hl6_1 bd6_1 Gs6_3 run6_3 gs6_3_1 q FF H h1 σ0 h2
  · exact core Y6 hp6 (by decide +kernel) y6F y6N y6A y6D y6T HL6 Tx1 1 Ds1 okx1 6 (by norm_num) hl6_1 bd6_1 Gs6_6 run6_6 gs6_6_1 q FF H h1 σ0 h2
  · exact core Y6 hp6 (by decide +kernel) y6F y6N y6A y6D y6T HL6 Tx1 1 Ds1 okx1 9 (by norm_num) hl6_1 bd6_1 Gs6_9 run6_9 gs6_9_1 q FF H h1 σ0 h2
theorem co6_2 : ∀ e ∈ rp6, ∀ q FF, Hyp q FF → Lab Y6.T 12 FF id → ∀ σ0, Lab Tx2 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp6, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact core Y6 hp6 (by decide +kernel) y6F y6N y6A y6D y6T HL6 Tx2 2 Ds2 okx2 0 (by norm_num) hl6_2 bd6_2 Gs6_0 run6_0 gs6_0_2 q FF H h1 σ0 h2
  · exact core Y6 hp6 (by decide +kernel) y6F y6N y6A y6D y6T HL6 Tx2 2 Ds2 okx2 3 (by norm_num) hl6_2 bd6_2 Gs6_3 run6_3 gs6_3_2 q FF H h1 σ0 h2
  · exact core Y6 hp6 (by decide +kernel) y6F y6N y6A y6D y6T HL6 Tx2 2 Ds2 okx2 6 (by norm_num) hl6_2 bd6_2 Gs6_6 run6_6 gs6_6_2 q FF H h1 σ0 h2
  · exact core Y6 hp6 (by decide +kernel) y6F y6N y6A y6D y6T HL6 Tx2 2 Ds2 okx2 9 (by norm_num) hl6_2 bd6_2 Gs6_9 run6_9 gs6_9_2 q FF H h1 σ0 h2
theorem co6_3 : ∀ e ∈ rp6, ∀ q FF, Hyp q FF → Lab Y6.T 12 FF id → ∀ σ0, Lab Tx3 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp6, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact core Y6 hp6 (by decide +kernel) y6F y6N y6A y6D y6T HL6 Tx3 3 Ds3 okx3 0 (by norm_num) hl6_3 bd6_3 Gs6_0 run6_0 gs6_0_3 q FF H h1 σ0 h2
  · exact core Y6 hp6 (by decide +kernel) y6F y6N y6A y6D y6T HL6 Tx3 3 Ds3 okx3 3 (by norm_num) hl6_3 bd6_3 Gs6_3 run6_3 gs6_3_3 q FF H h1 σ0 h2
  · exact core Y6 hp6 (by decide +kernel) y6F y6N y6A y6D y6T HL6 Tx3 3 Ds3 okx3 6 (by norm_num) hl6_3 bd6_3 Gs6_6 run6_6 gs6_6_3 q FF H h1 σ0 h2
  · exact core Y6 hp6 (by decide +kernel) y6F y6N y6A y6D y6T HL6 Tx3 3 Ds3 okx3 9 (by norm_num) hl6_3 bd6_3 Gs6_9 run6_9 gs6_9_3 q FF H h1 σ0 h2
theorem run7_0 : ∀ w ∈ Y7.sols, ∃ C : XC, C.e = 0 ∧ okXc Y7.p w.2 Y7.T C ∧ big Y7 w.2 C Gs7_0 (hardB HL7 0) = true := by
  have h : Y7.sols.map Prod.snd = [W7_0_0, W7_0_1, W7_0_2] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h
  · rw [h]; exact ⟨C7_0_0, rfl, xc7_0_0, bg7_0_0⟩
  · rw [h]; exact ⟨C7_0_1, rfl, xc7_0_1, bg7_0_1⟩
  · rw [h]; exact ⟨C7_0_2, rfl, xc7_0_2, bg7_0_2⟩
theorem run7_3 : ∀ w ∈ Y7.sols, ∃ C : XC, C.e = 3 ∧ okXc Y7.p w.2 Y7.T C ∧ big Y7 w.2 C Gs7_3 (hardB HL7 3) = true := by
  have h : Y7.sols.map Prod.snd = [W7_3_0, W7_3_1, W7_3_2] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h
  · rw [h]; exact ⟨C7_3_0, rfl, xc7_3_0, bg7_3_0⟩
  · rw [h]; exact ⟨C7_3_1, rfl, xc7_3_1, bg7_3_1⟩
  · rw [h]; exact ⟨C7_3_2, rfl, xc7_3_2, bg7_3_2⟩
theorem run7_6 : ∀ w ∈ Y7.sols, ∃ C : XC, C.e = 6 ∧ okXc Y7.p w.2 Y7.T C ∧ big Y7 w.2 C Gs7_6 (hardB HL7 6) = true := by
  have h : Y7.sols.map Prod.snd = [W7_6_0, W7_6_1, W7_6_2] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h
  · rw [h]; exact ⟨C7_6_0, rfl, xc7_6_0, bg7_6_0⟩
  · rw [h]; exact ⟨C7_6_1, rfl, xc7_6_1, bg7_6_1⟩
  · rw [h]; exact ⟨C7_6_2, rfl, xc7_6_2, bg7_6_2⟩
theorem run7_9 : ∀ w ∈ Y7.sols, ∃ C : XC, C.e = 9 ∧ okXc Y7.p w.2 Y7.T C ∧ big Y7 w.2 C Gs7_9 (hardB HL7 9) = true := by
  have h : Y7.sols.map Prod.snd = [W7_9_0, W7_9_1, W7_9_2] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h
  · rw [h]; exact ⟨C7_9_0, rfl, xc7_9_0, bg7_9_0⟩
  · rw [h]; exact ⟨C7_9_1, rfl, xc7_9_1, bg7_9_1⟩
  · rw [h]; exact ⟨C7_9_2, rfl, xc7_9_2, bg7_9_2⟩
theorem gs7_0_0 : ∀ D ∈ Ds0, D.G ∈ Gs7_0 ∨ pc Tx0 D.G.j ≠ pc Y7.T 0 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D0, Gs7_0, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy7_0) (by decide))
  · exact Or.inl (by simp only [D2, Gs7_0, List.mem_cons, true_or, or_true])
theorem gs7_0_1 : ∀ D ∈ Ds1, D.G ∈ Gs7_0 ∨ pc Tx1 D.G.j ≠ pc Y7.T 0 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy7_0) (by decide))
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy7_0) (by decide))
theorem gs7_0_2 : ∀ D ∈ Ds2, D.G ∈ Gs7_0 ∨ pc Tx2 D.G.j ≠ pc Y7.T 0 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy7_0) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy7_0) (by decide))
  · exact Or.inl (by simp only [D7, Gs7_0, List.mem_cons, true_or, or_true])
theorem gs7_0_3 : ∀ D ∈ Ds3, D.G ∈ Gs7_0 ∨ pc Tx3 D.G.j ≠ pc Y7.T 0 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy7_0) (by decide))
  · exact Or.inl (by simp only [D9, Gs7_0, List.mem_cons, true_or, or_true])
theorem gs7_3_0 : ∀ D ∈ Ds0, D.G ∈ Gs7_3 ∨ pc Tx0 D.G.j ≠ pc Y7.T 3 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy7_3) (by decide))
  · exact Or.inl (by simp only [D1, Gs7_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy7_3) (by decide))
theorem gs7_3_1 : ∀ D ∈ Ds1, D.G ∈ Gs7_3 ∨ pc Tx1 D.G.j ≠ pc Y7.T 3 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs7_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy7_3) (by decide))
theorem gs7_3_2 : ∀ D ∈ Ds2, D.G ∈ Gs7_3 ∨ pc Tx2 D.G.j ≠ pc Y7.T 3 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs7_3, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs7_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy7_3) (by decide))
theorem gs7_3_3 : ∀ D ∈ Ds3, D.G ∈ Gs7_3 ∨ pc Tx3 D.G.j ≠ pc Y7.T 3 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs7_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy7_3) (by decide))
theorem gs7_6_0 : ∀ D ∈ Ds0, D.G ∈ Gs7_6 ∨ pc Tx0 D.G.j ≠ pc Y7.T 6 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy7_6) (by decide))
  · exact Or.inl (by simp only [D1, Gs7_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy7_6) (by decide))
theorem gs7_6_1 : ∀ D ∈ Ds1, D.G ∈ Gs7_6 ∨ pc Tx1 D.G.j ≠ pc Y7.T 6 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs7_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy7_6) (by decide))
theorem gs7_6_2 : ∀ D ∈ Ds2, D.G ∈ Gs7_6 ∨ pc Tx2 D.G.j ≠ pc Y7.T 6 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs7_6, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs7_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy7_6) (by decide))
theorem gs7_6_3 : ∀ D ∈ Ds3, D.G ∈ Gs7_6 ∨ pc Tx3 D.G.j ≠ pc Y7.T 6 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs7_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy7_6) (by decide))
theorem gs7_9_0 : ∀ D ∈ Ds0, D.G ∈ Gs7_9 ∨ pc Tx0 D.G.j ≠ pc Y7.T 9 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D0, Gs7_9, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy7_9) (by decide))
  · exact Or.inl (by simp only [D2, Gs7_9, List.mem_cons, true_or, or_true])
theorem gs7_9_1 : ∀ D ∈ Ds1, D.G ∈ Gs7_9 ∨ pc Tx1 D.G.j ≠ pc Y7.T 9 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy7_9) (by decide))
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy7_9) (by decide))
theorem gs7_9_2 : ∀ D ∈ Ds2, D.G ∈ Gs7_9 ∨ pc Tx2 D.G.j ≠ pc Y7.T 9 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy7_9) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy7_9) (by decide))
  · exact Or.inl (by simp only [D7, Gs7_9, List.mem_cons, true_or, or_true])
theorem gs7_9_3 : ∀ D ∈ Ds3, D.G ∈ Gs7_9 ∨ pc Tx3 D.G.j ≠ pc Y7.T 9 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy7_9) (by decide))
  · exact Or.inl (by simp only [D9, Gs7_9, List.mem_cons, true_or, or_true])
theorem hp7 : Y7.p.Prime := by
  show Nat.Prime 524353
  norm_num
theorem co7_0 : ∀ e ∈ rp7, ∀ q FF, Hyp q FF → Lab Y7.T 12 FF id → ∀ σ0, Lab Tx0 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp7, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact core Y7 hp7 (by decide +kernel) y7F y7N y7A y7D y7T HL7 Tx0 0 Ds0 okx0 0 (by norm_num) hl7_0 bd7_0 Gs7_0 run7_0 gs7_0_0 q FF H h1 σ0 h2
  · exact core Y7 hp7 (by decide +kernel) y7F y7N y7A y7D y7T HL7 Tx0 0 Ds0 okx0 3 (by norm_num) hl7_0 bd7_0 Gs7_3 run7_3 gs7_3_0 q FF H h1 σ0 h2
  · exact core Y7 hp7 (by decide +kernel) y7F y7N y7A y7D y7T HL7 Tx0 0 Ds0 okx0 6 (by norm_num) hl7_0 bd7_0 Gs7_6 run7_6 gs7_6_0 q FF H h1 σ0 h2
  · exact core Y7 hp7 (by decide +kernel) y7F y7N y7A y7D y7T HL7 Tx0 0 Ds0 okx0 9 (by norm_num) hl7_0 bd7_0 Gs7_9 run7_9 gs7_9_0 q FF H h1 σ0 h2
theorem co7_1 : ∀ e ∈ rp7, ∀ q FF, Hyp q FF → Lab Y7.T 12 FF id → ∀ σ0, Lab Tx1 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp7, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact core Y7 hp7 (by decide +kernel) y7F y7N y7A y7D y7T HL7 Tx1 1 Ds1 okx1 0 (by norm_num) hl7_1 bd7_1 Gs7_0 run7_0 gs7_0_1 q FF H h1 σ0 h2
  · exact core Y7 hp7 (by decide +kernel) y7F y7N y7A y7D y7T HL7 Tx1 1 Ds1 okx1 3 (by norm_num) hl7_1 bd7_1 Gs7_3 run7_3 gs7_3_1 q FF H h1 σ0 h2
  · exact core Y7 hp7 (by decide +kernel) y7F y7N y7A y7D y7T HL7 Tx1 1 Ds1 okx1 6 (by norm_num) hl7_1 bd7_1 Gs7_6 run7_6 gs7_6_1 q FF H h1 σ0 h2
  · exact core Y7 hp7 (by decide +kernel) y7F y7N y7A y7D y7T HL7 Tx1 1 Ds1 okx1 9 (by norm_num) hl7_1 bd7_1 Gs7_9 run7_9 gs7_9_1 q FF H h1 σ0 h2
theorem co7_2 : ∀ e ∈ rp7, ∀ q FF, Hyp q FF → Lab Y7.T 12 FF id → ∀ σ0, Lab Tx2 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp7, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact core Y7 hp7 (by decide +kernel) y7F y7N y7A y7D y7T HL7 Tx2 2 Ds2 okx2 0 (by norm_num) hl7_2 bd7_2 Gs7_0 run7_0 gs7_0_2 q FF H h1 σ0 h2
  · exact core Y7 hp7 (by decide +kernel) y7F y7N y7A y7D y7T HL7 Tx2 2 Ds2 okx2 3 (by norm_num) hl7_2 bd7_2 Gs7_3 run7_3 gs7_3_2 q FF H h1 σ0 h2
  · exact core Y7 hp7 (by decide +kernel) y7F y7N y7A y7D y7T HL7 Tx2 2 Ds2 okx2 6 (by norm_num) hl7_2 bd7_2 Gs7_6 run7_6 gs7_6_2 q FF H h1 σ0 h2
  · exact core Y7 hp7 (by decide +kernel) y7F y7N y7A y7D y7T HL7 Tx2 2 Ds2 okx2 9 (by norm_num) hl7_2 bd7_2 Gs7_9 run7_9 gs7_9_2 q FF H h1 σ0 h2
theorem co7_3 : ∀ e ∈ rp7, ∀ q FF, Hyp q FF → Lab Y7.T 12 FF id → ∀ σ0, Lab Tx3 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp7, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact core Y7 hp7 (by decide +kernel) y7F y7N y7A y7D y7T HL7 Tx3 3 Ds3 okx3 0 (by norm_num) hl7_3 bd7_3 Gs7_0 run7_0 gs7_0_3 q FF H h1 σ0 h2
  · exact core Y7 hp7 (by decide +kernel) y7F y7N y7A y7D y7T HL7 Tx3 3 Ds3 okx3 3 (by norm_num) hl7_3 bd7_3 Gs7_3 run7_3 gs7_3_3 q FF H h1 σ0 h2
  · exact core Y7 hp7 (by decide +kernel) y7F y7N y7A y7D y7T HL7 Tx3 3 Ds3 okx3 6 (by norm_num) hl7_3 bd7_3 Gs7_6 run7_6 gs7_6_3 q FF H h1 σ0 h2
  · exact core Y7 hp7 (by decide +kernel) y7F y7N y7A y7D y7T HL7 Tx3 3 Ds3 okx3 9 (by norm_num) hl7_3 bd7_3 Gs7_9 run7_9 gs7_9_3 q FF H h1 σ0 h2
theorem run8_0 : ∀ w ∈ Y8.sols, ∃ C : XC, C.e = 0 ∧ okXc Y8.p w.2 Y8.T C ∧ big Y8 w.2 C Gs8_0 (hardB HL8 0) = true := by
  have h : Y8.sols.map Prod.snd = [W8_0_0, W8_0_1, W8_0_2] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h
  · rw [h]; exact ⟨C8_0_0, rfl, xc8_0_0, bg8_0_0⟩
  · rw [h]; exact ⟨C8_0_1, rfl, xc8_0_1, bg8_0_1⟩
  · rw [h]; exact ⟨C8_0_2, rfl, xc8_0_2, bg8_0_2⟩
theorem run8_3 : ∀ w ∈ Y8.sols, ∃ C : XC, C.e = 3 ∧ okXc Y8.p w.2 Y8.T C ∧ big Y8 w.2 C Gs8_3 (hardB HL8 3) = true := by
  have h : Y8.sols.map Prod.snd = [W8_3_0, W8_3_1, W8_3_2] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h
  · rw [h]; exact ⟨C8_3_0, rfl, xc8_3_0, bg8_3_0⟩
  · rw [h]; exact ⟨C8_3_1, rfl, xc8_3_1, bg8_3_1⟩
  · rw [h]; exact ⟨C8_3_2, rfl, xc8_3_2, bg8_3_2⟩
theorem run8_6 : ∀ w ∈ Y8.sols, ∃ C : XC, C.e = 6 ∧ okXc Y8.p w.2 Y8.T C ∧ big Y8 w.2 C Gs8_6 (hardB HL8 6) = true := by
  have h : Y8.sols.map Prod.snd = [W8_6_0, W8_6_1, W8_6_2] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h
  · rw [h]; exact ⟨C8_6_0, rfl, xc8_6_0, bg8_6_0⟩
  · rw [h]; exact ⟨C8_6_1, rfl, xc8_6_1, bg8_6_1⟩
  · rw [h]; exact ⟨C8_6_2, rfl, xc8_6_2, bg8_6_2⟩
theorem run8_9 : ∀ w ∈ Y8.sols, ∃ C : XC, C.e = 9 ∧ okXc Y8.p w.2 Y8.T C ∧ big Y8 w.2 C Gs8_9 (hardB HL8 9) = true := by
  have h : Y8.sols.map Prod.snd = [W8_9_0, W8_9_1, W8_9_2] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h
  · rw [h]; exact ⟨C8_9_0, rfl, xc8_9_0, bg8_9_0⟩
  · rw [h]; exact ⟨C8_9_1, rfl, xc8_9_1, bg8_9_1⟩
  · rw [h]; exact ⟨C8_9_2, rfl, xc8_9_2, bg8_9_2⟩
theorem gs8_0_0 : ∀ D ∈ Ds0, D.G ∈ Gs8_0 ∨ pc Tx0 D.G.j ≠ pc Y8.T 0 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D0, Gs8_0, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy8_0) (by decide))
  · exact Or.inl (by simp only [D2, Gs8_0, List.mem_cons, true_or, or_true])
theorem gs8_0_1 : ∀ D ∈ Ds1, D.G ∈ Gs8_0 ∨ pc Tx1 D.G.j ≠ pc Y8.T 0 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy8_0) (by decide))
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy8_0) (by decide))
theorem gs8_0_2 : ∀ D ∈ Ds2, D.G ∈ Gs8_0 ∨ pc Tx2 D.G.j ≠ pc Y8.T 0 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy8_0) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy8_0) (by decide))
  · exact Or.inl (by simp only [D7, Gs8_0, List.mem_cons, true_or, or_true])
theorem gs8_0_3 : ∀ D ∈ Ds3, D.G ∈ Gs8_0 ∨ pc Tx3 D.G.j ≠ pc Y8.T 0 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy8_0) (by decide))
  · exact Or.inl (by simp only [D9, Gs8_0, List.mem_cons, true_or, or_true])
theorem gs8_3_0 : ∀ D ∈ Ds0, D.G ∈ Gs8_3 ∨ pc Tx0 D.G.j ≠ pc Y8.T 3 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy8_3) (by decide))
  · exact Or.inl (by simp only [D1, Gs8_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy8_3) (by decide))
theorem gs8_3_1 : ∀ D ∈ Ds1, D.G ∈ Gs8_3 ∨ pc Tx1 D.G.j ≠ pc Y8.T 3 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs8_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy8_3) (by decide))
theorem gs8_3_2 : ∀ D ∈ Ds2, D.G ∈ Gs8_3 ∨ pc Tx2 D.G.j ≠ pc Y8.T 3 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs8_3, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs8_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy8_3) (by decide))
theorem gs8_3_3 : ∀ D ∈ Ds3, D.G ∈ Gs8_3 ∨ pc Tx3 D.G.j ≠ pc Y8.T 3 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs8_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy8_3) (by decide))
theorem gs8_6_0 : ∀ D ∈ Ds0, D.G ∈ Gs8_6 ∨ pc Tx0 D.G.j ≠ pc Y8.T 6 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy8_6) (by decide))
  · exact Or.inl (by simp only [D1, Gs8_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy8_6) (by decide))
theorem gs8_6_1 : ∀ D ∈ Ds1, D.G ∈ Gs8_6 ∨ pc Tx1 D.G.j ≠ pc Y8.T 6 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs8_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy8_6) (by decide))
theorem gs8_6_2 : ∀ D ∈ Ds2, D.G ∈ Gs8_6 ∨ pc Tx2 D.G.j ≠ pc Y8.T 6 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs8_6, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs8_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy8_6) (by decide))
theorem gs8_6_3 : ∀ D ∈ Ds3, D.G ∈ Gs8_6 ∨ pc Tx3 D.G.j ≠ pc Y8.T 6 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs8_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy8_6) (by decide))
theorem gs8_9_0 : ∀ D ∈ Ds0, D.G ∈ Gs8_9 ∨ pc Tx0 D.G.j ≠ pc Y8.T 9 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D0, Gs8_9, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy8_9) (by decide))
  · exact Or.inl (by simp only [D2, Gs8_9, List.mem_cons, true_or, or_true])
theorem gs8_9_1 : ∀ D ∈ Ds1, D.G ∈ Gs8_9 ∨ pc Tx1 D.G.j ≠ pc Y8.T 9 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy8_9) (by decide))
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy8_9) (by decide))
theorem gs8_9_2 : ∀ D ∈ Ds2, D.G ∈ Gs8_9 ∨ pc Tx2 D.G.j ≠ pc Y8.T 9 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy8_9) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy8_9) (by decide))
  · exact Or.inl (by simp only [D7, Gs8_9, List.mem_cons, true_or, or_true])
theorem gs8_9_3 : ∀ D ∈ Ds3, D.G ∈ Gs8_9 ∨ pc Tx3 D.G.j ≠ pc Y8.T 9 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy8_9) (by decide))
  · exact Or.inl (by simp only [D9, Gs8_9, List.mem_cons, true_or, or_true])
theorem hp8 : Y8.p.Prime := by
  show Nat.Prime 524389
  norm_num
theorem co8_0 : ∀ e ∈ rp8, ∀ q FF, Hyp q FF → Lab Y8.T 12 FF id → ∀ σ0, Lab Tx0 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp8, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact core Y8 hp8 (by decide +kernel) y8F y8N y8A y8D y8T HL8 Tx0 0 Ds0 okx0 0 (by norm_num) hl8_0 bd8_0 Gs8_0 run8_0 gs8_0_0 q FF H h1 σ0 h2
  · exact core Y8 hp8 (by decide +kernel) y8F y8N y8A y8D y8T HL8 Tx0 0 Ds0 okx0 3 (by norm_num) hl8_0 bd8_0 Gs8_3 run8_3 gs8_3_0 q FF H h1 σ0 h2
  · exact core Y8 hp8 (by decide +kernel) y8F y8N y8A y8D y8T HL8 Tx0 0 Ds0 okx0 6 (by norm_num) hl8_0 bd8_0 Gs8_6 run8_6 gs8_6_0 q FF H h1 σ0 h2
  · exact core Y8 hp8 (by decide +kernel) y8F y8N y8A y8D y8T HL8 Tx0 0 Ds0 okx0 9 (by norm_num) hl8_0 bd8_0 Gs8_9 run8_9 gs8_9_0 q FF H h1 σ0 h2
theorem co8_1 : ∀ e ∈ rp8, ∀ q FF, Hyp q FF → Lab Y8.T 12 FF id → ∀ σ0, Lab Tx1 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp8, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact core Y8 hp8 (by decide +kernel) y8F y8N y8A y8D y8T HL8 Tx1 1 Ds1 okx1 0 (by norm_num) hl8_1 bd8_1 Gs8_0 run8_0 gs8_0_1 q FF H h1 σ0 h2
  · exact core Y8 hp8 (by decide +kernel) y8F y8N y8A y8D y8T HL8 Tx1 1 Ds1 okx1 3 (by norm_num) hl8_1 bd8_1 Gs8_3 run8_3 gs8_3_1 q FF H h1 σ0 h2
  · exact core Y8 hp8 (by decide +kernel) y8F y8N y8A y8D y8T HL8 Tx1 1 Ds1 okx1 6 (by norm_num) hl8_1 bd8_1 Gs8_6 run8_6 gs8_6_1 q FF H h1 σ0 h2
  · exact core Y8 hp8 (by decide +kernel) y8F y8N y8A y8D y8T HL8 Tx1 1 Ds1 okx1 9 (by norm_num) hl8_1 bd8_1 Gs8_9 run8_9 gs8_9_1 q FF H h1 σ0 h2
theorem co8_2 : ∀ e ∈ rp8, ∀ q FF, Hyp q FF → Lab Y8.T 12 FF id → ∀ σ0, Lab Tx2 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp8, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact core Y8 hp8 (by decide +kernel) y8F y8N y8A y8D y8T HL8 Tx2 2 Ds2 okx2 0 (by norm_num) hl8_2 bd8_2 Gs8_0 run8_0 gs8_0_2 q FF H h1 σ0 h2
  · exact core Y8 hp8 (by decide +kernel) y8F y8N y8A y8D y8T HL8 Tx2 2 Ds2 okx2 3 (by norm_num) hl8_2 bd8_2 Gs8_3 run8_3 gs8_3_2 q FF H h1 σ0 h2
  · exact core Y8 hp8 (by decide +kernel) y8F y8N y8A y8D y8T HL8 Tx2 2 Ds2 okx2 6 (by norm_num) hl8_2 bd8_2 Gs8_6 run8_6 gs8_6_2 q FF H h1 σ0 h2
  · exact core Y8 hp8 (by decide +kernel) y8F y8N y8A y8D y8T HL8 Tx2 2 Ds2 okx2 9 (by norm_num) hl8_2 bd8_2 Gs8_9 run8_9 gs8_9_2 q FF H h1 σ0 h2
theorem co8_3 : ∀ e ∈ rp8, ∀ q FF, Hyp q FF → Lab Y8.T 12 FF id → ∀ σ0, Lab Tx3 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp8, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact core Y8 hp8 (by decide +kernel) y8F y8N y8A y8D y8T HL8 Tx3 3 Ds3 okx3 0 (by norm_num) hl8_3 bd8_3 Gs8_0 run8_0 gs8_0_3 q FF H h1 σ0 h2
  · exact core Y8 hp8 (by decide +kernel) y8F y8N y8A y8D y8T HL8 Tx3 3 Ds3 okx3 3 (by norm_num) hl8_3 bd8_3 Gs8_3 run8_3 gs8_3_3 q FF H h1 σ0 h2
  · exact core Y8 hp8 (by decide +kernel) y8F y8N y8A y8D y8T HL8 Tx3 3 Ds3 okx3 6 (by norm_num) hl8_3 bd8_3 Gs8_6 run8_6 gs8_6_3 q FF H h1 σ0 h2
  · exact core Y8 hp8 (by decide +kernel) y8F y8N y8A y8D y8T HL8 Tx3 3 Ds3 okx3 9 (by norm_num) hl8_3 bd8_3 Gs8_9 run8_9 gs8_9_3 q FF H h1 σ0 h2
theorem run9_0 : ∀ w ∈ Y9.sols, ∃ C : XC, C.e = 0 ∧ okXc Y9.p w.2 Y9.T C ∧ big Y9 w.2 C Gs9_0 (hardB HL9 0) = true := by
  have h : Y9.sols.map Prod.snd = [W9_0_0, W9_0_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C9_0_0, rfl, xc9_0_0, bg9_0_0⟩
  · rw [h]; exact ⟨C9_0_1, rfl, xc9_0_1, bg9_0_1⟩
theorem run9_3 : ∀ w ∈ Y9.sols, ∃ C : XC, C.e = 3 ∧ okXc Y9.p w.2 Y9.T C ∧ big Y9 w.2 C Gs9_3 (hardB HL9 3) = true := by
  have h : Y9.sols.map Prod.snd = [W9_3_0, W9_3_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C9_3_0, rfl, xc9_3_0, bg9_3_0⟩
  · rw [h]; exact ⟨C9_3_1, rfl, xc9_3_1, bg9_3_1⟩
theorem run9_6 : ∀ w ∈ Y9.sols, ∃ C : XC, C.e = 6 ∧ okXc Y9.p w.2 Y9.T C ∧ big Y9 w.2 C Gs9_6 (hardB HL9 6) = true := by
  have h : Y9.sols.map Prod.snd = [W9_6_0, W9_6_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C9_6_0, rfl, xc9_6_0, bg9_6_0⟩
  · rw [h]; exact ⟨C9_6_1, rfl, xc9_6_1, bg9_6_1⟩
theorem run9_9 : ∀ w ∈ Y9.sols, ∃ C : XC, C.e = 9 ∧ okXc Y9.p w.2 Y9.T C ∧ big Y9 w.2 C Gs9_9 (hardB HL9 9) = true := by
  have h : Y9.sols.map Prod.snd = [W9_9_0, W9_9_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C9_9_0, rfl, xc9_9_0, bg9_9_0⟩
  · rw [h]; exact ⟨C9_9_1, rfl, xc9_9_1, bg9_9_1⟩
theorem gs9_0_0 : ∀ D ∈ Ds0, D.G ∈ Gs9_0 ∨ pc Tx0 D.G.j ≠ pc Y9.T 0 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D0, Gs9_0, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy9_0) (by decide))
  · exact Or.inl (by simp only [D2, Gs9_0, List.mem_cons, true_or, or_true])
theorem gs9_0_1 : ∀ D ∈ Ds1, D.G ∈ Gs9_0 ∨ pc Tx1 D.G.j ≠ pc Y9.T 0 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy9_0) (by decide))
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy9_0) (by decide))
theorem gs9_0_2 : ∀ D ∈ Ds2, D.G ∈ Gs9_0 ∨ pc Tx2 D.G.j ≠ pc Y9.T 0 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy9_0) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy9_0) (by decide))
  · exact Or.inl (by simp only [D7, Gs9_0, List.mem_cons, true_or, or_true])
theorem gs9_0_3 : ∀ D ∈ Ds3, D.G ∈ Gs9_0 ∨ pc Tx3 D.G.j ≠ pc Y9.T 0 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy9_0) (by decide))
  · exact Or.inl (by simp only [D9, Gs9_0, List.mem_cons, true_or, or_true])
theorem gs9_3_0 : ∀ D ∈ Ds0, D.G ∈ Gs9_3 ∨ pc Tx0 D.G.j ≠ pc Y9.T 3 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy9_3) (by decide))
  · exact Or.inl (by simp only [D1, Gs9_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy9_3) (by decide))
theorem gs9_3_1 : ∀ D ∈ Ds1, D.G ∈ Gs9_3 ∨ pc Tx1 D.G.j ≠ pc Y9.T 3 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs9_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy9_3) (by decide))
theorem gs9_3_2 : ∀ D ∈ Ds2, D.G ∈ Gs9_3 ∨ pc Tx2 D.G.j ≠ pc Y9.T 3 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs9_3, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs9_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy9_3) (by decide))
theorem gs9_3_3 : ∀ D ∈ Ds3, D.G ∈ Gs9_3 ∨ pc Tx3 D.G.j ≠ pc Y9.T 3 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs9_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy9_3) (by decide))
theorem gs9_6_0 : ∀ D ∈ Ds0, D.G ∈ Gs9_6 ∨ pc Tx0 D.G.j ≠ pc Y9.T 6 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy9_6) (by decide))
  · exact Or.inl (by simp only [D1, Gs9_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy9_6) (by decide))
theorem gs9_6_1 : ∀ D ∈ Ds1, D.G ∈ Gs9_6 ∨ pc Tx1 D.G.j ≠ pc Y9.T 6 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs9_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy9_6) (by decide))
theorem gs9_6_2 : ∀ D ∈ Ds2, D.G ∈ Gs9_6 ∨ pc Tx2 D.G.j ≠ pc Y9.T 6 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs9_6, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs9_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy9_6) (by decide))
theorem gs9_6_3 : ∀ D ∈ Ds3, D.G ∈ Gs9_6 ∨ pc Tx3 D.G.j ≠ pc Y9.T 6 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs9_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy9_6) (by decide))
theorem gs9_9_0 : ∀ D ∈ Ds0, D.G ∈ Gs9_9 ∨ pc Tx0 D.G.j ≠ pc Y9.T 9 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D0, Gs9_9, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy9_9) (by decide))
  · exact Or.inl (by simp only [D2, Gs9_9, List.mem_cons, true_or, or_true])
theorem gs9_9_1 : ∀ D ∈ Ds1, D.G ∈ Gs9_9 ∨ pc Tx1 D.G.j ≠ pc Y9.T 9 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy9_9) (by decide))
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy9_9) (by decide))
theorem gs9_9_2 : ∀ D ∈ Ds2, D.G ∈ Gs9_9 ∨ pc Tx2 D.G.j ≠ pc Y9.T 9 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy9_9) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy9_9) (by decide))
  · exact Or.inl (by simp only [D7, Gs9_9, List.mem_cons, true_or, or_true])
theorem gs9_9_3 : ∀ D ∈ Ds3, D.G ∈ Gs9_9 ∨ pc Tx3 D.G.j ≠ pc Y9.T 9 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy9_9) (by decide))
  · exact Or.inl (by simp only [D9, Gs9_9, List.mem_cons, true_or, or_true])
theorem hp9 : Y9.p.Prime := by
  show Nat.Prime 524309
  norm_num
theorem co9_0 : ∀ e ∈ rp9, ∀ q FF, Hyp q FF → Lab Y9.T 12 FF id → ∀ σ0, Lab Tx0 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp9, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact core Y9 hp9 (by decide +kernel) y9F y9N y9A y9D y9T HL9 Tx0 0 Ds0 okx0 0 (by norm_num) hl9_0 bd9_0 Gs9_0 run9_0 gs9_0_0 q FF H h1 σ0 h2
  · exact core Y9 hp9 (by decide +kernel) y9F y9N y9A y9D y9T HL9 Tx0 0 Ds0 okx0 3 (by norm_num) hl9_0 bd9_0 Gs9_3 run9_3 gs9_3_0 q FF H h1 σ0 h2
  · exact core Y9 hp9 (by decide +kernel) y9F y9N y9A y9D y9T HL9 Tx0 0 Ds0 okx0 6 (by norm_num) hl9_0 bd9_0 Gs9_6 run9_6 gs9_6_0 q FF H h1 σ0 h2
  · exact core Y9 hp9 (by decide +kernel) y9F y9N y9A y9D y9T HL9 Tx0 0 Ds0 okx0 9 (by norm_num) hl9_0 bd9_0 Gs9_9 run9_9 gs9_9_0 q FF H h1 σ0 h2
theorem co9_1 : ∀ e ∈ rp9, ∀ q FF, Hyp q FF → Lab Y9.T 12 FF id → ∀ σ0, Lab Tx1 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp9, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact core Y9 hp9 (by decide +kernel) y9F y9N y9A y9D y9T HL9 Tx1 1 Ds1 okx1 0 (by norm_num) hl9_1 bd9_1 Gs9_0 run9_0 gs9_0_1 q FF H h1 σ0 h2
  · exact core Y9 hp9 (by decide +kernel) y9F y9N y9A y9D y9T HL9 Tx1 1 Ds1 okx1 3 (by norm_num) hl9_1 bd9_1 Gs9_3 run9_3 gs9_3_1 q FF H h1 σ0 h2
  · exact core Y9 hp9 (by decide +kernel) y9F y9N y9A y9D y9T HL9 Tx1 1 Ds1 okx1 6 (by norm_num) hl9_1 bd9_1 Gs9_6 run9_6 gs9_6_1 q FF H h1 σ0 h2
  · exact core Y9 hp9 (by decide +kernel) y9F y9N y9A y9D y9T HL9 Tx1 1 Ds1 okx1 9 (by norm_num) hl9_1 bd9_1 Gs9_9 run9_9 gs9_9_1 q FF H h1 σ0 h2
theorem co9_2 : ∀ e ∈ rp9, ∀ q FF, Hyp q FF → Lab Y9.T 12 FF id → ∀ σ0, Lab Tx2 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp9, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact core Y9 hp9 (by decide +kernel) y9F y9N y9A y9D y9T HL9 Tx2 2 Ds2 okx2 0 (by norm_num) hl9_2 bd9_2 Gs9_0 run9_0 gs9_0_2 q FF H h1 σ0 h2
  · exact core Y9 hp9 (by decide +kernel) y9F y9N y9A y9D y9T HL9 Tx2 2 Ds2 okx2 3 (by norm_num) hl9_2 bd9_2 Gs9_3 run9_3 gs9_3_2 q FF H h1 σ0 h2
  · exact core Y9 hp9 (by decide +kernel) y9F y9N y9A y9D y9T HL9 Tx2 2 Ds2 okx2 6 (by norm_num) hl9_2 bd9_2 Gs9_6 run9_6 gs9_6_2 q FF H h1 σ0 h2
  · exact core Y9 hp9 (by decide +kernel) y9F y9N y9A y9D y9T HL9 Tx2 2 Ds2 okx2 9 (by norm_num) hl9_2 bd9_2 Gs9_9 run9_9 gs9_9_2 q FF H h1 σ0 h2
theorem co9_3 : ∀ e ∈ rp9, ∀ q FF, Hyp q FF → Lab Y9.T 12 FF id → ∀ σ0, Lab Tx3 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp9, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact core Y9 hp9 (by decide +kernel) y9F y9N y9A y9D y9T HL9 Tx3 3 Ds3 okx3 0 (by norm_num) hl9_3 bd9_3 Gs9_0 run9_0 gs9_0_3 q FF H h1 σ0 h2
  · exact core Y9 hp9 (by decide +kernel) y9F y9N y9A y9D y9T HL9 Tx3 3 Ds3 okx3 3 (by norm_num) hl9_3 bd9_3 Gs9_3 run9_3 gs9_3_3 q FF H h1 σ0 h2
  · exact core Y9 hp9 (by decide +kernel) y9F y9N y9A y9D y9T HL9 Tx3 3 Ds3 okx3 6 (by norm_num) hl9_3 bd9_3 Gs9_6 run9_6 gs9_6_3 q FF H h1 σ0 h2
  · exact core Y9 hp9 (by decide +kernel) y9F y9N y9A y9D y9T HL9 Tx3 3 Ds3 okx3 9 (by norm_num) hl9_3 bd9_3 Gs9_9 run9_9 gs9_9_3 q FF H h1 σ0 h2
theorem run10_0 : ∀ w ∈ Y10.sols, ∃ C : XC, C.e = 0 ∧ okXc Y10.p w.2 Y10.T C ∧ big Y10 w.2 C Gs10_0 (hardB HL10 0) = true := by
  have h : Y10.sols.map Prod.snd = [W10_0_0, W10_0_1, W10_0_2, W10_0_3, W10_0_4] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h | h | h
  · rw [h]; exact ⟨C10_0_0, rfl, xc10_0_0, bg10_0_0⟩
  · rw [h]; exact ⟨C10_0_1, rfl, xc10_0_1, bg10_0_1⟩
  · rw [h]; exact ⟨C10_0_2, rfl, xc10_0_2, bg10_0_2⟩
  · rw [h]; exact ⟨C10_0_3, rfl, xc10_0_3, bg10_0_3⟩
  · rw [h]; exact ⟨C10_0_4, rfl, xc10_0_4, bg10_0_4⟩
theorem run10_1 : ∀ w ∈ Y10.sols, ∃ C : XC, C.e = 1 ∧ okXc Y10.p w.2 Y10.T C ∧ big Y10 w.2 C Gs10_1 (hardB HL10 1) = true := by
  have h : Y10.sols.map Prod.snd = [W10_1_0, W10_1_1, W10_1_2, W10_1_3, W10_1_4] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h | h | h
  · rw [h]; exact ⟨C10_1_0, rfl, xc10_1_0, bg10_1_0⟩
  · rw [h]; exact ⟨C10_1_1, rfl, xc10_1_1, bg10_1_1⟩
  · rw [h]; exact ⟨C10_1_2, rfl, xc10_1_2, bg10_1_2⟩
  · rw [h]; exact ⟨C10_1_3, rfl, xc10_1_3, bg10_1_3⟩
  · rw [h]; exact ⟨C10_1_4, rfl, xc10_1_4, bg10_1_4⟩
theorem run10_2 : ∀ w ∈ Y10.sols, ∃ C : XC, C.e = 2 ∧ okXc Y10.p w.2 Y10.T C ∧ big Y10 w.2 C Gs10_2 (hardB HL10 2) = true := by
  have h : Y10.sols.map Prod.snd = [W10_2_0, W10_2_1, W10_2_2, W10_2_3, W10_2_4] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h | h | h
  · rw [h]; exact ⟨C10_2_0, rfl, xc10_2_0, bg10_2_0⟩
  · rw [h]; exact ⟨C10_2_1, rfl, xc10_2_1, bg10_2_1⟩
  · rw [h]; exact ⟨C10_2_2, rfl, xc10_2_2, bg10_2_2⟩
  · rw [h]; exact ⟨C10_2_3, rfl, xc10_2_3, bg10_2_3⟩
  · rw [h]; exact ⟨C10_2_4, rfl, xc10_2_4, bg10_2_4⟩
theorem run10_3 : ∀ w ∈ Y10.sols, ∃ C : XC, C.e = 3 ∧ okXc Y10.p w.2 Y10.T C ∧ big Y10 w.2 C Gs10_3 (hardB HL10 3) = true := by
  have h : Y10.sols.map Prod.snd = [W10_3_0, W10_3_1, W10_3_2, W10_3_3, W10_3_4] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h | h | h
  · rw [h]; exact ⟨C10_3_0, rfl, xc10_3_0, bg10_3_0⟩
  · rw [h]; exact ⟨C10_3_1, rfl, xc10_3_1, bg10_3_1⟩
  · rw [h]; exact ⟨C10_3_2, rfl, xc10_3_2, bg10_3_2⟩
  · rw [h]; exact ⟨C10_3_3, rfl, xc10_3_3, bg10_3_3⟩
  · rw [h]; exact ⟨C10_3_4, rfl, xc10_3_4, bg10_3_4⟩
theorem run10_4 : ∀ w ∈ Y10.sols, ∃ C : XC, C.e = 4 ∧ okXc Y10.p w.2 Y10.T C ∧ big Y10 w.2 C Gs10_4 (hardB HL10 4) = true := by
  have h : Y10.sols.map Prod.snd = [W10_4_0, W10_4_1, W10_4_2, W10_4_3, W10_4_4] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h | h | h
  · rw [h]; exact ⟨C10_4_0, rfl, xc10_4_0, bg10_4_0⟩
  · rw [h]; exact ⟨C10_4_1, rfl, xc10_4_1, bg10_4_1⟩
  · rw [h]; exact ⟨C10_4_2, rfl, xc10_4_2, bg10_4_2⟩
  · rw [h]; exact ⟨C10_4_3, rfl, xc10_4_3, bg10_4_3⟩
  · rw [h]; exact ⟨C10_4_4, rfl, xc10_4_4, bg10_4_4⟩
theorem run10_5 : ∀ w ∈ Y10.sols, ∃ C : XC, C.e = 5 ∧ okXc Y10.p w.2 Y10.T C ∧ big Y10 w.2 C Gs10_5 (hardB HL10 5) = true := by
  have h : Y10.sols.map Prod.snd = [W10_5_0, W10_5_1, W10_5_2, W10_5_3, W10_5_4] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h | h | h
  · rw [h]; exact ⟨C10_5_0, rfl, xc10_5_0, bg10_5_0⟩
  · rw [h]; exact ⟨C10_5_1, rfl, xc10_5_1, bg10_5_1⟩
  · rw [h]; exact ⟨C10_5_2, rfl, xc10_5_2, bg10_5_2⟩
  · rw [h]; exact ⟨C10_5_3, rfl, xc10_5_3, bg10_5_3⟩
  · rw [h]; exact ⟨C10_5_4, rfl, xc10_5_4, bg10_5_4⟩
theorem run10_6 : ∀ w ∈ Y10.sols, ∃ C : XC, C.e = 6 ∧ okXc Y10.p w.2 Y10.T C ∧ big Y10 w.2 C Gs10_6 (hardB HL10 6) = true := by
  have h : Y10.sols.map Prod.snd = [W10_6_0, W10_6_1, W10_6_2, W10_6_3, W10_6_4] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h | h | h
  · rw [h]; exact ⟨C10_6_0, rfl, xc10_6_0, bg10_6_0⟩
  · rw [h]; exact ⟨C10_6_1, rfl, xc10_6_1, bg10_6_1⟩
  · rw [h]; exact ⟨C10_6_2, rfl, xc10_6_2, bg10_6_2⟩
  · rw [h]; exact ⟨C10_6_3, rfl, xc10_6_3, bg10_6_3⟩
  · rw [h]; exact ⟨C10_6_4, rfl, xc10_6_4, bg10_6_4⟩
theorem run10_7 : ∀ w ∈ Y10.sols, ∃ C : XC, C.e = 7 ∧ okXc Y10.p w.2 Y10.T C ∧ big Y10 w.2 C Gs10_7 (hardB HL10 7) = true := by
  have h : Y10.sols.map Prod.snd = [W10_7_0, W10_7_1, W10_7_2, W10_7_3, W10_7_4] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h | h | h
  · rw [h]; exact ⟨C10_7_0, rfl, xc10_7_0, bg10_7_0⟩
  · rw [h]; exact ⟨C10_7_1, rfl, xc10_7_1, bg10_7_1⟩
  · rw [h]; exact ⟨C10_7_2, rfl, xc10_7_2, bg10_7_2⟩
  · rw [h]; exact ⟨C10_7_3, rfl, xc10_7_3, bg10_7_3⟩
  · rw [h]; exact ⟨C10_7_4, rfl, xc10_7_4, bg10_7_4⟩
theorem run10_8 : ∀ w ∈ Y10.sols, ∃ C : XC, C.e = 8 ∧ okXc Y10.p w.2 Y10.T C ∧ big Y10 w.2 C Gs10_8 (hardB HL10 8) = true := by
  have h : Y10.sols.map Prod.snd = [W10_8_0, W10_8_1, W10_8_2, W10_8_3, W10_8_4] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h | h | h
  · rw [h]; exact ⟨C10_8_0, rfl, xc10_8_0, bg10_8_0⟩
  · rw [h]; exact ⟨C10_8_1, rfl, xc10_8_1, bg10_8_1⟩
  · rw [h]; exact ⟨C10_8_2, rfl, xc10_8_2, bg10_8_2⟩
  · rw [h]; exact ⟨C10_8_3, rfl, xc10_8_3, bg10_8_3⟩
  · rw [h]; exact ⟨C10_8_4, rfl, xc10_8_4, bg10_8_4⟩
theorem run10_9 : ∀ w ∈ Y10.sols, ∃ C : XC, C.e = 9 ∧ okXc Y10.p w.2 Y10.T C ∧ big Y10 w.2 C Gs10_9 (hardB HL10 9) = true := by
  have h : Y10.sols.map Prod.snd = [W10_9_0, W10_9_1, W10_9_2, W10_9_3, W10_9_4] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h | h | h
  · rw [h]; exact ⟨C10_9_0, rfl, xc10_9_0, bg10_9_0⟩
  · rw [h]; exact ⟨C10_9_1, rfl, xc10_9_1, bg10_9_1⟩
  · rw [h]; exact ⟨C10_9_2, rfl, xc10_9_2, bg10_9_2⟩
  · rw [h]; exact ⟨C10_9_3, rfl, xc10_9_3, bg10_9_3⟩
  · rw [h]; exact ⟨C10_9_4, rfl, xc10_9_4, bg10_9_4⟩
theorem run10_10 : ∀ w ∈ Y10.sols, ∃ C : XC, C.e = 10 ∧ okXc Y10.p w.2 Y10.T C ∧ big Y10 w.2 C Gs10_10 (hardB HL10 10) = true := by
  have h : Y10.sols.map Prod.snd = [W10_10_0, W10_10_1, W10_10_2, W10_10_3, W10_10_4] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h | h | h
  · rw [h]; exact ⟨C10_10_0, rfl, xc10_10_0, bg10_10_0⟩
  · rw [h]; exact ⟨C10_10_1, rfl, xc10_10_1, bg10_10_1⟩
  · rw [h]; exact ⟨C10_10_2, rfl, xc10_10_2, bg10_10_2⟩
  · rw [h]; exact ⟨C10_10_3, rfl, xc10_10_3, bg10_10_3⟩
  · rw [h]; exact ⟨C10_10_4, rfl, xc10_10_4, bg10_10_4⟩
theorem run10_11 : ∀ w ∈ Y10.sols, ∃ C : XC, C.e = 11 ∧ okXc Y10.p w.2 Y10.T C ∧ big Y10 w.2 C Gs10_11 (hardB HL10 11) = true := by
  have h : Y10.sols.map Prod.snd = [W10_11_0, W10_11_1, W10_11_2, W10_11_3, W10_11_4] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h | h | h
  · rw [h]; exact ⟨C10_11_0, rfl, xc10_11_0, bg10_11_0⟩
  · rw [h]; exact ⟨C10_11_1, rfl, xc10_11_1, bg10_11_1⟩
  · rw [h]; exact ⟨C10_11_2, rfl, xc10_11_2, bg10_11_2⟩
  · rw [h]; exact ⟨C10_11_3, rfl, xc10_11_3, bg10_11_3⟩
  · rw [h]; exact ⟨C10_11_4, rfl, xc10_11_4, bg10_11_4⟩
theorem gs10_0_0 : ∀ D ∈ Ds0, D.G ∈ Gs10_0 ∨ pc Tx0 D.G.j ≠ pc Y10.T 0 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy10_0) (by decide))
  · exact Or.inl (by simp only [D1, Gs10_0, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy10_0) (by decide))
theorem gs10_0_1 : ∀ D ∈ Ds1, D.G ∈ Gs10_0 ∨ pc Tx1 D.G.j ≠ pc Y10.T 0 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs10_0, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy10_0) (by decide))
theorem gs10_0_2 : ∀ D ∈ Ds2, D.G ∈ Gs10_0 ∨ pc Tx2 D.G.j ≠ pc Y10.T 0 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs10_0, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs10_0, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy10_0) (by decide))
theorem gs10_0_3 : ∀ D ∈ Ds3, D.G ∈ Gs10_0 ∨ pc Tx3 D.G.j ≠ pc Y10.T 0 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs10_0, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy10_0) (by decide))
theorem gs10_1_0 : ∀ D ∈ Ds0, D.G ∈ Gs10_1 ∨ pc Tx0 D.G.j ≠ pc Y10.T 1 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D0, Gs10_1, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy10_1) (by decide))
  · exact Or.inl (by simp only [D2, Gs10_1, List.mem_cons, true_or, or_true])
theorem gs10_1_1 : ∀ D ∈ Ds1, D.G ∈ Gs10_1 ∨ pc Tx1 D.G.j ≠ pc Y10.T 1 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy10_1) (by decide))
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy10_1) (by decide))
theorem gs10_1_2 : ∀ D ∈ Ds2, D.G ∈ Gs10_1 ∨ pc Tx2 D.G.j ≠ pc Y10.T 1 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy10_1) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy10_1) (by decide))
  · exact Or.inl (by simp only [D7, Gs10_1, List.mem_cons, true_or, or_true])
theorem gs10_1_3 : ∀ D ∈ Ds3, D.G ∈ Gs10_1 ∨ pc Tx3 D.G.j ≠ pc Y10.T 1 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy10_1) (by decide))
  · exact Or.inl (by simp only [D9, Gs10_1, List.mem_cons, true_or, or_true])
theorem gs10_2_0 : ∀ D ∈ Ds0, D.G ∈ Gs10_2 ∨ pc Tx0 D.G.j ≠ pc Y10.T 2 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy10_2) (by decide))
  · exact Or.inl (by simp only [D1, Gs10_2, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy10_2) (by decide))
theorem gs10_2_1 : ∀ D ∈ Ds1, D.G ∈ Gs10_2 ∨ pc Tx1 D.G.j ≠ pc Y10.T 2 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs10_2, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy10_2) (by decide))
theorem gs10_2_2 : ∀ D ∈ Ds2, D.G ∈ Gs10_2 ∨ pc Tx2 D.G.j ≠ pc Y10.T 2 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs10_2, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs10_2, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy10_2) (by decide))
theorem gs10_2_3 : ∀ D ∈ Ds3, D.G ∈ Gs10_2 ∨ pc Tx3 D.G.j ≠ pc Y10.T 2 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs10_2, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy10_2) (by decide))
theorem gs10_3_0 : ∀ D ∈ Ds0, D.G ∈ Gs10_3 ∨ pc Tx0 D.G.j ≠ pc Y10.T 3 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy10_3) (by decide))
  · exact Or.inl (by simp only [D1, Gs10_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy10_3) (by decide))
theorem gs10_3_1 : ∀ D ∈ Ds1, D.G ∈ Gs10_3 ∨ pc Tx1 D.G.j ≠ pc Y10.T 3 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs10_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy10_3) (by decide))
theorem gs10_3_2 : ∀ D ∈ Ds2, D.G ∈ Gs10_3 ∨ pc Tx2 D.G.j ≠ pc Y10.T 3 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs10_3, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs10_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy10_3) (by decide))
theorem gs10_3_3 : ∀ D ∈ Ds3, D.G ∈ Gs10_3 ∨ pc Tx3 D.G.j ≠ pc Y10.T 3 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs10_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy10_3) (by decide))
theorem gs10_4_0 : ∀ D ∈ Ds0, D.G ∈ Gs10_4 ∨ pc Tx0 D.G.j ≠ pc Y10.T 4 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy10_4) (by decide))
  · exact Or.inl (by simp only [D1, Gs10_4, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy10_4) (by decide))
theorem gs10_4_1 : ∀ D ∈ Ds1, D.G ∈ Gs10_4 ∨ pc Tx1 D.G.j ≠ pc Y10.T 4 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs10_4, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy10_4) (by decide))
theorem gs10_4_2 : ∀ D ∈ Ds2, D.G ∈ Gs10_4 ∨ pc Tx2 D.G.j ≠ pc Y10.T 4 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs10_4, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs10_4, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy10_4) (by decide))
theorem gs10_4_3 : ∀ D ∈ Ds3, D.G ∈ Gs10_4 ∨ pc Tx3 D.G.j ≠ pc Y10.T 4 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs10_4, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy10_4) (by decide))
theorem gs10_5_0 : ∀ D ∈ Ds0, D.G ∈ Gs10_5 ∨ pc Tx0 D.G.j ≠ pc Y10.T 5 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy10_5) (by decide))
  · exact Or.inl (by simp only [D1, Gs10_5, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy10_5) (by decide))
theorem gs10_5_1 : ∀ D ∈ Ds1, D.G ∈ Gs10_5 ∨ pc Tx1 D.G.j ≠ pc Y10.T 5 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs10_5, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy10_5) (by decide))
theorem gs10_5_2 : ∀ D ∈ Ds2, D.G ∈ Gs10_5 ∨ pc Tx2 D.G.j ≠ pc Y10.T 5 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs10_5, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs10_5, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy10_5) (by decide))
theorem gs10_5_3 : ∀ D ∈ Ds3, D.G ∈ Gs10_5 ∨ pc Tx3 D.G.j ≠ pc Y10.T 5 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs10_5, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy10_5) (by decide))
theorem gs10_6_0 : ∀ D ∈ Ds0, D.G ∈ Gs10_6 ∨ pc Tx0 D.G.j ≠ pc Y10.T 6 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy10_6) (by decide))
  · exact Or.inl (by simp only [D1, Gs10_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy10_6) (by decide))
theorem gs10_6_1 : ∀ D ∈ Ds1, D.G ∈ Gs10_6 ∨ pc Tx1 D.G.j ≠ pc Y10.T 6 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs10_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy10_6) (by decide))
theorem gs10_6_2 : ∀ D ∈ Ds2, D.G ∈ Gs10_6 ∨ pc Tx2 D.G.j ≠ pc Y10.T 6 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs10_6, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs10_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy10_6) (by decide))
theorem gs10_6_3 : ∀ D ∈ Ds3, D.G ∈ Gs10_6 ∨ pc Tx3 D.G.j ≠ pc Y10.T 6 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs10_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy10_6) (by decide))
theorem gs10_7_0 : ∀ D ∈ Ds0, D.G ∈ Gs10_7 ∨ pc Tx0 D.G.j ≠ pc Y10.T 7 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy10_7) (by decide))
  · exact Or.inl (by simp only [D1, Gs10_7, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy10_7) (by decide))
theorem gs10_7_1 : ∀ D ∈ Ds1, D.G ∈ Gs10_7 ∨ pc Tx1 D.G.j ≠ pc Y10.T 7 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs10_7, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy10_7) (by decide))
theorem gs10_7_2 : ∀ D ∈ Ds2, D.G ∈ Gs10_7 ∨ pc Tx2 D.G.j ≠ pc Y10.T 7 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs10_7, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs10_7, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy10_7) (by decide))
theorem gs10_7_3 : ∀ D ∈ Ds3, D.G ∈ Gs10_7 ∨ pc Tx3 D.G.j ≠ pc Y10.T 7 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs10_7, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy10_7) (by decide))
theorem gs10_8_0 : ∀ D ∈ Ds0, D.G ∈ Gs10_8 ∨ pc Tx0 D.G.j ≠ pc Y10.T 8 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D0, Gs10_8, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy10_8) (by decide))
  · exact Or.inl (by simp only [D2, Gs10_8, List.mem_cons, true_or, or_true])
theorem gs10_8_1 : ∀ D ∈ Ds1, D.G ∈ Gs10_8 ∨ pc Tx1 D.G.j ≠ pc Y10.T 8 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy10_8) (by decide))
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy10_8) (by decide))
theorem gs10_8_2 : ∀ D ∈ Ds2, D.G ∈ Gs10_8 ∨ pc Tx2 D.G.j ≠ pc Y10.T 8 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy10_8) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy10_8) (by decide))
  · exact Or.inl (by simp only [D7, Gs10_8, List.mem_cons, true_or, or_true])
theorem gs10_8_3 : ∀ D ∈ Ds3, D.G ∈ Gs10_8 ∨ pc Tx3 D.G.j ≠ pc Y10.T 8 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy10_8) (by decide))
  · exact Or.inl (by simp only [D9, Gs10_8, List.mem_cons, true_or, or_true])
theorem gs10_9_0 : ∀ D ∈ Ds0, D.G ∈ Gs10_9 ∨ pc Tx0 D.G.j ≠ pc Y10.T 9 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D0, Gs10_9, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy10_9) (by decide))
  · exact Or.inl (by simp only [D2, Gs10_9, List.mem_cons, true_or, or_true])
theorem gs10_9_1 : ∀ D ∈ Ds1, D.G ∈ Gs10_9 ∨ pc Tx1 D.G.j ≠ pc Y10.T 9 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy10_9) (by decide))
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy10_9) (by decide))
theorem gs10_9_2 : ∀ D ∈ Ds2, D.G ∈ Gs10_9 ∨ pc Tx2 D.G.j ≠ pc Y10.T 9 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy10_9) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy10_9) (by decide))
  · exact Or.inl (by simp only [D7, Gs10_9, List.mem_cons, true_or, or_true])
theorem gs10_9_3 : ∀ D ∈ Ds3, D.G ∈ Gs10_9 ∨ pc Tx3 D.G.j ≠ pc Y10.T 9 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy10_9) (by decide))
  · exact Or.inl (by simp only [D9, Gs10_9, List.mem_cons, true_or, or_true])
theorem gs10_10_0 : ∀ D ∈ Ds0, D.G ∈ Gs10_10 ∨ pc Tx0 D.G.j ≠ pc Y10.T 10 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D0, Gs10_10, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy10_10) (by decide))
  · exact Or.inl (by simp only [D2, Gs10_10, List.mem_cons, true_or, or_true])
theorem gs10_10_1 : ∀ D ∈ Ds1, D.G ∈ Gs10_10 ∨ pc Tx1 D.G.j ≠ pc Y10.T 10 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy10_10) (by decide))
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy10_10) (by decide))
theorem gs10_10_2 : ∀ D ∈ Ds2, D.G ∈ Gs10_10 ∨ pc Tx2 D.G.j ≠ pc Y10.T 10 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy10_10) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy10_10) (by decide))
  · exact Or.inl (by simp only [D7, Gs10_10, List.mem_cons, true_or, or_true])
theorem gs10_10_3 : ∀ D ∈ Ds3, D.G ∈ Gs10_10 ∨ pc Tx3 D.G.j ≠ pc Y10.T 10 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy10_10) (by decide))
  · exact Or.inl (by simp only [D9, Gs10_10, List.mem_cons, true_or, or_true])
theorem gs10_11_0 : ∀ D ∈ Ds0, D.G ∈ Gs10_11 ∨ pc Tx0 D.G.j ≠ pc Y10.T 11 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy10_11) (by decide))
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy10_11) (by decide))
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy10_11) (by decide))
theorem gs10_11_1 : ∀ D ∈ Ds1, D.G ∈ Gs10_11 ∨ pc Tx1 D.G.j ≠ pc Y10.T 11 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy10_11) (by decide))
  · exact Or.inl (by simp only [D4, Gs10_11, List.mem_cons, true_or, or_true])
theorem gs10_11_2 : ∀ D ∈ Ds2, D.G ∈ Gs10_11 ∨ pc Tx2 D.G.j ≠ pc Y10.T 11 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy10_11) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy10_11) (by decide))
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy10_11) (by decide))
theorem gs10_11_3 : ∀ D ∈ Ds3, D.G ∈ Gs10_11 ∨ pc Tx3 D.G.j ≠ pc Y10.T 11 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy10_11) (by decide))
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy10_11) (by decide))
theorem hp10 : Y10.p.Prime := by
  show Nat.Prime 526739
  norm_num
theorem co10_0 : ∀ e ∈ rp10, ∀ q FF, Hyp q FF → Lab Y10.T 12 FF id → ∀ σ0, Lab Tx0 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp10, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx0 0 Ds0 okx0 0 (by norm_num) hl10_0 bd10_0 Gs10_0 run10_0 gs10_0_0 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx0 0 Ds0 okx0 1 (by norm_num) hl10_0 bd10_0 Gs10_1 run10_1 gs10_1_0 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx0 0 Ds0 okx0 2 (by norm_num) hl10_0 bd10_0 Gs10_2 run10_2 gs10_2_0 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx0 0 Ds0 okx0 3 (by norm_num) hl10_0 bd10_0 Gs10_3 run10_3 gs10_3_0 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx0 0 Ds0 okx0 4 (by norm_num) hl10_0 bd10_0 Gs10_4 run10_4 gs10_4_0 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx0 0 Ds0 okx0 5 (by norm_num) hl10_0 bd10_0 Gs10_5 run10_5 gs10_5_0 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx0 0 Ds0 okx0 6 (by norm_num) hl10_0 bd10_0 Gs10_6 run10_6 gs10_6_0 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx0 0 Ds0 okx0 7 (by norm_num) hl10_0 bd10_0 Gs10_7 run10_7 gs10_7_0 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx0 0 Ds0 okx0 8 (by norm_num) hl10_0 bd10_0 Gs10_8 run10_8 gs10_8_0 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx0 0 Ds0 okx0 9 (by norm_num) hl10_0 bd10_0 Gs10_9 run10_9 gs10_9_0 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx0 0 Ds0 okx0 10 (by norm_num) hl10_0 bd10_0 Gs10_10 run10_10 gs10_10_0 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx0 0 Ds0 okx0 11 (by norm_num) hl10_0 bd10_0 Gs10_11 run10_11 gs10_11_0 q FF H h1 σ0 h2
theorem co10_1 : ∀ e ∈ rp10, ∀ q FF, Hyp q FF → Lab Y10.T 12 FF id → ∀ σ0, Lab Tx1 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp10, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx1 1 Ds1 okx1 0 (by norm_num) hl10_1 bd10_1 Gs10_0 run10_0 gs10_0_1 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx1 1 Ds1 okx1 1 (by norm_num) hl10_1 bd10_1 Gs10_1 run10_1 gs10_1_1 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx1 1 Ds1 okx1 2 (by norm_num) hl10_1 bd10_1 Gs10_2 run10_2 gs10_2_1 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx1 1 Ds1 okx1 3 (by norm_num) hl10_1 bd10_1 Gs10_3 run10_3 gs10_3_1 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx1 1 Ds1 okx1 4 (by norm_num) hl10_1 bd10_1 Gs10_4 run10_4 gs10_4_1 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx1 1 Ds1 okx1 5 (by norm_num) hl10_1 bd10_1 Gs10_5 run10_5 gs10_5_1 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx1 1 Ds1 okx1 6 (by norm_num) hl10_1 bd10_1 Gs10_6 run10_6 gs10_6_1 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx1 1 Ds1 okx1 7 (by norm_num) hl10_1 bd10_1 Gs10_7 run10_7 gs10_7_1 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx1 1 Ds1 okx1 8 (by norm_num) hl10_1 bd10_1 Gs10_8 run10_8 gs10_8_1 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx1 1 Ds1 okx1 9 (by norm_num) hl10_1 bd10_1 Gs10_9 run10_9 gs10_9_1 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx1 1 Ds1 okx1 10 (by norm_num) hl10_1 bd10_1 Gs10_10 run10_10 gs10_10_1 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx1 1 Ds1 okx1 11 (by norm_num) hl10_1 bd10_1 Gs10_11 run10_11 gs10_11_1 q FF H h1 σ0 h2
theorem co10_2 : ∀ e ∈ rp10, ∀ q FF, Hyp q FF → Lab Y10.T 12 FF id → ∀ σ0, Lab Tx2 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp10, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx2 2 Ds2 okx2 0 (by norm_num) hl10_2 bd10_2 Gs10_0 run10_0 gs10_0_2 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx2 2 Ds2 okx2 1 (by norm_num) hl10_2 bd10_2 Gs10_1 run10_1 gs10_1_2 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx2 2 Ds2 okx2 2 (by norm_num) hl10_2 bd10_2 Gs10_2 run10_2 gs10_2_2 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx2 2 Ds2 okx2 3 (by norm_num) hl10_2 bd10_2 Gs10_3 run10_3 gs10_3_2 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx2 2 Ds2 okx2 4 (by norm_num) hl10_2 bd10_2 Gs10_4 run10_4 gs10_4_2 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx2 2 Ds2 okx2 5 (by norm_num) hl10_2 bd10_2 Gs10_5 run10_5 gs10_5_2 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx2 2 Ds2 okx2 6 (by norm_num) hl10_2 bd10_2 Gs10_6 run10_6 gs10_6_2 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx2 2 Ds2 okx2 7 (by norm_num) hl10_2 bd10_2 Gs10_7 run10_7 gs10_7_2 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx2 2 Ds2 okx2 8 (by norm_num) hl10_2 bd10_2 Gs10_8 run10_8 gs10_8_2 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx2 2 Ds2 okx2 9 (by norm_num) hl10_2 bd10_2 Gs10_9 run10_9 gs10_9_2 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx2 2 Ds2 okx2 10 (by norm_num) hl10_2 bd10_2 Gs10_10 run10_10 gs10_10_2 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx2 2 Ds2 okx2 11 (by norm_num) hl10_2 bd10_2 Gs10_11 run10_11 gs10_11_2 q FF H h1 σ0 h2
theorem co10_3 : ∀ e ∈ rp10, ∀ q FF, Hyp q FF → Lab Y10.T 12 FF id → ∀ σ0, Lab Tx3 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp10, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx3 3 Ds3 okx3 0 (by norm_num) hl10_3 bd10_3 Gs10_0 run10_0 gs10_0_3 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx3 3 Ds3 okx3 1 (by norm_num) hl10_3 bd10_3 Gs10_1 run10_1 gs10_1_3 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx3 3 Ds3 okx3 2 (by norm_num) hl10_3 bd10_3 Gs10_2 run10_2 gs10_2_3 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx3 3 Ds3 okx3 3 (by norm_num) hl10_3 bd10_3 Gs10_3 run10_3 gs10_3_3 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx3 3 Ds3 okx3 4 (by norm_num) hl10_3 bd10_3 Gs10_4 run10_4 gs10_4_3 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx3 3 Ds3 okx3 5 (by norm_num) hl10_3 bd10_3 Gs10_5 run10_5 gs10_5_3 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx3 3 Ds3 okx3 6 (by norm_num) hl10_3 bd10_3 Gs10_6 run10_6 gs10_6_3 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx3 3 Ds3 okx3 7 (by norm_num) hl10_3 bd10_3 Gs10_7 run10_7 gs10_7_3 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx3 3 Ds3 okx3 8 (by norm_num) hl10_3 bd10_3 Gs10_8 run10_8 gs10_8_3 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx3 3 Ds3 okx3 9 (by norm_num) hl10_3 bd10_3 Gs10_9 run10_9 gs10_9_3 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx3 3 Ds3 okx3 10 (by norm_num) hl10_3 bd10_3 Gs10_10 run10_10 gs10_10_3 q FF H h1 σ0 h2
  · exact core Y10 hp10 (by decide +kernel) y10F y10N y10A y10D y10T HL10 Tx3 3 Ds3 okx3 11 (by norm_num) hl10_3 bd10_3 Gs10_11 run10_11 gs10_11_3 q FF H h1 σ0 h2
theorem run11_0 : ∀ w ∈ Y11.sols, ∃ C : XC, C.e = 0 ∧ okXc Y11.p w.2 Y11.T C ∧ big Y11 w.2 C Gs11_0 (hardB HL11 0) = true := by
  have h : Y11.sols.map Prod.snd = [W11_0_0, W11_0_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C11_0_0, rfl, xc11_0_0, bg11_0_0⟩
  · rw [h]; exact ⟨C11_0_1, rfl, xc11_0_1, bg11_0_1⟩
theorem run11_1 : ∀ w ∈ Y11.sols, ∃ C : XC, C.e = 1 ∧ okXc Y11.p w.2 Y11.T C ∧ big Y11 w.2 C Gs11_1 (hardB HL11 1) = true := by
  have h : Y11.sols.map Prod.snd = [W11_1_0, W11_1_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C11_1_0, rfl, xc11_1_0, bg11_1_0⟩
  · rw [h]; exact ⟨C11_1_1, rfl, xc11_1_1, bg11_1_1⟩
theorem run11_2 : ∀ w ∈ Y11.sols, ∃ C : XC, C.e = 2 ∧ okXc Y11.p w.2 Y11.T C ∧ big Y11 w.2 C Gs11_2 (hardB HL11 2) = true := by
  have h : Y11.sols.map Prod.snd = [W11_2_0, W11_2_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C11_2_0, rfl, xc11_2_0, bg11_2_0⟩
  · rw [h]; exact ⟨C11_2_1, rfl, xc11_2_1, bg11_2_1⟩
theorem run11_3 : ∀ w ∈ Y11.sols, ∃ C : XC, C.e = 3 ∧ okXc Y11.p w.2 Y11.T C ∧ big Y11 w.2 C Gs11_3 (hardB HL11 3) = true := by
  have h : Y11.sols.map Prod.snd = [W11_3_0, W11_3_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C11_3_0, rfl, xc11_3_0, bg11_3_0⟩
  · rw [h]; exact ⟨C11_3_1, rfl, xc11_3_1, bg11_3_1⟩
theorem run11_4 : ∀ w ∈ Y11.sols, ∃ C : XC, C.e = 4 ∧ okXc Y11.p w.2 Y11.T C ∧ big Y11 w.2 C Gs11_4 (hardB HL11 4) = true := by
  have h : Y11.sols.map Prod.snd = [W11_4_0, W11_4_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C11_4_0, rfl, xc11_4_0, bg11_4_0⟩
  · rw [h]; exact ⟨C11_4_1, rfl, xc11_4_1, bg11_4_1⟩
theorem run11_5 : ∀ w ∈ Y11.sols, ∃ C : XC, C.e = 5 ∧ okXc Y11.p w.2 Y11.T C ∧ big Y11 w.2 C Gs11_5 (hardB HL11 5) = true := by
  have h : Y11.sols.map Prod.snd = [W11_5_0, W11_5_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C11_5_0, rfl, xc11_5_0, bg11_5_0⟩
  · rw [h]; exact ⟨C11_5_1, rfl, xc11_5_1, bg11_5_1⟩
theorem run11_6 : ∀ w ∈ Y11.sols, ∃ C : XC, C.e = 6 ∧ okXc Y11.p w.2 Y11.T C ∧ big Y11 w.2 C Gs11_6 (hardB HL11 6) = true := by
  have h : Y11.sols.map Prod.snd = [W11_6_0, W11_6_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C11_6_0, rfl, xc11_6_0, bg11_6_0⟩
  · rw [h]; exact ⟨C11_6_1, rfl, xc11_6_1, bg11_6_1⟩
theorem run11_7 : ∀ w ∈ Y11.sols, ∃ C : XC, C.e = 7 ∧ okXc Y11.p w.2 Y11.T C ∧ big Y11 w.2 C Gs11_7 (hardB HL11 7) = true := by
  have h : Y11.sols.map Prod.snd = [W11_7_0, W11_7_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C11_7_0, rfl, xc11_7_0, bg11_7_0⟩
  · rw [h]; exact ⟨C11_7_1, rfl, xc11_7_1, bg11_7_1⟩
theorem run11_8 : ∀ w ∈ Y11.sols, ∃ C : XC, C.e = 8 ∧ okXc Y11.p w.2 Y11.T C ∧ big Y11 w.2 C Gs11_8 (hardB HL11 8) = true := by
  have h : Y11.sols.map Prod.snd = [W11_8_0, W11_8_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C11_8_0, rfl, xc11_8_0, bg11_8_0⟩
  · rw [h]; exact ⟨C11_8_1, rfl, xc11_8_1, bg11_8_1⟩
theorem run11_9 : ∀ w ∈ Y11.sols, ∃ C : XC, C.e = 9 ∧ okXc Y11.p w.2 Y11.T C ∧ big Y11 w.2 C Gs11_9 (hardB HL11 9) = true := by
  have h : Y11.sols.map Prod.snd = [W11_9_0, W11_9_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C11_9_0, rfl, xc11_9_0, bg11_9_0⟩
  · rw [h]; exact ⟨C11_9_1, rfl, xc11_9_1, bg11_9_1⟩
theorem run11_10 : ∀ w ∈ Y11.sols, ∃ C : XC, C.e = 10 ∧ okXc Y11.p w.2 Y11.T C ∧ big Y11 w.2 C Gs11_10 (hardB HL11 10) = true := by
  have h : Y11.sols.map Prod.snd = [W11_10_0, W11_10_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C11_10_0, rfl, xc11_10_0, bg11_10_0⟩
  · rw [h]; exact ⟨C11_10_1, rfl, xc11_10_1, bg11_10_1⟩
theorem run11_11 : ∀ w ∈ Y11.sols, ∃ C : XC, C.e = 11 ∧ okXc Y11.p w.2 Y11.T C ∧ big Y11 w.2 C Gs11_11 (hardB HL11 11) = true := by
  have h : Y11.sols.map Prod.snd = [W11_11_0, W11_11_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C11_11_0, rfl, xc11_11_0, bg11_11_0⟩
  · rw [h]; exact ⟨C11_11_1, rfl, xc11_11_1, bg11_11_1⟩
theorem gs11_0_0 : ∀ D ∈ Ds0, D.G ∈ Gs11_0 ∨ pc Tx0 D.G.j ≠ pc Y11.T 0 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy11_0) (by decide))
  · exact Or.inl (by simp only [D1, Gs11_0, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy11_0) (by decide))
theorem gs11_0_1 : ∀ D ∈ Ds1, D.G ∈ Gs11_0 ∨ pc Tx1 D.G.j ≠ pc Y11.T 0 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs11_0, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy11_0) (by decide))
theorem gs11_0_2 : ∀ D ∈ Ds2, D.G ∈ Gs11_0 ∨ pc Tx2 D.G.j ≠ pc Y11.T 0 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs11_0, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs11_0, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy11_0) (by decide))
theorem gs11_0_3 : ∀ D ∈ Ds3, D.G ∈ Gs11_0 ∨ pc Tx3 D.G.j ≠ pc Y11.T 0 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs11_0, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy11_0) (by decide))
theorem gs11_1_0 : ∀ D ∈ Ds0, D.G ∈ Gs11_1 ∨ pc Tx0 D.G.j ≠ pc Y11.T 1 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D0, Gs11_1, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy11_1) (by decide))
  · exact Or.inl (by simp only [D2, Gs11_1, List.mem_cons, true_or, or_true])
theorem gs11_1_1 : ∀ D ∈ Ds1, D.G ∈ Gs11_1 ∨ pc Tx1 D.G.j ≠ pc Y11.T 1 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy11_1) (by decide))
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy11_1) (by decide))
theorem gs11_1_2 : ∀ D ∈ Ds2, D.G ∈ Gs11_1 ∨ pc Tx2 D.G.j ≠ pc Y11.T 1 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy11_1) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy11_1) (by decide))
  · exact Or.inl (by simp only [D7, Gs11_1, List.mem_cons, true_or, or_true])
theorem gs11_1_3 : ∀ D ∈ Ds3, D.G ∈ Gs11_1 ∨ pc Tx3 D.G.j ≠ pc Y11.T 1 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy11_1) (by decide))
  · exact Or.inl (by simp only [D9, Gs11_1, List.mem_cons, true_or, or_true])
theorem gs11_2_0 : ∀ D ∈ Ds0, D.G ∈ Gs11_2 ∨ pc Tx0 D.G.j ≠ pc Y11.T 2 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy11_2) (by decide))
  · exact Or.inl (by simp only [D1, Gs11_2, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy11_2) (by decide))
theorem gs11_2_1 : ∀ D ∈ Ds1, D.G ∈ Gs11_2 ∨ pc Tx1 D.G.j ≠ pc Y11.T 2 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs11_2, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy11_2) (by decide))
theorem gs11_2_2 : ∀ D ∈ Ds2, D.G ∈ Gs11_2 ∨ pc Tx2 D.G.j ≠ pc Y11.T 2 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs11_2, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs11_2, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy11_2) (by decide))
theorem gs11_2_3 : ∀ D ∈ Ds3, D.G ∈ Gs11_2 ∨ pc Tx3 D.G.j ≠ pc Y11.T 2 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs11_2, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy11_2) (by decide))
theorem gs11_3_0 : ∀ D ∈ Ds0, D.G ∈ Gs11_3 ∨ pc Tx0 D.G.j ≠ pc Y11.T 3 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy11_3) (by decide))
  · exact Or.inl (by simp only [D1, Gs11_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy11_3) (by decide))
theorem gs11_3_1 : ∀ D ∈ Ds1, D.G ∈ Gs11_3 ∨ pc Tx1 D.G.j ≠ pc Y11.T 3 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs11_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy11_3) (by decide))
theorem gs11_3_2 : ∀ D ∈ Ds2, D.G ∈ Gs11_3 ∨ pc Tx2 D.G.j ≠ pc Y11.T 3 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs11_3, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs11_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy11_3) (by decide))
theorem gs11_3_3 : ∀ D ∈ Ds3, D.G ∈ Gs11_3 ∨ pc Tx3 D.G.j ≠ pc Y11.T 3 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs11_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy11_3) (by decide))
theorem gs11_4_0 : ∀ D ∈ Ds0, D.G ∈ Gs11_4 ∨ pc Tx0 D.G.j ≠ pc Y11.T 4 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy11_4) (by decide))
  · exact Or.inl (by simp only [D1, Gs11_4, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy11_4) (by decide))
theorem gs11_4_1 : ∀ D ∈ Ds1, D.G ∈ Gs11_4 ∨ pc Tx1 D.G.j ≠ pc Y11.T 4 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs11_4, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy11_4) (by decide))
theorem gs11_4_2 : ∀ D ∈ Ds2, D.G ∈ Gs11_4 ∨ pc Tx2 D.G.j ≠ pc Y11.T 4 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs11_4, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs11_4, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy11_4) (by decide))
theorem gs11_4_3 : ∀ D ∈ Ds3, D.G ∈ Gs11_4 ∨ pc Tx3 D.G.j ≠ pc Y11.T 4 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs11_4, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy11_4) (by decide))
theorem gs11_5_0 : ∀ D ∈ Ds0, D.G ∈ Gs11_5 ∨ pc Tx0 D.G.j ≠ pc Y11.T 5 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy11_5) (by decide))
  · exact Or.inl (by simp only [D1, Gs11_5, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy11_5) (by decide))
theorem gs11_5_1 : ∀ D ∈ Ds1, D.G ∈ Gs11_5 ∨ pc Tx1 D.G.j ≠ pc Y11.T 5 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs11_5, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy11_5) (by decide))
theorem gs11_5_2 : ∀ D ∈ Ds2, D.G ∈ Gs11_5 ∨ pc Tx2 D.G.j ≠ pc Y11.T 5 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs11_5, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs11_5, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy11_5) (by decide))
theorem gs11_5_3 : ∀ D ∈ Ds3, D.G ∈ Gs11_5 ∨ pc Tx3 D.G.j ≠ pc Y11.T 5 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs11_5, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy11_5) (by decide))
theorem gs11_6_0 : ∀ D ∈ Ds0, D.G ∈ Gs11_6 ∨ pc Tx0 D.G.j ≠ pc Y11.T 6 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy11_6) (by decide))
  · exact Or.inl (by simp only [D1, Gs11_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy11_6) (by decide))
theorem gs11_6_1 : ∀ D ∈ Ds1, D.G ∈ Gs11_6 ∨ pc Tx1 D.G.j ≠ pc Y11.T 6 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs11_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy11_6) (by decide))
theorem gs11_6_2 : ∀ D ∈ Ds2, D.G ∈ Gs11_6 ∨ pc Tx2 D.G.j ≠ pc Y11.T 6 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs11_6, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs11_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy11_6) (by decide))
theorem gs11_6_3 : ∀ D ∈ Ds3, D.G ∈ Gs11_6 ∨ pc Tx3 D.G.j ≠ pc Y11.T 6 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs11_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy11_6) (by decide))
theorem gs11_7_0 : ∀ D ∈ Ds0, D.G ∈ Gs11_7 ∨ pc Tx0 D.G.j ≠ pc Y11.T 7 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy11_7) (by decide))
  · exact Or.inl (by simp only [D1, Gs11_7, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy11_7) (by decide))
theorem gs11_7_1 : ∀ D ∈ Ds1, D.G ∈ Gs11_7 ∨ pc Tx1 D.G.j ≠ pc Y11.T 7 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs11_7, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy11_7) (by decide))
theorem gs11_7_2 : ∀ D ∈ Ds2, D.G ∈ Gs11_7 ∨ pc Tx2 D.G.j ≠ pc Y11.T 7 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs11_7, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs11_7, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy11_7) (by decide))
theorem gs11_7_3 : ∀ D ∈ Ds3, D.G ∈ Gs11_7 ∨ pc Tx3 D.G.j ≠ pc Y11.T 7 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs11_7, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy11_7) (by decide))
theorem gs11_8_0 : ∀ D ∈ Ds0, D.G ∈ Gs11_8 ∨ pc Tx0 D.G.j ≠ pc Y11.T 8 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D0, Gs11_8, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy11_8) (by decide))
  · exact Or.inl (by simp only [D2, Gs11_8, List.mem_cons, true_or, or_true])
theorem gs11_8_1 : ∀ D ∈ Ds1, D.G ∈ Gs11_8 ∨ pc Tx1 D.G.j ≠ pc Y11.T 8 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy11_8) (by decide))
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy11_8) (by decide))
theorem gs11_8_2 : ∀ D ∈ Ds2, D.G ∈ Gs11_8 ∨ pc Tx2 D.G.j ≠ pc Y11.T 8 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy11_8) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy11_8) (by decide))
  · exact Or.inl (by simp only [D7, Gs11_8, List.mem_cons, true_or, or_true])
theorem gs11_8_3 : ∀ D ∈ Ds3, D.G ∈ Gs11_8 ∨ pc Tx3 D.G.j ≠ pc Y11.T 8 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy11_8) (by decide))
  · exact Or.inl (by simp only [D9, Gs11_8, List.mem_cons, true_or, or_true])
theorem gs11_9_0 : ∀ D ∈ Ds0, D.G ∈ Gs11_9 ∨ pc Tx0 D.G.j ≠ pc Y11.T 9 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D0, Gs11_9, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy11_9) (by decide))
  · exact Or.inl (by simp only [D2, Gs11_9, List.mem_cons, true_or, or_true])
theorem gs11_9_1 : ∀ D ∈ Ds1, D.G ∈ Gs11_9 ∨ pc Tx1 D.G.j ≠ pc Y11.T 9 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy11_9) (by decide))
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy11_9) (by decide))
theorem gs11_9_2 : ∀ D ∈ Ds2, D.G ∈ Gs11_9 ∨ pc Tx2 D.G.j ≠ pc Y11.T 9 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy11_9) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy11_9) (by decide))
  · exact Or.inl (by simp only [D7, Gs11_9, List.mem_cons, true_or, or_true])
theorem gs11_9_3 : ∀ D ∈ Ds3, D.G ∈ Gs11_9 ∨ pc Tx3 D.G.j ≠ pc Y11.T 9 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy11_9) (by decide))
  · exact Or.inl (by simp only [D9, Gs11_9, List.mem_cons, true_or, or_true])
theorem gs11_10_0 : ∀ D ∈ Ds0, D.G ∈ Gs11_10 ∨ pc Tx0 D.G.j ≠ pc Y11.T 10 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D0, Gs11_10, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy11_10) (by decide))
  · exact Or.inl (by simp only [D2, Gs11_10, List.mem_cons, true_or, or_true])
theorem gs11_10_1 : ∀ D ∈ Ds1, D.G ∈ Gs11_10 ∨ pc Tx1 D.G.j ≠ pc Y11.T 10 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy11_10) (by decide))
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy11_10) (by decide))
theorem gs11_10_2 : ∀ D ∈ Ds2, D.G ∈ Gs11_10 ∨ pc Tx2 D.G.j ≠ pc Y11.T 10 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy11_10) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy11_10) (by decide))
  · exact Or.inl (by simp only [D7, Gs11_10, List.mem_cons, true_or, or_true])
theorem gs11_10_3 : ∀ D ∈ Ds3, D.G ∈ Gs11_10 ∨ pc Tx3 D.G.j ≠ pc Y11.T 10 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy11_10) (by decide))
  · exact Or.inl (by simp only [D9, Gs11_10, List.mem_cons, true_or, or_true])
theorem gs11_11_0 : ∀ D ∈ Ds0, D.G ∈ Gs11_11 ∨ pc Tx0 D.G.j ≠ pc Y11.T 11 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy11_11) (by decide))
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy11_11) (by decide))
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy11_11) (by decide))
theorem gs11_11_1 : ∀ D ∈ Ds1, D.G ∈ Gs11_11 ∨ pc Tx1 D.G.j ≠ pc Y11.T 11 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy11_11) (by decide))
  · exact Or.inl (by simp only [D4, Gs11_11, List.mem_cons, true_or, or_true])
theorem gs11_11_2 : ∀ D ∈ Ds2, D.G ∈ Gs11_11 ∨ pc Tx2 D.G.j ≠ pc Y11.T 11 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy11_11) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy11_11) (by decide))
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy11_11) (by decide))
theorem gs11_11_3 : ∀ D ∈ Ds3, D.G ∈ Gs11_11 ∨ pc Tx3 D.G.j ≠ pc Y11.T 11 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy11_11) (by decide))
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy11_11) (by decide))
theorem hp11 : Y11.p.Prime := by
  show Nat.Prime 524309
  norm_num
theorem co11_0 : ∀ e ∈ rp11, ∀ q FF, Hyp q FF → Lab Y11.T 12 FF id → ∀ σ0, Lab Tx0 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp11, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx0 0 Ds0 okx0 0 (by norm_num) hl11_0 bd11_0 Gs11_0 run11_0 gs11_0_0 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx0 0 Ds0 okx0 1 (by norm_num) hl11_0 bd11_0 Gs11_1 run11_1 gs11_1_0 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx0 0 Ds0 okx0 2 (by norm_num) hl11_0 bd11_0 Gs11_2 run11_2 gs11_2_0 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx0 0 Ds0 okx0 3 (by norm_num) hl11_0 bd11_0 Gs11_3 run11_3 gs11_3_0 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx0 0 Ds0 okx0 4 (by norm_num) hl11_0 bd11_0 Gs11_4 run11_4 gs11_4_0 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx0 0 Ds0 okx0 5 (by norm_num) hl11_0 bd11_0 Gs11_5 run11_5 gs11_5_0 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx0 0 Ds0 okx0 6 (by norm_num) hl11_0 bd11_0 Gs11_6 run11_6 gs11_6_0 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx0 0 Ds0 okx0 7 (by norm_num) hl11_0 bd11_0 Gs11_7 run11_7 gs11_7_0 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx0 0 Ds0 okx0 8 (by norm_num) hl11_0 bd11_0 Gs11_8 run11_8 gs11_8_0 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx0 0 Ds0 okx0 9 (by norm_num) hl11_0 bd11_0 Gs11_9 run11_9 gs11_9_0 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx0 0 Ds0 okx0 10 (by norm_num) hl11_0 bd11_0 Gs11_10 run11_10 gs11_10_0 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx0 0 Ds0 okx0 11 (by norm_num) hl11_0 bd11_0 Gs11_11 run11_11 gs11_11_0 q FF H h1 σ0 h2
theorem co11_1 : ∀ e ∈ rp11, ∀ q FF, Hyp q FF → Lab Y11.T 12 FF id → ∀ σ0, Lab Tx1 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp11, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx1 1 Ds1 okx1 0 (by norm_num) hl11_1 bd11_1 Gs11_0 run11_0 gs11_0_1 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx1 1 Ds1 okx1 1 (by norm_num) hl11_1 bd11_1 Gs11_1 run11_1 gs11_1_1 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx1 1 Ds1 okx1 2 (by norm_num) hl11_1 bd11_1 Gs11_2 run11_2 gs11_2_1 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx1 1 Ds1 okx1 3 (by norm_num) hl11_1 bd11_1 Gs11_3 run11_3 gs11_3_1 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx1 1 Ds1 okx1 4 (by norm_num) hl11_1 bd11_1 Gs11_4 run11_4 gs11_4_1 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx1 1 Ds1 okx1 5 (by norm_num) hl11_1 bd11_1 Gs11_5 run11_5 gs11_5_1 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx1 1 Ds1 okx1 6 (by norm_num) hl11_1 bd11_1 Gs11_6 run11_6 gs11_6_1 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx1 1 Ds1 okx1 7 (by norm_num) hl11_1 bd11_1 Gs11_7 run11_7 gs11_7_1 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx1 1 Ds1 okx1 8 (by norm_num) hl11_1 bd11_1 Gs11_8 run11_8 gs11_8_1 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx1 1 Ds1 okx1 9 (by norm_num) hl11_1 bd11_1 Gs11_9 run11_9 gs11_9_1 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx1 1 Ds1 okx1 10 (by norm_num) hl11_1 bd11_1 Gs11_10 run11_10 gs11_10_1 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx1 1 Ds1 okx1 11 (by norm_num) hl11_1 bd11_1 Gs11_11 run11_11 gs11_11_1 q FF H h1 σ0 h2
theorem co11_2 : ∀ e ∈ rp11, ∀ q FF, Hyp q FF → Lab Y11.T 12 FF id → ∀ σ0, Lab Tx2 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp11, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx2 2 Ds2 okx2 0 (by norm_num) hl11_2 bd11_2 Gs11_0 run11_0 gs11_0_2 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx2 2 Ds2 okx2 1 (by norm_num) hl11_2 bd11_2 Gs11_1 run11_1 gs11_1_2 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx2 2 Ds2 okx2 2 (by norm_num) hl11_2 bd11_2 Gs11_2 run11_2 gs11_2_2 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx2 2 Ds2 okx2 3 (by norm_num) hl11_2 bd11_2 Gs11_3 run11_3 gs11_3_2 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx2 2 Ds2 okx2 4 (by norm_num) hl11_2 bd11_2 Gs11_4 run11_4 gs11_4_2 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx2 2 Ds2 okx2 5 (by norm_num) hl11_2 bd11_2 Gs11_5 run11_5 gs11_5_2 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx2 2 Ds2 okx2 6 (by norm_num) hl11_2 bd11_2 Gs11_6 run11_6 gs11_6_2 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx2 2 Ds2 okx2 7 (by norm_num) hl11_2 bd11_2 Gs11_7 run11_7 gs11_7_2 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx2 2 Ds2 okx2 8 (by norm_num) hl11_2 bd11_2 Gs11_8 run11_8 gs11_8_2 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx2 2 Ds2 okx2 9 (by norm_num) hl11_2 bd11_2 Gs11_9 run11_9 gs11_9_2 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx2 2 Ds2 okx2 10 (by norm_num) hl11_2 bd11_2 Gs11_10 run11_10 gs11_10_2 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx2 2 Ds2 okx2 11 (by norm_num) hl11_2 bd11_2 Gs11_11 run11_11 gs11_11_2 q FF H h1 σ0 h2
theorem co11_3 : ∀ e ∈ rp11, ∀ q FF, Hyp q FF → Lab Y11.T 12 FF id → ∀ σ0, Lab Tx3 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp11, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx3 3 Ds3 okx3 0 (by norm_num) hl11_3 bd11_3 Gs11_0 run11_0 gs11_0_3 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx3 3 Ds3 okx3 1 (by norm_num) hl11_3 bd11_3 Gs11_1 run11_1 gs11_1_3 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx3 3 Ds3 okx3 2 (by norm_num) hl11_3 bd11_3 Gs11_2 run11_2 gs11_2_3 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx3 3 Ds3 okx3 3 (by norm_num) hl11_3 bd11_3 Gs11_3 run11_3 gs11_3_3 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx3 3 Ds3 okx3 4 (by norm_num) hl11_3 bd11_3 Gs11_4 run11_4 gs11_4_3 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx3 3 Ds3 okx3 5 (by norm_num) hl11_3 bd11_3 Gs11_5 run11_5 gs11_5_3 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx3 3 Ds3 okx3 6 (by norm_num) hl11_3 bd11_3 Gs11_6 run11_6 gs11_6_3 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx3 3 Ds3 okx3 7 (by norm_num) hl11_3 bd11_3 Gs11_7 run11_7 gs11_7_3 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx3 3 Ds3 okx3 8 (by norm_num) hl11_3 bd11_3 Gs11_8 run11_8 gs11_8_3 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx3 3 Ds3 okx3 9 (by norm_num) hl11_3 bd11_3 Gs11_9 run11_9 gs11_9_3 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx3 3 Ds3 okx3 10 (by norm_num) hl11_3 bd11_3 Gs11_10 run11_10 gs11_10_3 q FF H h1 σ0 h2
  · exact core Y11 hp11 (by decide +kernel) y11F y11N y11A y11D y11T HL11 Tx3 3 Ds3 okx3 11 (by norm_num) hl11_3 bd11_3 Gs11_11 run11_11 gs11_11_3 q FF H h1 σ0 h2
theorem run12_0 : ∀ w ∈ Y12.sols, ∃ C : XC, C.e = 0 ∧ okXc Y12.p w.2 Y12.T C ∧ big Y12 w.2 C Gs12_0 (hardB HL12 0) = true := by
  have h : Y12.sols.map Prod.snd = [W12_0_0, W12_0_1, W12_0_2] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h
  · rw [h]; exact ⟨C12_0_0, rfl, xc12_0_0, bg12_0_0⟩
  · rw [h]; exact ⟨C12_0_1, rfl, xc12_0_1, bg12_0_1⟩
  · rw [h]; exact ⟨C12_0_2, rfl, xc12_0_2, bg12_0_2⟩
theorem run12_1 : ∀ w ∈ Y12.sols, ∃ C : XC, C.e = 1 ∧ okXc Y12.p w.2 Y12.T C ∧ big Y12 w.2 C Gs12_1 (hardB HL12 1) = true := by
  have h : Y12.sols.map Prod.snd = [W12_1_0, W12_1_1, W12_1_2] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h
  · rw [h]; exact ⟨C12_1_0, rfl, xc12_1_0, bg12_1_0⟩
  · rw [h]; exact ⟨C12_1_1, rfl, xc12_1_1, bg12_1_1⟩
  · rw [h]; exact ⟨C12_1_2, rfl, xc12_1_2, bg12_1_2⟩
theorem run12_2 : ∀ w ∈ Y12.sols, ∃ C : XC, C.e = 2 ∧ okXc Y12.p w.2 Y12.T C ∧ big Y12 w.2 C Gs12_2 (hardB HL12 2) = true := by
  have h : Y12.sols.map Prod.snd = [W12_2_0, W12_2_1, W12_2_2] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h
  · rw [h]; exact ⟨C12_2_0, rfl, xc12_2_0, bg12_2_0⟩
  · rw [h]; exact ⟨C12_2_1, rfl, xc12_2_1, bg12_2_1⟩
  · rw [h]; exact ⟨C12_2_2, rfl, xc12_2_2, bg12_2_2⟩
theorem run12_3 : ∀ w ∈ Y12.sols, ∃ C : XC, C.e = 3 ∧ okXc Y12.p w.2 Y12.T C ∧ big Y12 w.2 C Gs12_3 (hardB HL12 3) = true := by
  have h : Y12.sols.map Prod.snd = [W12_3_0, W12_3_1, W12_3_2] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h
  · rw [h]; exact ⟨C12_3_0, rfl, xc12_3_0, bg12_3_0⟩
  · rw [h]; exact ⟨C12_3_1, rfl, xc12_3_1, bg12_3_1⟩
  · rw [h]; exact ⟨C12_3_2, rfl, xc12_3_2, bg12_3_2⟩
theorem run12_4 : ∀ w ∈ Y12.sols, ∃ C : XC, C.e = 4 ∧ okXc Y12.p w.2 Y12.T C ∧ big Y12 w.2 C Gs12_4 (hardB HL12 4) = true := by
  have h : Y12.sols.map Prod.snd = [W12_4_0, W12_4_1, W12_4_2] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h
  · rw [h]; exact ⟨C12_4_0, rfl, xc12_4_0, bg12_4_0⟩
  · rw [h]; exact ⟨C12_4_1, rfl, xc12_4_1, bg12_4_1⟩
  · rw [h]; exact ⟨C12_4_2, rfl, xc12_4_2, bg12_4_2⟩
theorem run12_5 : ∀ w ∈ Y12.sols, ∃ C : XC, C.e = 5 ∧ okXc Y12.p w.2 Y12.T C ∧ big Y12 w.2 C Gs12_5 (hardB HL12 5) = true := by
  have h : Y12.sols.map Prod.snd = [W12_5_0, W12_5_1, W12_5_2] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h
  · rw [h]; exact ⟨C12_5_0, rfl, xc12_5_0, bg12_5_0⟩
  · rw [h]; exact ⟨C12_5_1, rfl, xc12_5_1, bg12_5_1⟩
  · rw [h]; exact ⟨C12_5_2, rfl, xc12_5_2, bg12_5_2⟩
theorem run12_6 : ∀ w ∈ Y12.sols, ∃ C : XC, C.e = 6 ∧ okXc Y12.p w.2 Y12.T C ∧ big Y12 w.2 C Gs12_6 (hardB HL12 6) = true := by
  have h : Y12.sols.map Prod.snd = [W12_6_0, W12_6_1, W12_6_2] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h
  · rw [h]; exact ⟨C12_6_0, rfl, xc12_6_0, bg12_6_0⟩
  · rw [h]; exact ⟨C12_6_1, rfl, xc12_6_1, bg12_6_1⟩
  · rw [h]; exact ⟨C12_6_2, rfl, xc12_6_2, bg12_6_2⟩
theorem run12_7 : ∀ w ∈ Y12.sols, ∃ C : XC, C.e = 7 ∧ okXc Y12.p w.2 Y12.T C ∧ big Y12 w.2 C Gs12_7 (hardB HL12 7) = true := by
  have h : Y12.sols.map Prod.snd = [W12_7_0, W12_7_1, W12_7_2] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h
  · rw [h]; exact ⟨C12_7_0, rfl, xc12_7_0, bg12_7_0⟩
  · rw [h]; exact ⟨C12_7_1, rfl, xc12_7_1, bg12_7_1⟩
  · rw [h]; exact ⟨C12_7_2, rfl, xc12_7_2, bg12_7_2⟩
theorem run12_8 : ∀ w ∈ Y12.sols, ∃ C : XC, C.e = 8 ∧ okXc Y12.p w.2 Y12.T C ∧ big Y12 w.2 C Gs12_8 (hardB HL12 8) = true := by
  have h : Y12.sols.map Prod.snd = [W12_8_0, W12_8_1, W12_8_2] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h
  · rw [h]; exact ⟨C12_8_0, rfl, xc12_8_0, bg12_8_0⟩
  · rw [h]; exact ⟨C12_8_1, rfl, xc12_8_1, bg12_8_1⟩
  · rw [h]; exact ⟨C12_8_2, rfl, xc12_8_2, bg12_8_2⟩
theorem run12_9 : ∀ w ∈ Y12.sols, ∃ C : XC, C.e = 9 ∧ okXc Y12.p w.2 Y12.T C ∧ big Y12 w.2 C Gs12_9 (hardB HL12 9) = true := by
  have h : Y12.sols.map Prod.snd = [W12_9_0, W12_9_1, W12_9_2] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h
  · rw [h]; exact ⟨C12_9_0, rfl, xc12_9_0, bg12_9_0⟩
  · rw [h]; exact ⟨C12_9_1, rfl, xc12_9_1, bg12_9_1⟩
  · rw [h]; exact ⟨C12_9_2, rfl, xc12_9_2, bg12_9_2⟩
theorem run12_10 : ∀ w ∈ Y12.sols, ∃ C : XC, C.e = 10 ∧ okXc Y12.p w.2 Y12.T C ∧ big Y12 w.2 C Gs12_10 (hardB HL12 10) = true := by
  have h : Y12.sols.map Prod.snd = [W12_10_0, W12_10_1, W12_10_2] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h
  · rw [h]; exact ⟨C12_10_0, rfl, xc12_10_0, bg12_10_0⟩
  · rw [h]; exact ⟨C12_10_1, rfl, xc12_10_1, bg12_10_1⟩
  · rw [h]; exact ⟨C12_10_2, rfl, xc12_10_2, bg12_10_2⟩
theorem run12_11 : ∀ w ∈ Y12.sols, ∃ C : XC, C.e = 11 ∧ okXc Y12.p w.2 Y12.T C ∧ big Y12 w.2 C Gs12_11 (hardB HL12 11) = true := by
  have h : Y12.sols.map Prod.snd = [W12_11_0, W12_11_1, W12_11_2] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h | h
  · rw [h]; exact ⟨C12_11_0, rfl, xc12_11_0, bg12_11_0⟩
  · rw [h]; exact ⟨C12_11_1, rfl, xc12_11_1, bg12_11_1⟩
  · rw [h]; exact ⟨C12_11_2, rfl, xc12_11_2, bg12_11_2⟩
theorem gs12_0_0 : ∀ D ∈ Ds0, D.G ∈ Gs12_0 ∨ pc Tx0 D.G.j ≠ pc Y12.T 0 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy12_0) (by decide))
  · exact Or.inl (by simp only [D1, Gs12_0, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy12_0) (by decide))
theorem gs12_0_1 : ∀ D ∈ Ds1, D.G ∈ Gs12_0 ∨ pc Tx1 D.G.j ≠ pc Y12.T 0 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs12_0, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy12_0) (by decide))
theorem gs12_0_2 : ∀ D ∈ Ds2, D.G ∈ Gs12_0 ∨ pc Tx2 D.G.j ≠ pc Y12.T 0 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs12_0, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs12_0, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy12_0) (by decide))
theorem gs12_0_3 : ∀ D ∈ Ds3, D.G ∈ Gs12_0 ∨ pc Tx3 D.G.j ≠ pc Y12.T 0 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs12_0, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy12_0) (by decide))
theorem gs12_1_0 : ∀ D ∈ Ds0, D.G ∈ Gs12_1 ∨ pc Tx0 D.G.j ≠ pc Y12.T 1 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D0, Gs12_1, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy12_1) (by decide))
  · exact Or.inl (by simp only [D2, Gs12_1, List.mem_cons, true_or, or_true])
theorem gs12_1_1 : ∀ D ∈ Ds1, D.G ∈ Gs12_1 ∨ pc Tx1 D.G.j ≠ pc Y12.T 1 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy12_1) (by decide))
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy12_1) (by decide))
theorem gs12_1_2 : ∀ D ∈ Ds2, D.G ∈ Gs12_1 ∨ pc Tx2 D.G.j ≠ pc Y12.T 1 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy12_1) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy12_1) (by decide))
  · exact Or.inl (by simp only [D7, Gs12_1, List.mem_cons, true_or, or_true])
theorem gs12_1_3 : ∀ D ∈ Ds3, D.G ∈ Gs12_1 ∨ pc Tx3 D.G.j ≠ pc Y12.T 1 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy12_1) (by decide))
  · exact Or.inl (by simp only [D9, Gs12_1, List.mem_cons, true_or, or_true])
theorem gs12_2_0 : ∀ D ∈ Ds0, D.G ∈ Gs12_2 ∨ pc Tx0 D.G.j ≠ pc Y12.T 2 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy12_2) (by decide))
  · exact Or.inl (by simp only [D1, Gs12_2, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy12_2) (by decide))
theorem gs12_2_1 : ∀ D ∈ Ds1, D.G ∈ Gs12_2 ∨ pc Tx1 D.G.j ≠ pc Y12.T 2 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs12_2, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy12_2) (by decide))
theorem gs12_2_2 : ∀ D ∈ Ds2, D.G ∈ Gs12_2 ∨ pc Tx2 D.G.j ≠ pc Y12.T 2 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs12_2, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs12_2, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy12_2) (by decide))
theorem gs12_2_3 : ∀ D ∈ Ds3, D.G ∈ Gs12_2 ∨ pc Tx3 D.G.j ≠ pc Y12.T 2 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs12_2, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy12_2) (by decide))
theorem gs12_3_0 : ∀ D ∈ Ds0, D.G ∈ Gs12_3 ∨ pc Tx0 D.G.j ≠ pc Y12.T 3 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy12_3) (by decide))
  · exact Or.inl (by simp only [D1, Gs12_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy12_3) (by decide))
theorem gs12_3_1 : ∀ D ∈ Ds1, D.G ∈ Gs12_3 ∨ pc Tx1 D.G.j ≠ pc Y12.T 3 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs12_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy12_3) (by decide))
theorem gs12_3_2 : ∀ D ∈ Ds2, D.G ∈ Gs12_3 ∨ pc Tx2 D.G.j ≠ pc Y12.T 3 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs12_3, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs12_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy12_3) (by decide))
theorem gs12_3_3 : ∀ D ∈ Ds3, D.G ∈ Gs12_3 ∨ pc Tx3 D.G.j ≠ pc Y12.T 3 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs12_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy12_3) (by decide))
theorem gs12_4_0 : ∀ D ∈ Ds0, D.G ∈ Gs12_4 ∨ pc Tx0 D.G.j ≠ pc Y12.T 4 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy12_4) (by decide))
  · exact Or.inl (by simp only [D1, Gs12_4, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy12_4) (by decide))
theorem gs12_4_1 : ∀ D ∈ Ds1, D.G ∈ Gs12_4 ∨ pc Tx1 D.G.j ≠ pc Y12.T 4 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs12_4, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy12_4) (by decide))
theorem gs12_4_2 : ∀ D ∈ Ds2, D.G ∈ Gs12_4 ∨ pc Tx2 D.G.j ≠ pc Y12.T 4 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs12_4, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs12_4, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy12_4) (by decide))
theorem gs12_4_3 : ∀ D ∈ Ds3, D.G ∈ Gs12_4 ∨ pc Tx3 D.G.j ≠ pc Y12.T 4 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs12_4, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy12_4) (by decide))
theorem gs12_5_0 : ∀ D ∈ Ds0, D.G ∈ Gs12_5 ∨ pc Tx0 D.G.j ≠ pc Y12.T 5 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy12_5) (by decide))
  · exact Or.inl (by simp only [D1, Gs12_5, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy12_5) (by decide))
theorem gs12_5_1 : ∀ D ∈ Ds1, D.G ∈ Gs12_5 ∨ pc Tx1 D.G.j ≠ pc Y12.T 5 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs12_5, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy12_5) (by decide))
theorem gs12_5_2 : ∀ D ∈ Ds2, D.G ∈ Gs12_5 ∨ pc Tx2 D.G.j ≠ pc Y12.T 5 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs12_5, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs12_5, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy12_5) (by decide))
theorem gs12_5_3 : ∀ D ∈ Ds3, D.G ∈ Gs12_5 ∨ pc Tx3 D.G.j ≠ pc Y12.T 5 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs12_5, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy12_5) (by decide))
theorem gs12_6_0 : ∀ D ∈ Ds0, D.G ∈ Gs12_6 ∨ pc Tx0 D.G.j ≠ pc Y12.T 6 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy12_6) (by decide))
  · exact Or.inl (by simp only [D1, Gs12_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy12_6) (by decide))
theorem gs12_6_1 : ∀ D ∈ Ds1, D.G ∈ Gs12_6 ∨ pc Tx1 D.G.j ≠ pc Y12.T 6 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs12_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy12_6) (by decide))
theorem gs12_6_2 : ∀ D ∈ Ds2, D.G ∈ Gs12_6 ∨ pc Tx2 D.G.j ≠ pc Y12.T 6 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs12_6, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs12_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy12_6) (by decide))
theorem gs12_6_3 : ∀ D ∈ Ds3, D.G ∈ Gs12_6 ∨ pc Tx3 D.G.j ≠ pc Y12.T 6 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs12_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy12_6) (by decide))
theorem gs12_7_0 : ∀ D ∈ Ds0, D.G ∈ Gs12_7 ∨ pc Tx0 D.G.j ≠ pc Y12.T 7 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy12_7) (by decide))
  · exact Or.inl (by simp only [D1, Gs12_7, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy12_7) (by decide))
theorem gs12_7_1 : ∀ D ∈ Ds1, D.G ∈ Gs12_7 ∨ pc Tx1 D.G.j ≠ pc Y12.T 7 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs12_7, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy12_7) (by decide))
theorem gs12_7_2 : ∀ D ∈ Ds2, D.G ∈ Gs12_7 ∨ pc Tx2 D.G.j ≠ pc Y12.T 7 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs12_7, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs12_7, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy12_7) (by decide))
theorem gs12_7_3 : ∀ D ∈ Ds3, D.G ∈ Gs12_7 ∨ pc Tx3 D.G.j ≠ pc Y12.T 7 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs12_7, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy12_7) (by decide))
theorem gs12_8_0 : ∀ D ∈ Ds0, D.G ∈ Gs12_8 ∨ pc Tx0 D.G.j ≠ pc Y12.T 8 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D0, Gs12_8, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy12_8) (by decide))
  · exact Or.inl (by simp only [D2, Gs12_8, List.mem_cons, true_or, or_true])
theorem gs12_8_1 : ∀ D ∈ Ds1, D.G ∈ Gs12_8 ∨ pc Tx1 D.G.j ≠ pc Y12.T 8 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy12_8) (by decide))
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy12_8) (by decide))
theorem gs12_8_2 : ∀ D ∈ Ds2, D.G ∈ Gs12_8 ∨ pc Tx2 D.G.j ≠ pc Y12.T 8 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy12_8) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy12_8) (by decide))
  · exact Or.inl (by simp only [D7, Gs12_8, List.mem_cons, true_or, or_true])
theorem gs12_8_3 : ∀ D ∈ Ds3, D.G ∈ Gs12_8 ∨ pc Tx3 D.G.j ≠ pc Y12.T 8 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy12_8) (by decide))
  · exact Or.inl (by simp only [D9, Gs12_8, List.mem_cons, true_or, or_true])
theorem gs12_9_0 : ∀ D ∈ Ds0, D.G ∈ Gs12_9 ∨ pc Tx0 D.G.j ≠ pc Y12.T 9 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D0, Gs12_9, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy12_9) (by decide))
  · exact Or.inl (by simp only [D2, Gs12_9, List.mem_cons, true_or, or_true])
theorem gs12_9_1 : ∀ D ∈ Ds1, D.G ∈ Gs12_9 ∨ pc Tx1 D.G.j ≠ pc Y12.T 9 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy12_9) (by decide))
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy12_9) (by decide))
theorem gs12_9_2 : ∀ D ∈ Ds2, D.G ∈ Gs12_9 ∨ pc Tx2 D.G.j ≠ pc Y12.T 9 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy12_9) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy12_9) (by decide))
  · exact Or.inl (by simp only [D7, Gs12_9, List.mem_cons, true_or, or_true])
theorem gs12_9_3 : ∀ D ∈ Ds3, D.G ∈ Gs12_9 ∨ pc Tx3 D.G.j ≠ pc Y12.T 9 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy12_9) (by decide))
  · exact Or.inl (by simp only [D9, Gs12_9, List.mem_cons, true_or, or_true])
theorem gs12_10_0 : ∀ D ∈ Ds0, D.G ∈ Gs12_10 ∨ pc Tx0 D.G.j ≠ pc Y12.T 10 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D0, Gs12_10, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy12_10) (by decide))
  · exact Or.inl (by simp only [D2, Gs12_10, List.mem_cons, true_or, or_true])
theorem gs12_10_1 : ∀ D ∈ Ds1, D.G ∈ Gs12_10 ∨ pc Tx1 D.G.j ≠ pc Y12.T 10 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy12_10) (by decide))
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy12_10) (by decide))
theorem gs12_10_2 : ∀ D ∈ Ds2, D.G ∈ Gs12_10 ∨ pc Tx2 D.G.j ≠ pc Y12.T 10 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy12_10) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy12_10) (by decide))
  · exact Or.inl (by simp only [D7, Gs12_10, List.mem_cons, true_or, or_true])
theorem gs12_10_3 : ∀ D ∈ Ds3, D.G ∈ Gs12_10 ∨ pc Tx3 D.G.j ≠ pc Y12.T 10 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy12_10) (by decide))
  · exact Or.inl (by simp only [D9, Gs12_10, List.mem_cons, true_or, or_true])
theorem gs12_11_0 : ∀ D ∈ Ds0, D.G ∈ Gs12_11 ∨ pc Tx0 D.G.j ≠ pc Y12.T 11 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy12_11) (by decide))
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy12_11) (by decide))
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy12_11) (by decide))
theorem gs12_11_1 : ∀ D ∈ Ds1, D.G ∈ Gs12_11 ∨ pc Tx1 D.G.j ≠ pc Y12.T 11 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy12_11) (by decide))
  · exact Or.inl (by simp only [D4, Gs12_11, List.mem_cons, true_or, or_true])
theorem gs12_11_2 : ∀ D ∈ Ds2, D.G ∈ Gs12_11 ∨ pc Tx2 D.G.j ≠ pc Y12.T 11 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy12_11) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy12_11) (by decide))
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy12_11) (by decide))
theorem gs12_11_3 : ∀ D ∈ Ds3, D.G ∈ Gs12_11 ∨ pc Tx3 D.G.j ≠ pc Y12.T 11 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy12_11) (by decide))
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy12_11) (by decide))
theorem hp12 : Y12.p.Prime := by
  show Nat.Prime 524351
  norm_num
theorem co12_0 : ∀ e ∈ rp12, ∀ q FF, Hyp q FF → Lab Y12.T 12 FF id → ∀ σ0, Lab Tx0 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp12, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx0 0 Ds0 okx0 0 (by norm_num) hl12_0 bd12_0 Gs12_0 run12_0 gs12_0_0 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx0 0 Ds0 okx0 1 (by norm_num) hl12_0 bd12_0 Gs12_1 run12_1 gs12_1_0 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx0 0 Ds0 okx0 2 (by norm_num) hl12_0 bd12_0 Gs12_2 run12_2 gs12_2_0 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx0 0 Ds0 okx0 3 (by norm_num) hl12_0 bd12_0 Gs12_3 run12_3 gs12_3_0 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx0 0 Ds0 okx0 4 (by norm_num) hl12_0 bd12_0 Gs12_4 run12_4 gs12_4_0 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx0 0 Ds0 okx0 5 (by norm_num) hl12_0 bd12_0 Gs12_5 run12_5 gs12_5_0 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx0 0 Ds0 okx0 6 (by norm_num) hl12_0 bd12_0 Gs12_6 run12_6 gs12_6_0 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx0 0 Ds0 okx0 7 (by norm_num) hl12_0 bd12_0 Gs12_7 run12_7 gs12_7_0 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx0 0 Ds0 okx0 8 (by norm_num) hl12_0 bd12_0 Gs12_8 run12_8 gs12_8_0 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx0 0 Ds0 okx0 9 (by norm_num) hl12_0 bd12_0 Gs12_9 run12_9 gs12_9_0 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx0 0 Ds0 okx0 10 (by norm_num) hl12_0 bd12_0 Gs12_10 run12_10 gs12_10_0 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx0 0 Ds0 okx0 11 (by norm_num) hl12_0 bd12_0 Gs12_11 run12_11 gs12_11_0 q FF H h1 σ0 h2
theorem co12_1 : ∀ e ∈ rp12, ∀ q FF, Hyp q FF → Lab Y12.T 12 FF id → ∀ σ0, Lab Tx1 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp12, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx1 1 Ds1 okx1 0 (by norm_num) hl12_1 bd12_1 Gs12_0 run12_0 gs12_0_1 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx1 1 Ds1 okx1 1 (by norm_num) hl12_1 bd12_1 Gs12_1 run12_1 gs12_1_1 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx1 1 Ds1 okx1 2 (by norm_num) hl12_1 bd12_1 Gs12_2 run12_2 gs12_2_1 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx1 1 Ds1 okx1 3 (by norm_num) hl12_1 bd12_1 Gs12_3 run12_3 gs12_3_1 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx1 1 Ds1 okx1 4 (by norm_num) hl12_1 bd12_1 Gs12_4 run12_4 gs12_4_1 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx1 1 Ds1 okx1 5 (by norm_num) hl12_1 bd12_1 Gs12_5 run12_5 gs12_5_1 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx1 1 Ds1 okx1 6 (by norm_num) hl12_1 bd12_1 Gs12_6 run12_6 gs12_6_1 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx1 1 Ds1 okx1 7 (by norm_num) hl12_1 bd12_1 Gs12_7 run12_7 gs12_7_1 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx1 1 Ds1 okx1 8 (by norm_num) hl12_1 bd12_1 Gs12_8 run12_8 gs12_8_1 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx1 1 Ds1 okx1 9 (by norm_num) hl12_1 bd12_1 Gs12_9 run12_9 gs12_9_1 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx1 1 Ds1 okx1 10 (by norm_num) hl12_1 bd12_1 Gs12_10 run12_10 gs12_10_1 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx1 1 Ds1 okx1 11 (by norm_num) hl12_1 bd12_1 Gs12_11 run12_11 gs12_11_1 q FF H h1 σ0 h2
theorem co12_2 : ∀ e ∈ rp12, ∀ q FF, Hyp q FF → Lab Y12.T 12 FF id → ∀ σ0, Lab Tx2 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp12, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx2 2 Ds2 okx2 0 (by norm_num) hl12_2 bd12_2 Gs12_0 run12_0 gs12_0_2 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx2 2 Ds2 okx2 1 (by norm_num) hl12_2 bd12_2 Gs12_1 run12_1 gs12_1_2 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx2 2 Ds2 okx2 2 (by norm_num) hl12_2 bd12_2 Gs12_2 run12_2 gs12_2_2 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx2 2 Ds2 okx2 3 (by norm_num) hl12_2 bd12_2 Gs12_3 run12_3 gs12_3_2 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx2 2 Ds2 okx2 4 (by norm_num) hl12_2 bd12_2 Gs12_4 run12_4 gs12_4_2 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx2 2 Ds2 okx2 5 (by norm_num) hl12_2 bd12_2 Gs12_5 run12_5 gs12_5_2 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx2 2 Ds2 okx2 6 (by norm_num) hl12_2 bd12_2 Gs12_6 run12_6 gs12_6_2 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx2 2 Ds2 okx2 7 (by norm_num) hl12_2 bd12_2 Gs12_7 run12_7 gs12_7_2 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx2 2 Ds2 okx2 8 (by norm_num) hl12_2 bd12_2 Gs12_8 run12_8 gs12_8_2 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx2 2 Ds2 okx2 9 (by norm_num) hl12_2 bd12_2 Gs12_9 run12_9 gs12_9_2 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx2 2 Ds2 okx2 10 (by norm_num) hl12_2 bd12_2 Gs12_10 run12_10 gs12_10_2 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx2 2 Ds2 okx2 11 (by norm_num) hl12_2 bd12_2 Gs12_11 run12_11 gs12_11_2 q FF H h1 σ0 h2
theorem co12_3 : ∀ e ∈ rp12, ∀ q FF, Hyp q FF → Lab Y12.T 12 FF id → ∀ σ0, Lab Tx3 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp12, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx3 3 Ds3 okx3 0 (by norm_num) hl12_3 bd12_3 Gs12_0 run12_0 gs12_0_3 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx3 3 Ds3 okx3 1 (by norm_num) hl12_3 bd12_3 Gs12_1 run12_1 gs12_1_3 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx3 3 Ds3 okx3 2 (by norm_num) hl12_3 bd12_3 Gs12_2 run12_2 gs12_2_3 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx3 3 Ds3 okx3 3 (by norm_num) hl12_3 bd12_3 Gs12_3 run12_3 gs12_3_3 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx3 3 Ds3 okx3 4 (by norm_num) hl12_3 bd12_3 Gs12_4 run12_4 gs12_4_3 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx3 3 Ds3 okx3 5 (by norm_num) hl12_3 bd12_3 Gs12_5 run12_5 gs12_5_3 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx3 3 Ds3 okx3 6 (by norm_num) hl12_3 bd12_3 Gs12_6 run12_6 gs12_6_3 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx3 3 Ds3 okx3 7 (by norm_num) hl12_3 bd12_3 Gs12_7 run12_7 gs12_7_3 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx3 3 Ds3 okx3 8 (by norm_num) hl12_3 bd12_3 Gs12_8 run12_8 gs12_8_3 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx3 3 Ds3 okx3 9 (by norm_num) hl12_3 bd12_3 Gs12_9 run12_9 gs12_9_3 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx3 3 Ds3 okx3 10 (by norm_num) hl12_3 bd12_3 Gs12_10 run12_10 gs12_10_3 q FF H h1 σ0 h2
  · exact core Y12 hp12 (by decide +kernel) y12F y12N y12A y12D y12T HL12 Tx3 3 Ds3 okx3 11 (by norm_num) hl12_3 bd12_3 Gs12_11 run12_11 gs12_11_3 q FF H h1 σ0 h2
theorem run13_0 : ∀ w ∈ Y13.sols, ∃ C : XC, C.e = 0 ∧ okXc Y13.p w.2 Y13.T C ∧ big Y13 w.2 C Gs13_0 (hardB HL13 0) = true := by
  have h : Y13.sols.map Prod.snd = [W13_0_0, W13_0_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C13_0_0, rfl, xc13_0_0, bg13_0_0⟩
  · rw [h]; exact ⟨C13_0_1, rfl, xc13_0_1, bg13_0_1⟩
theorem run13_1 : ∀ w ∈ Y13.sols, ∃ C : XC, C.e = 1 ∧ okXc Y13.p w.2 Y13.T C ∧ big Y13 w.2 C Gs13_1 (hardB HL13 1) = true := by
  have h : Y13.sols.map Prod.snd = [W13_1_0, W13_1_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C13_1_0, rfl, xc13_1_0, bg13_1_0⟩
  · rw [h]; exact ⟨C13_1_1, rfl, xc13_1_1, bg13_1_1⟩
theorem run13_2 : ∀ w ∈ Y13.sols, ∃ C : XC, C.e = 2 ∧ okXc Y13.p w.2 Y13.T C ∧ big Y13 w.2 C Gs13_2 (hardB HL13 2) = true := by
  have h : Y13.sols.map Prod.snd = [W13_2_0, W13_2_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C13_2_0, rfl, xc13_2_0, bg13_2_0⟩
  · rw [h]; exact ⟨C13_2_1, rfl, xc13_2_1, bg13_2_1⟩
theorem run13_3 : ∀ w ∈ Y13.sols, ∃ C : XC, C.e = 3 ∧ okXc Y13.p w.2 Y13.T C ∧ big Y13 w.2 C Gs13_3 (hardB HL13 3) = true := by
  have h : Y13.sols.map Prod.snd = [W13_3_0, W13_3_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C13_3_0, rfl, xc13_3_0, bg13_3_0⟩
  · rw [h]; exact ⟨C13_3_1, rfl, xc13_3_1, bg13_3_1⟩
theorem run13_4 : ∀ w ∈ Y13.sols, ∃ C : XC, C.e = 4 ∧ okXc Y13.p w.2 Y13.T C ∧ big Y13 w.2 C Gs13_4 (hardB HL13 4) = true := by
  have h : Y13.sols.map Prod.snd = [W13_4_0, W13_4_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C13_4_0, rfl, xc13_4_0, bg13_4_0⟩
  · rw [h]; exact ⟨C13_4_1, rfl, xc13_4_1, bg13_4_1⟩
theorem run13_5 : ∀ w ∈ Y13.sols, ∃ C : XC, C.e = 5 ∧ okXc Y13.p w.2 Y13.T C ∧ big Y13 w.2 C Gs13_5 (hardB HL13 5) = true := by
  have h : Y13.sols.map Prod.snd = [W13_5_0, W13_5_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C13_5_0, rfl, xc13_5_0, bg13_5_0⟩
  · rw [h]; exact ⟨C13_5_1, rfl, xc13_5_1, bg13_5_1⟩
theorem run13_6 : ∀ w ∈ Y13.sols, ∃ C : XC, C.e = 6 ∧ okXc Y13.p w.2 Y13.T C ∧ big Y13 w.2 C Gs13_6 (hardB HL13 6) = true := by
  have h : Y13.sols.map Prod.snd = [W13_6_0, W13_6_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C13_6_0, rfl, xc13_6_0, bg13_6_0⟩
  · rw [h]; exact ⟨C13_6_1, rfl, xc13_6_1, bg13_6_1⟩
theorem run13_7 : ∀ w ∈ Y13.sols, ∃ C : XC, C.e = 7 ∧ okXc Y13.p w.2 Y13.T C ∧ big Y13 w.2 C Gs13_7 (hardB HL13 7) = true := by
  have h : Y13.sols.map Prod.snd = [W13_7_0, W13_7_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C13_7_0, rfl, xc13_7_0, bg13_7_0⟩
  · rw [h]; exact ⟨C13_7_1, rfl, xc13_7_1, bg13_7_1⟩
theorem run13_8 : ∀ w ∈ Y13.sols, ∃ C : XC, C.e = 8 ∧ okXc Y13.p w.2 Y13.T C ∧ big Y13 w.2 C Gs13_8 (hardB HL13 8) = true := by
  have h : Y13.sols.map Prod.snd = [W13_8_0, W13_8_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C13_8_0, rfl, xc13_8_0, bg13_8_0⟩
  · rw [h]; exact ⟨C13_8_1, rfl, xc13_8_1, bg13_8_1⟩
theorem run13_9 : ∀ w ∈ Y13.sols, ∃ C : XC, C.e = 9 ∧ okXc Y13.p w.2 Y13.T C ∧ big Y13 w.2 C Gs13_9 (hardB HL13 9) = true := by
  have h : Y13.sols.map Prod.snd = [W13_9_0, W13_9_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C13_9_0, rfl, xc13_9_0, bg13_9_0⟩
  · rw [h]; exact ⟨C13_9_1, rfl, xc13_9_1, bg13_9_1⟩
theorem run13_10 : ∀ w ∈ Y13.sols, ∃ C : XC, C.e = 10 ∧ okXc Y13.p w.2 Y13.T C ∧ big Y13 w.2 C Gs13_10 (hardB HL13 10) = true := by
  have h : Y13.sols.map Prod.snd = [W13_10_0, W13_10_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C13_10_0, rfl, xc13_10_0, bg13_10_0⟩
  · rw [h]; exact ⟨C13_10_1, rfl, xc13_10_1, bg13_10_1⟩
theorem run13_11 : ∀ w ∈ Y13.sols, ∃ C : XC, C.e = 11 ∧ okXc Y13.p w.2 Y13.T C ∧ big Y13 w.2 C Gs13_11 (hardB HL13 11) = true := by
  have h : Y13.sols.map Prod.snd = [W13_11_0, W13_11_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C13_11_0, rfl, xc13_11_0, bg13_11_0⟩
  · rw [h]; exact ⟨C13_11_1, rfl, xc13_11_1, bg13_11_1⟩
theorem gs13_0_0 : ∀ D ∈ Ds0, D.G ∈ Gs13_0 ∨ pc Tx0 D.G.j ≠ pc Y13.T 0 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D0, Gs13_0, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy13_0) (by decide))
  · exact Or.inl (by simp only [D2, Gs13_0, List.mem_cons, true_or, or_true])
theorem gs13_0_1 : ∀ D ∈ Ds1, D.G ∈ Gs13_0 ∨ pc Tx1 D.G.j ≠ pc Y13.T 0 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy13_0) (by decide))
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy13_0) (by decide))
theorem gs13_0_2 : ∀ D ∈ Ds2, D.G ∈ Gs13_0 ∨ pc Tx2 D.G.j ≠ pc Y13.T 0 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy13_0) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy13_0) (by decide))
  · exact Or.inl (by simp only [D7, Gs13_0, List.mem_cons, true_or, or_true])
theorem gs13_0_3 : ∀ D ∈ Ds3, D.G ∈ Gs13_0 ∨ pc Tx3 D.G.j ≠ pc Y13.T 0 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy13_0) (by decide))
  · exact Or.inl (by simp only [D9, Gs13_0, List.mem_cons, true_or, or_true])
theorem gs13_1_0 : ∀ D ∈ Ds0, D.G ∈ Gs13_1 ∨ pc Tx0 D.G.j ≠ pc Y13.T 1 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D0, Gs13_1, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy13_1) (by decide))
  · exact Or.inl (by simp only [D2, Gs13_1, List.mem_cons, true_or, or_true])
theorem gs13_1_1 : ∀ D ∈ Ds1, D.G ∈ Gs13_1 ∨ pc Tx1 D.G.j ≠ pc Y13.T 1 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy13_1) (by decide))
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy13_1) (by decide))
theorem gs13_1_2 : ∀ D ∈ Ds2, D.G ∈ Gs13_1 ∨ pc Tx2 D.G.j ≠ pc Y13.T 1 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy13_1) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy13_1) (by decide))
  · exact Or.inl (by simp only [D7, Gs13_1, List.mem_cons, true_or, or_true])
theorem gs13_1_3 : ∀ D ∈ Ds3, D.G ∈ Gs13_1 ∨ pc Tx3 D.G.j ≠ pc Y13.T 1 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy13_1) (by decide))
  · exact Or.inl (by simp only [D9, Gs13_1, List.mem_cons, true_or, or_true])
theorem gs13_2_0 : ∀ D ∈ Ds0, D.G ∈ Gs13_2 ∨ pc Tx0 D.G.j ≠ pc Y13.T 2 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy13_2) (by decide))
  · exact Or.inl (by simp only [D1, Gs13_2, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy13_2) (by decide))
theorem gs13_2_1 : ∀ D ∈ Ds1, D.G ∈ Gs13_2 ∨ pc Tx1 D.G.j ≠ pc Y13.T 2 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs13_2, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy13_2) (by decide))
theorem gs13_2_2 : ∀ D ∈ Ds2, D.G ∈ Gs13_2 ∨ pc Tx2 D.G.j ≠ pc Y13.T 2 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs13_2, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs13_2, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy13_2) (by decide))
theorem gs13_2_3 : ∀ D ∈ Ds3, D.G ∈ Gs13_2 ∨ pc Tx3 D.G.j ≠ pc Y13.T 2 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs13_2, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy13_2) (by decide))
theorem gs13_3_0 : ∀ D ∈ Ds0, D.G ∈ Gs13_3 ∨ pc Tx0 D.G.j ≠ pc Y13.T 3 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy13_3) (by decide))
  · exact Or.inl (by simp only [D1, Gs13_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy13_3) (by decide))
theorem gs13_3_1 : ∀ D ∈ Ds1, D.G ∈ Gs13_3 ∨ pc Tx1 D.G.j ≠ pc Y13.T 3 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs13_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy13_3) (by decide))
theorem gs13_3_2 : ∀ D ∈ Ds2, D.G ∈ Gs13_3 ∨ pc Tx2 D.G.j ≠ pc Y13.T 3 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs13_3, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs13_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy13_3) (by decide))
theorem gs13_3_3 : ∀ D ∈ Ds3, D.G ∈ Gs13_3 ∨ pc Tx3 D.G.j ≠ pc Y13.T 3 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs13_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy13_3) (by decide))
theorem gs13_4_0 : ∀ D ∈ Ds0, D.G ∈ Gs13_4 ∨ pc Tx0 D.G.j ≠ pc Y13.T 4 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy13_4) (by decide))
  · exact Or.inl (by simp only [D1, Gs13_4, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy13_4) (by decide))
theorem gs13_4_1 : ∀ D ∈ Ds1, D.G ∈ Gs13_4 ∨ pc Tx1 D.G.j ≠ pc Y13.T 4 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs13_4, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy13_4) (by decide))
theorem gs13_4_2 : ∀ D ∈ Ds2, D.G ∈ Gs13_4 ∨ pc Tx2 D.G.j ≠ pc Y13.T 4 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs13_4, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs13_4, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy13_4) (by decide))
theorem gs13_4_3 : ∀ D ∈ Ds3, D.G ∈ Gs13_4 ∨ pc Tx3 D.G.j ≠ pc Y13.T 4 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs13_4, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy13_4) (by decide))
theorem gs13_5_0 : ∀ D ∈ Ds0, D.G ∈ Gs13_5 ∨ pc Tx0 D.G.j ≠ pc Y13.T 5 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy13_5) (by decide))
  · exact Or.inl (by simp only [D1, Gs13_5, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy13_5) (by decide))
theorem gs13_5_1 : ∀ D ∈ Ds1, D.G ∈ Gs13_5 ∨ pc Tx1 D.G.j ≠ pc Y13.T 5 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs13_5, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy13_5) (by decide))
theorem gs13_5_2 : ∀ D ∈ Ds2, D.G ∈ Gs13_5 ∨ pc Tx2 D.G.j ≠ pc Y13.T 5 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs13_5, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs13_5, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy13_5) (by decide))
theorem gs13_5_3 : ∀ D ∈ Ds3, D.G ∈ Gs13_5 ∨ pc Tx3 D.G.j ≠ pc Y13.T 5 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs13_5, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy13_5) (by decide))
theorem gs13_6_0 : ∀ D ∈ Ds0, D.G ∈ Gs13_6 ∨ pc Tx0 D.G.j ≠ pc Y13.T 6 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy13_6) (by decide))
  · exact Or.inl (by simp only [D1, Gs13_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy13_6) (by decide))
theorem gs13_6_1 : ∀ D ∈ Ds1, D.G ∈ Gs13_6 ∨ pc Tx1 D.G.j ≠ pc Y13.T 6 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs13_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy13_6) (by decide))
theorem gs13_6_2 : ∀ D ∈ Ds2, D.G ∈ Gs13_6 ∨ pc Tx2 D.G.j ≠ pc Y13.T 6 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs13_6, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs13_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy13_6) (by decide))
theorem gs13_6_3 : ∀ D ∈ Ds3, D.G ∈ Gs13_6 ∨ pc Tx3 D.G.j ≠ pc Y13.T 6 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs13_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy13_6) (by decide))
theorem gs13_7_0 : ∀ D ∈ Ds0, D.G ∈ Gs13_7 ∨ pc Tx0 D.G.j ≠ pc Y13.T 7 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy13_7) (by decide))
  · exact Or.inl (by simp only [D1, Gs13_7, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy13_7) (by decide))
theorem gs13_7_1 : ∀ D ∈ Ds1, D.G ∈ Gs13_7 ∨ pc Tx1 D.G.j ≠ pc Y13.T 7 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs13_7, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy13_7) (by decide))
theorem gs13_7_2 : ∀ D ∈ Ds2, D.G ∈ Gs13_7 ∨ pc Tx2 D.G.j ≠ pc Y13.T 7 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs13_7, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs13_7, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy13_7) (by decide))
theorem gs13_7_3 : ∀ D ∈ Ds3, D.G ∈ Gs13_7 ∨ pc Tx3 D.G.j ≠ pc Y13.T 7 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs13_7, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy13_7) (by decide))
theorem gs13_8_0 : ∀ D ∈ Ds0, D.G ∈ Gs13_8 ∨ pc Tx0 D.G.j ≠ pc Y13.T 8 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy13_8) (by decide))
  · exact Or.inl (by simp only [D1, Gs13_8, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy13_8) (by decide))
theorem gs13_8_1 : ∀ D ∈ Ds1, D.G ∈ Gs13_8 ∨ pc Tx1 D.G.j ≠ pc Y13.T 8 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs13_8, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy13_8) (by decide))
theorem gs13_8_2 : ∀ D ∈ Ds2, D.G ∈ Gs13_8 ∨ pc Tx2 D.G.j ≠ pc Y13.T 8 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs13_8, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs13_8, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy13_8) (by decide))
theorem gs13_8_3 : ∀ D ∈ Ds3, D.G ∈ Gs13_8 ∨ pc Tx3 D.G.j ≠ pc Y13.T 8 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs13_8, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy13_8) (by decide))
theorem gs13_9_0 : ∀ D ∈ Ds0, D.G ∈ Gs13_9 ∨ pc Tx0 D.G.j ≠ pc Y13.T 9 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D0, Gs13_9, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy13_9) (by decide))
  · exact Or.inl (by simp only [D2, Gs13_9, List.mem_cons, true_or, or_true])
theorem gs13_9_1 : ∀ D ∈ Ds1, D.G ∈ Gs13_9 ∨ pc Tx1 D.G.j ≠ pc Y13.T 9 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy13_9) (by decide))
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy13_9) (by decide))
theorem gs13_9_2 : ∀ D ∈ Ds2, D.G ∈ Gs13_9 ∨ pc Tx2 D.G.j ≠ pc Y13.T 9 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy13_9) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy13_9) (by decide))
  · exact Or.inl (by simp only [D7, Gs13_9, List.mem_cons, true_or, or_true])
theorem gs13_9_3 : ∀ D ∈ Ds3, D.G ∈ Gs13_9 ∨ pc Tx3 D.G.j ≠ pc Y13.T 9 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy13_9) (by decide))
  · exact Or.inl (by simp only [D9, Gs13_9, List.mem_cons, true_or, or_true])
theorem gs13_10_0 : ∀ D ∈ Ds0, D.G ∈ Gs13_10 ∨ pc Tx0 D.G.j ≠ pc Y13.T 10 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D0, Gs13_10, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy13_10) (by decide))
  · exact Or.inl (by simp only [D2, Gs13_10, List.mem_cons, true_or, or_true])
theorem gs13_10_1 : ∀ D ∈ Ds1, D.G ∈ Gs13_10 ∨ pc Tx1 D.G.j ≠ pc Y13.T 10 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy13_10) (by decide))
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy13_10) (by decide))
theorem gs13_10_2 : ∀ D ∈ Ds2, D.G ∈ Gs13_10 ∨ pc Tx2 D.G.j ≠ pc Y13.T 10 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy13_10) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy13_10) (by decide))
  · exact Or.inl (by simp only [D7, Gs13_10, List.mem_cons, true_or, or_true])
theorem gs13_10_3 : ∀ D ∈ Ds3, D.G ∈ Gs13_10 ∨ pc Tx3 D.G.j ≠ pc Y13.T 10 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy13_10) (by decide))
  · exact Or.inl (by simp only [D9, Gs13_10, List.mem_cons, true_or, or_true])
theorem gs13_11_0 : ∀ D ∈ Ds0, D.G ∈ Gs13_11 ∨ pc Tx0 D.G.j ≠ pc Y13.T 11 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy13_11) (by decide))
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy13_11) (by decide))
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy13_11) (by decide))
theorem gs13_11_1 : ∀ D ∈ Ds1, D.G ∈ Gs13_11 ∨ pc Tx1 D.G.j ≠ pc Y13.T 11 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy13_11) (by decide))
  · exact Or.inl (by simp only [D4, Gs13_11, List.mem_cons, true_or, or_true])
theorem gs13_11_2 : ∀ D ∈ Ds2, D.G ∈ Gs13_11 ∨ pc Tx2 D.G.j ≠ pc Y13.T 11 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy13_11) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy13_11) (by decide))
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy13_11) (by decide))
theorem gs13_11_3 : ∀ D ∈ Ds3, D.G ∈ Gs13_11 ∨ pc Tx3 D.G.j ≠ pc Y13.T 11 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy13_11) (by decide))
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy13_11) (by decide))
theorem hp13 : Y13.p.Prime := by
  show Nat.Prime 524341
  norm_num
theorem co13_0 : ∀ e ∈ rp13, ∀ q FF, Hyp q FF → Lab Y13.T 12 FF id → ∀ σ0, Lab Tx0 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp13, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx0 0 Ds0 okx0 0 (by norm_num) hl13_0 bd13_0 Gs13_0 run13_0 gs13_0_0 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx0 0 Ds0 okx0 1 (by norm_num) hl13_0 bd13_0 Gs13_1 run13_1 gs13_1_0 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx0 0 Ds0 okx0 2 (by norm_num) hl13_0 bd13_0 Gs13_2 run13_2 gs13_2_0 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx0 0 Ds0 okx0 3 (by norm_num) hl13_0 bd13_0 Gs13_3 run13_3 gs13_3_0 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx0 0 Ds0 okx0 4 (by norm_num) hl13_0 bd13_0 Gs13_4 run13_4 gs13_4_0 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx0 0 Ds0 okx0 5 (by norm_num) hl13_0 bd13_0 Gs13_5 run13_5 gs13_5_0 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx0 0 Ds0 okx0 6 (by norm_num) hl13_0 bd13_0 Gs13_6 run13_6 gs13_6_0 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx0 0 Ds0 okx0 7 (by norm_num) hl13_0 bd13_0 Gs13_7 run13_7 gs13_7_0 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx0 0 Ds0 okx0 8 (by norm_num) hl13_0 bd13_0 Gs13_8 run13_8 gs13_8_0 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx0 0 Ds0 okx0 9 (by norm_num) hl13_0 bd13_0 Gs13_9 run13_9 gs13_9_0 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx0 0 Ds0 okx0 10 (by norm_num) hl13_0 bd13_0 Gs13_10 run13_10 gs13_10_0 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx0 0 Ds0 okx0 11 (by norm_num) hl13_0 bd13_0 Gs13_11 run13_11 gs13_11_0 q FF H h1 σ0 h2
theorem co13_1 : ∀ e ∈ rp13, ∀ q FF, Hyp q FF → Lab Y13.T 12 FF id → ∀ σ0, Lab Tx1 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp13, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx1 1 Ds1 okx1 0 (by norm_num) hl13_1 bd13_1 Gs13_0 run13_0 gs13_0_1 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx1 1 Ds1 okx1 1 (by norm_num) hl13_1 bd13_1 Gs13_1 run13_1 gs13_1_1 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx1 1 Ds1 okx1 2 (by norm_num) hl13_1 bd13_1 Gs13_2 run13_2 gs13_2_1 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx1 1 Ds1 okx1 3 (by norm_num) hl13_1 bd13_1 Gs13_3 run13_3 gs13_3_1 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx1 1 Ds1 okx1 4 (by norm_num) hl13_1 bd13_1 Gs13_4 run13_4 gs13_4_1 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx1 1 Ds1 okx1 5 (by norm_num) hl13_1 bd13_1 Gs13_5 run13_5 gs13_5_1 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx1 1 Ds1 okx1 6 (by norm_num) hl13_1 bd13_1 Gs13_6 run13_6 gs13_6_1 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx1 1 Ds1 okx1 7 (by norm_num) hl13_1 bd13_1 Gs13_7 run13_7 gs13_7_1 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx1 1 Ds1 okx1 8 (by norm_num) hl13_1 bd13_1 Gs13_8 run13_8 gs13_8_1 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx1 1 Ds1 okx1 9 (by norm_num) hl13_1 bd13_1 Gs13_9 run13_9 gs13_9_1 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx1 1 Ds1 okx1 10 (by norm_num) hl13_1 bd13_1 Gs13_10 run13_10 gs13_10_1 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx1 1 Ds1 okx1 11 (by norm_num) hl13_1 bd13_1 Gs13_11 run13_11 gs13_11_1 q FF H h1 σ0 h2
theorem co13_2 : ∀ e ∈ rp13, ∀ q FF, Hyp q FF → Lab Y13.T 12 FF id → ∀ σ0, Lab Tx2 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp13, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx2 2 Ds2 okx2 0 (by norm_num) hl13_2 bd13_2 Gs13_0 run13_0 gs13_0_2 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx2 2 Ds2 okx2 1 (by norm_num) hl13_2 bd13_2 Gs13_1 run13_1 gs13_1_2 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx2 2 Ds2 okx2 2 (by norm_num) hl13_2 bd13_2 Gs13_2 run13_2 gs13_2_2 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx2 2 Ds2 okx2 3 (by norm_num) hl13_2 bd13_2 Gs13_3 run13_3 gs13_3_2 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx2 2 Ds2 okx2 4 (by norm_num) hl13_2 bd13_2 Gs13_4 run13_4 gs13_4_2 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx2 2 Ds2 okx2 5 (by norm_num) hl13_2 bd13_2 Gs13_5 run13_5 gs13_5_2 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx2 2 Ds2 okx2 6 (by norm_num) hl13_2 bd13_2 Gs13_6 run13_6 gs13_6_2 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx2 2 Ds2 okx2 7 (by norm_num) hl13_2 bd13_2 Gs13_7 run13_7 gs13_7_2 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx2 2 Ds2 okx2 8 (by norm_num) hl13_2 bd13_2 Gs13_8 run13_8 gs13_8_2 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx2 2 Ds2 okx2 9 (by norm_num) hl13_2 bd13_2 Gs13_9 run13_9 gs13_9_2 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx2 2 Ds2 okx2 10 (by norm_num) hl13_2 bd13_2 Gs13_10 run13_10 gs13_10_2 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx2 2 Ds2 okx2 11 (by norm_num) hl13_2 bd13_2 Gs13_11 run13_11 gs13_11_2 q FF H h1 σ0 h2
theorem co13_3 : ∀ e ∈ rp13, ∀ q FF, Hyp q FF → Lab Y13.T 12 FF id → ∀ σ0, Lab Tx3 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp13, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx3 3 Ds3 okx3 0 (by norm_num) hl13_3 bd13_3 Gs13_0 run13_0 gs13_0_3 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx3 3 Ds3 okx3 1 (by norm_num) hl13_3 bd13_3 Gs13_1 run13_1 gs13_1_3 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx3 3 Ds3 okx3 2 (by norm_num) hl13_3 bd13_3 Gs13_2 run13_2 gs13_2_3 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx3 3 Ds3 okx3 3 (by norm_num) hl13_3 bd13_3 Gs13_3 run13_3 gs13_3_3 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx3 3 Ds3 okx3 4 (by norm_num) hl13_3 bd13_3 Gs13_4 run13_4 gs13_4_3 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx3 3 Ds3 okx3 5 (by norm_num) hl13_3 bd13_3 Gs13_5 run13_5 gs13_5_3 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx3 3 Ds3 okx3 6 (by norm_num) hl13_3 bd13_3 Gs13_6 run13_6 gs13_6_3 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx3 3 Ds3 okx3 7 (by norm_num) hl13_3 bd13_3 Gs13_7 run13_7 gs13_7_3 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx3 3 Ds3 okx3 8 (by norm_num) hl13_3 bd13_3 Gs13_8 run13_8 gs13_8_3 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx3 3 Ds3 okx3 9 (by norm_num) hl13_3 bd13_3 Gs13_9 run13_9 gs13_9_3 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx3 3 Ds3 okx3 10 (by norm_num) hl13_3 bd13_3 Gs13_10 run13_10 gs13_10_3 q FF H h1 σ0 h2
  · exact core Y13 hp13 (by decide +kernel) y13F y13N y13A y13D y13T HL13 Tx3 3 Ds3 okx3 11 (by norm_num) hl13_3 bd13_3 Gs13_11 run13_11 gs13_11_3 q FF H h1 σ0 h2
theorem run14_0 : ∀ w ∈ Y14.sols, ∃ C : XC, C.e = 0 ∧ okXc Y14.p w.2 Y14.T C ∧ big Y14 w.2 C Gs14_0 (hardB HL14 0) = true := by
  have h : Y14.sols.map Prod.snd = [W14_0_0, W14_0_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C14_0_0, rfl, xc14_0_0, bg14_0_0⟩
  · rw [h]; exact ⟨C14_0_1, rfl, xc14_0_1, bg14_0_1⟩
theorem run14_1 : ∀ w ∈ Y14.sols, ∃ C : XC, C.e = 1 ∧ okXc Y14.p w.2 Y14.T C ∧ big Y14 w.2 C Gs14_1 (hardB HL14 1) = true := by
  have h : Y14.sols.map Prod.snd = [W14_1_0, W14_1_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C14_1_0, rfl, xc14_1_0, bg14_1_0⟩
  · rw [h]; exact ⟨C14_1_1, rfl, xc14_1_1, bg14_1_1⟩
theorem run14_3 : ∀ w ∈ Y14.sols, ∃ C : XC, C.e = 3 ∧ okXc Y14.p w.2 Y14.T C ∧ big Y14 w.2 C Gs14_3 (hardB HL14 3) = true := by
  have h : Y14.sols.map Prod.snd = [W14_3_0, W14_3_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C14_3_0, rfl, xc14_3_0, bg14_3_0⟩
  · rw [h]; exact ⟨C14_3_1, rfl, xc14_3_1, bg14_3_1⟩
theorem run14_10 : ∀ w ∈ Y14.sols, ∃ C : XC, C.e = 10 ∧ okXc Y14.p w.2 Y14.T C ∧ big Y14 w.2 C Gs14_10 (hardB HL14 10) = true := by
  have h : Y14.sols.map Prod.snd = [W14_10_0, W14_10_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C14_10_0, rfl, xc14_10_0, bg14_10_0⟩
  · rw [h]; exact ⟨C14_10_1, rfl, xc14_10_1, bg14_10_1⟩
theorem gs14_0_0 : ∀ D ∈ Ds0, D.G ∈ Gs14_0 ∨ pc Tx0 D.G.j ≠ pc Y14.T 0 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D0, Gs14_0, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy14_0) (by decide))
  · exact Or.inl (by simp only [D2, Gs14_0, List.mem_cons, true_or, or_true])
theorem gs14_0_1 : ∀ D ∈ Ds1, D.G ∈ Gs14_0 ∨ pc Tx1 D.G.j ≠ pc Y14.T 0 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy14_0) (by decide))
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy14_0) (by decide))
theorem gs14_0_2 : ∀ D ∈ Ds2, D.G ∈ Gs14_0 ∨ pc Tx2 D.G.j ≠ pc Y14.T 0 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy14_0) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy14_0) (by decide))
  · exact Or.inl (by simp only [D7, Gs14_0, List.mem_cons, true_or, or_true])
theorem gs14_0_3 : ∀ D ∈ Ds3, D.G ∈ Gs14_0 ∨ pc Tx3 D.G.j ≠ pc Y14.T 0 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy14_0) (by decide))
  · exact Or.inl (by simp only [D9, Gs14_0, List.mem_cons, true_or, or_true])
theorem gs14_1_0 : ∀ D ∈ Ds0, D.G ∈ Gs14_1 ∨ pc Tx0 D.G.j ≠ pc Y14.T 1 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy14_1) (by decide))
  · exact Or.inl (by simp only [D1, Gs14_1, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy14_1) (by decide))
theorem gs14_1_1 : ∀ D ∈ Ds1, D.G ∈ Gs14_1 ∨ pc Tx1 D.G.j ≠ pc Y14.T 1 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs14_1, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy14_1) (by decide))
theorem gs14_1_2 : ∀ D ∈ Ds2, D.G ∈ Gs14_1 ∨ pc Tx2 D.G.j ≠ pc Y14.T 1 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs14_1, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs14_1, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy14_1) (by decide))
theorem gs14_1_3 : ∀ D ∈ Ds3, D.G ∈ Gs14_1 ∨ pc Tx3 D.G.j ≠ pc Y14.T 1 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs14_1, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy14_1) (by decide))
theorem gs14_3_0 : ∀ D ∈ Ds0, D.G ∈ Gs14_3 ∨ pc Tx0 D.G.j ≠ pc Y14.T 3 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy14_3) (by decide))
  · exact Or.inl (by simp only [D1, Gs14_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy14_3) (by decide))
theorem gs14_3_1 : ∀ D ∈ Ds1, D.G ∈ Gs14_3 ∨ pc Tx1 D.G.j ≠ pc Y14.T 3 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs14_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy14_3) (by decide))
theorem gs14_3_2 : ∀ D ∈ Ds2, D.G ∈ Gs14_3 ∨ pc Tx2 D.G.j ≠ pc Y14.T 3 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs14_3, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs14_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy14_3) (by decide))
theorem gs14_3_3 : ∀ D ∈ Ds3, D.G ∈ Gs14_3 ∨ pc Tx3 D.G.j ≠ pc Y14.T 3 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs14_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy14_3) (by decide))
theorem gs14_10_0 : ∀ D ∈ Ds0, D.G ∈ Gs14_10 ∨ pc Tx0 D.G.j ≠ pc Y14.T 10 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy14_10) (by decide))
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy14_10) (by decide))
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy14_10) (by decide))
theorem gs14_10_1 : ∀ D ∈ Ds1, D.G ∈ Gs14_10 ∨ pc Tx1 D.G.j ≠ pc Y14.T 10 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy14_10) (by decide))
  · exact Or.inl (by simp only [D4, Gs14_10, List.mem_cons, true_or, or_true])
theorem gs14_10_2 : ∀ D ∈ Ds2, D.G ∈ Gs14_10 ∨ pc Tx2 D.G.j ≠ pc Y14.T 10 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy14_10) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy14_10) (by decide))
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy14_10) (by decide))
theorem gs14_10_3 : ∀ D ∈ Ds3, D.G ∈ Gs14_10 ∨ pc Tx3 D.G.j ≠ pc Y14.T 10 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy14_10) (by decide))
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy14_10) (by decide))
theorem hp14 : Y14.p.Prime := by
  show Nat.Prime 524309
  norm_num
theorem co14_0 : ∀ e ∈ rp14, ∀ q FF, Hyp q FF → Lab Y14.T 12 FF id → ∀ σ0, Lab Tx0 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp14, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact core Y14 hp14 (by decide +kernel) y14F y14N y14A y14D y14T HL14 Tx0 0 Ds0 okx0 0 (by norm_num) hl14_0 bd14_0 Gs14_0 run14_0 gs14_0_0 q FF H h1 σ0 h2
  · exact core Y14 hp14 (by decide +kernel) y14F y14N y14A y14D y14T HL14 Tx0 0 Ds0 okx0 1 (by norm_num) hl14_0 bd14_0 Gs14_1 run14_1 gs14_1_0 q FF H h1 σ0 h2
  · exact core Y14 hp14 (by decide +kernel) y14F y14N y14A y14D y14T HL14 Tx0 0 Ds0 okx0 3 (by norm_num) hl14_0 bd14_0 Gs14_3 run14_3 gs14_3_0 q FF H h1 σ0 h2
  · exact core Y14 hp14 (by decide +kernel) y14F y14N y14A y14D y14T HL14 Tx0 0 Ds0 okx0 10 (by norm_num) hl14_0 bd14_0 Gs14_10 run14_10 gs14_10_0 q FF H h1 σ0 h2
theorem co14_1 : ∀ e ∈ rp14, ∀ q FF, Hyp q FF → Lab Y14.T 12 FF id → ∀ σ0, Lab Tx1 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp14, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact core Y14 hp14 (by decide +kernel) y14F y14N y14A y14D y14T HL14 Tx1 1 Ds1 okx1 0 (by norm_num) hl14_1 bd14_1 Gs14_0 run14_0 gs14_0_1 q FF H h1 σ0 h2
  · exact core Y14 hp14 (by decide +kernel) y14F y14N y14A y14D y14T HL14 Tx1 1 Ds1 okx1 1 (by norm_num) hl14_1 bd14_1 Gs14_1 run14_1 gs14_1_1 q FF H h1 σ0 h2
  · exact core Y14 hp14 (by decide +kernel) y14F y14N y14A y14D y14T HL14 Tx1 1 Ds1 okx1 3 (by norm_num) hl14_1 bd14_1 Gs14_3 run14_3 gs14_3_1 q FF H h1 σ0 h2
  · exact core Y14 hp14 (by decide +kernel) y14F y14N y14A y14D y14T HL14 Tx1 1 Ds1 okx1 10 (by norm_num) hl14_1 bd14_1 Gs14_10 run14_10 gs14_10_1 q FF H h1 σ0 h2
theorem co14_2 : ∀ e ∈ rp14, ∀ q FF, Hyp q FF → Lab Y14.T 12 FF id → ∀ σ0, Lab Tx2 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp14, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact core Y14 hp14 (by decide +kernel) y14F y14N y14A y14D y14T HL14 Tx2 2 Ds2 okx2 0 (by norm_num) hl14_2 bd14_2 Gs14_0 run14_0 gs14_0_2 q FF H h1 σ0 h2
  · exact core Y14 hp14 (by decide +kernel) y14F y14N y14A y14D y14T HL14 Tx2 2 Ds2 okx2 1 (by norm_num) hl14_2 bd14_2 Gs14_1 run14_1 gs14_1_2 q FF H h1 σ0 h2
  · exact core Y14 hp14 (by decide +kernel) y14F y14N y14A y14D y14T HL14 Tx2 2 Ds2 okx2 3 (by norm_num) hl14_2 bd14_2 Gs14_3 run14_3 gs14_3_2 q FF H h1 σ0 h2
  · exact core Y14 hp14 (by decide +kernel) y14F y14N y14A y14D y14T HL14 Tx2 2 Ds2 okx2 10 (by norm_num) hl14_2 bd14_2 Gs14_10 run14_10 gs14_10_2 q FF H h1 σ0 h2
theorem co14_3 : ∀ e ∈ rp14, ∀ q FF, Hyp q FF → Lab Y14.T 12 FF id → ∀ σ0, Lab Tx3 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp14, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact core Y14 hp14 (by decide +kernel) y14F y14N y14A y14D y14T HL14 Tx3 3 Ds3 okx3 0 (by norm_num) hl14_3 bd14_3 Gs14_0 run14_0 gs14_0_3 q FF H h1 σ0 h2
  · exact core Y14 hp14 (by decide +kernel) y14F y14N y14A y14D y14T HL14 Tx3 3 Ds3 okx3 1 (by norm_num) hl14_3 bd14_3 Gs14_1 run14_1 gs14_1_3 q FF H h1 σ0 h2
  · exact core Y14 hp14 (by decide +kernel) y14F y14N y14A y14D y14T HL14 Tx3 3 Ds3 okx3 3 (by norm_num) hl14_3 bd14_3 Gs14_3 run14_3 gs14_3_3 q FF H h1 σ0 h2
  · exact core Y14 hp14 (by decide +kernel) y14F y14N y14A y14D y14T HL14 Tx3 3 Ds3 okx3 10 (by norm_num) hl14_3 bd14_3 Gs14_10 run14_10 gs14_10_3 q FF H h1 σ0 h2
theorem run15_0 : ∀ w ∈ Y15.sols, ∃ C : XC, C.e = 0 ∧ okXc Y15.p w.2 Y15.T C ∧ big Y15 w.2 C Gs15_0 (hardB HL15 0) = true := by
  have h : Y15.sols.map Prod.snd = [W15_0_0, W15_0_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C15_0_0, rfl, xc15_0_0, bg15_0_0⟩
  · rw [h]; exact ⟨C15_0_1, rfl, xc15_0_1, bg15_0_1⟩
theorem run15_1 : ∀ w ∈ Y15.sols, ∃ C : XC, C.e = 1 ∧ okXc Y15.p w.2 Y15.T C ∧ big Y15 w.2 C Gs15_1 (hardB HL15 1) = true := by
  have h : Y15.sols.map Prod.snd = [W15_1_0, W15_1_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C15_1_0, rfl, xc15_1_0, bg15_1_0⟩
  · rw [h]; exact ⟨C15_1_1, rfl, xc15_1_1, bg15_1_1⟩
theorem run15_2 : ∀ w ∈ Y15.sols, ∃ C : XC, C.e = 2 ∧ okXc Y15.p w.2 Y15.T C ∧ big Y15 w.2 C Gs15_2 (hardB HL15 2) = true := by
  have h : Y15.sols.map Prod.snd = [W15_2_0, W15_2_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C15_2_0, rfl, xc15_2_0, bg15_2_0⟩
  · rw [h]; exact ⟨C15_2_1, rfl, xc15_2_1, bg15_2_1⟩
theorem run15_3 : ∀ w ∈ Y15.sols, ∃ C : XC, C.e = 3 ∧ okXc Y15.p w.2 Y15.T C ∧ big Y15 w.2 C Gs15_3 (hardB HL15 3) = true := by
  have h : Y15.sols.map Prod.snd = [W15_3_0, W15_3_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C15_3_0, rfl, xc15_3_0, bg15_3_0⟩
  · rw [h]; exact ⟨C15_3_1, rfl, xc15_3_1, bg15_3_1⟩
theorem run15_4 : ∀ w ∈ Y15.sols, ∃ C : XC, C.e = 4 ∧ okXc Y15.p w.2 Y15.T C ∧ big Y15 w.2 C Gs15_4 (hardB HL15 4) = true := by
  have h : Y15.sols.map Prod.snd = [W15_4_0, W15_4_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C15_4_0, rfl, xc15_4_0, bg15_4_0⟩
  · rw [h]; exact ⟨C15_4_1, rfl, xc15_4_1, bg15_4_1⟩
theorem run15_5 : ∀ w ∈ Y15.sols, ∃ C : XC, C.e = 5 ∧ okXc Y15.p w.2 Y15.T C ∧ big Y15 w.2 C Gs15_5 (hardB HL15 5) = true := by
  have h : Y15.sols.map Prod.snd = [W15_5_0, W15_5_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C15_5_0, rfl, xc15_5_0, bg15_5_0⟩
  · rw [h]; exact ⟨C15_5_1, rfl, xc15_5_1, bg15_5_1⟩
theorem run15_6 : ∀ w ∈ Y15.sols, ∃ C : XC, C.e = 6 ∧ okXc Y15.p w.2 Y15.T C ∧ big Y15 w.2 C Gs15_6 (hardB HL15 6) = true := by
  have h : Y15.sols.map Prod.snd = [W15_6_0, W15_6_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C15_6_0, rfl, xc15_6_0, bg15_6_0⟩
  · rw [h]; exact ⟨C15_6_1, rfl, xc15_6_1, bg15_6_1⟩
theorem run15_7 : ∀ w ∈ Y15.sols, ∃ C : XC, C.e = 7 ∧ okXc Y15.p w.2 Y15.T C ∧ big Y15 w.2 C Gs15_7 (hardB HL15 7) = true := by
  have h : Y15.sols.map Prod.snd = [W15_7_0, W15_7_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C15_7_0, rfl, xc15_7_0, bg15_7_0⟩
  · rw [h]; exact ⟨C15_7_1, rfl, xc15_7_1, bg15_7_1⟩
theorem run15_8 : ∀ w ∈ Y15.sols, ∃ C : XC, C.e = 8 ∧ okXc Y15.p w.2 Y15.T C ∧ big Y15 w.2 C Gs15_8 (hardB HL15 8) = true := by
  have h : Y15.sols.map Prod.snd = [W15_8_0, W15_8_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C15_8_0, rfl, xc15_8_0, bg15_8_0⟩
  · rw [h]; exact ⟨C15_8_1, rfl, xc15_8_1, bg15_8_1⟩
theorem run15_9 : ∀ w ∈ Y15.sols, ∃ C : XC, C.e = 9 ∧ okXc Y15.p w.2 Y15.T C ∧ big Y15 w.2 C Gs15_9 (hardB HL15 9) = true := by
  have h : Y15.sols.map Prod.snd = [W15_9_0, W15_9_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C15_9_0, rfl, xc15_9_0, bg15_9_0⟩
  · rw [h]; exact ⟨C15_9_1, rfl, xc15_9_1, bg15_9_1⟩
theorem run15_10 : ∀ w ∈ Y15.sols, ∃ C : XC, C.e = 10 ∧ okXc Y15.p w.2 Y15.T C ∧ big Y15 w.2 C Gs15_10 (hardB HL15 10) = true := by
  have h : Y15.sols.map Prod.snd = [W15_10_0, W15_10_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C15_10_0, rfl, xc15_10_0, bg15_10_0⟩
  · rw [h]; exact ⟨C15_10_1, rfl, xc15_10_1, bg15_10_1⟩
theorem run15_11 : ∀ w ∈ Y15.sols, ∃ C : XC, C.e = 11 ∧ okXc Y15.p w.2 Y15.T C ∧ big Y15 w.2 C Gs15_11 (hardB HL15 11) = true := by
  have h : Y15.sols.map Prod.snd = [W15_11_0, W15_11_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C15_11_0, rfl, xc15_11_0, bg15_11_0⟩
  · rw [h]; exact ⟨C15_11_1, rfl, xc15_11_1, bg15_11_1⟩
theorem gs15_0_0 : ∀ D ∈ Ds0, D.G ∈ Gs15_0 ∨ pc Tx0 D.G.j ≠ pc Y15.T 0 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D0, Gs15_0, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy15_0) (by decide))
  · exact Or.inl (by simp only [D2, Gs15_0, List.mem_cons, true_or, or_true])
theorem gs15_0_1 : ∀ D ∈ Ds1, D.G ∈ Gs15_0 ∨ pc Tx1 D.G.j ≠ pc Y15.T 0 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy15_0) (by decide))
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy15_0) (by decide))
theorem gs15_0_2 : ∀ D ∈ Ds2, D.G ∈ Gs15_0 ∨ pc Tx2 D.G.j ≠ pc Y15.T 0 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy15_0) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy15_0) (by decide))
  · exact Or.inl (by simp only [D7, Gs15_0, List.mem_cons, true_or, or_true])
theorem gs15_0_3 : ∀ D ∈ Ds3, D.G ∈ Gs15_0 ∨ pc Tx3 D.G.j ≠ pc Y15.T 0 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy15_0) (by decide))
  · exact Or.inl (by simp only [D9, Gs15_0, List.mem_cons, true_or, or_true])
theorem gs15_1_0 : ∀ D ∈ Ds0, D.G ∈ Gs15_1 ∨ pc Tx0 D.G.j ≠ pc Y15.T 1 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy15_1) (by decide))
  · exact Or.inl (by simp only [D1, Gs15_1, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy15_1) (by decide))
theorem gs15_1_1 : ∀ D ∈ Ds1, D.G ∈ Gs15_1 ∨ pc Tx1 D.G.j ≠ pc Y15.T 1 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs15_1, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy15_1) (by decide))
theorem gs15_1_2 : ∀ D ∈ Ds2, D.G ∈ Gs15_1 ∨ pc Tx2 D.G.j ≠ pc Y15.T 1 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs15_1, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs15_1, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy15_1) (by decide))
theorem gs15_1_3 : ∀ D ∈ Ds3, D.G ∈ Gs15_1 ∨ pc Tx3 D.G.j ≠ pc Y15.T 1 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs15_1, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy15_1) (by decide))
theorem gs15_2_0 : ∀ D ∈ Ds0, D.G ∈ Gs15_2 ∨ pc Tx0 D.G.j ≠ pc Y15.T 2 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy15_2) (by decide))
  · exact Or.inl (by simp only [D1, Gs15_2, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy15_2) (by decide))
theorem gs15_2_1 : ∀ D ∈ Ds1, D.G ∈ Gs15_2 ∨ pc Tx1 D.G.j ≠ pc Y15.T 2 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs15_2, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy15_2) (by decide))
theorem gs15_2_2 : ∀ D ∈ Ds2, D.G ∈ Gs15_2 ∨ pc Tx2 D.G.j ≠ pc Y15.T 2 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs15_2, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs15_2, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy15_2) (by decide))
theorem gs15_2_3 : ∀ D ∈ Ds3, D.G ∈ Gs15_2 ∨ pc Tx3 D.G.j ≠ pc Y15.T 2 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs15_2, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy15_2) (by decide))
theorem gs15_3_0 : ∀ D ∈ Ds0, D.G ∈ Gs15_3 ∨ pc Tx0 D.G.j ≠ pc Y15.T 3 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy15_3) (by decide))
  · exact Or.inl (by simp only [D1, Gs15_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy15_3) (by decide))
theorem gs15_3_1 : ∀ D ∈ Ds1, D.G ∈ Gs15_3 ∨ pc Tx1 D.G.j ≠ pc Y15.T 3 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs15_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy15_3) (by decide))
theorem gs15_3_2 : ∀ D ∈ Ds2, D.G ∈ Gs15_3 ∨ pc Tx2 D.G.j ≠ pc Y15.T 3 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs15_3, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs15_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy15_3) (by decide))
theorem gs15_3_3 : ∀ D ∈ Ds3, D.G ∈ Gs15_3 ∨ pc Tx3 D.G.j ≠ pc Y15.T 3 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs15_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy15_3) (by decide))
theorem gs15_4_0 : ∀ D ∈ Ds0, D.G ∈ Gs15_4 ∨ pc Tx0 D.G.j ≠ pc Y15.T 4 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy15_4) (by decide))
  · exact Or.inl (by simp only [D1, Gs15_4, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy15_4) (by decide))
theorem gs15_4_1 : ∀ D ∈ Ds1, D.G ∈ Gs15_4 ∨ pc Tx1 D.G.j ≠ pc Y15.T 4 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs15_4, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy15_4) (by decide))
theorem gs15_4_2 : ∀ D ∈ Ds2, D.G ∈ Gs15_4 ∨ pc Tx2 D.G.j ≠ pc Y15.T 4 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs15_4, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs15_4, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy15_4) (by decide))
theorem gs15_4_3 : ∀ D ∈ Ds3, D.G ∈ Gs15_4 ∨ pc Tx3 D.G.j ≠ pc Y15.T 4 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs15_4, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy15_4) (by decide))
theorem gs15_5_0 : ∀ D ∈ Ds0, D.G ∈ Gs15_5 ∨ pc Tx0 D.G.j ≠ pc Y15.T 5 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy15_5) (by decide))
  · exact Or.inl (by simp only [D1, Gs15_5, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy15_5) (by decide))
theorem gs15_5_1 : ∀ D ∈ Ds1, D.G ∈ Gs15_5 ∨ pc Tx1 D.G.j ≠ pc Y15.T 5 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs15_5, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy15_5) (by decide))
theorem gs15_5_2 : ∀ D ∈ Ds2, D.G ∈ Gs15_5 ∨ pc Tx2 D.G.j ≠ pc Y15.T 5 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs15_5, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs15_5, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy15_5) (by decide))
theorem gs15_5_3 : ∀ D ∈ Ds3, D.G ∈ Gs15_5 ∨ pc Tx3 D.G.j ≠ pc Y15.T 5 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs15_5, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy15_5) (by decide))
theorem gs15_6_0 : ∀ D ∈ Ds0, D.G ∈ Gs15_6 ∨ pc Tx0 D.G.j ≠ pc Y15.T 6 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy15_6) (by decide))
  · exact Or.inl (by simp only [D1, Gs15_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy15_6) (by decide))
theorem gs15_6_1 : ∀ D ∈ Ds1, D.G ∈ Gs15_6 ∨ pc Tx1 D.G.j ≠ pc Y15.T 6 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs15_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy15_6) (by decide))
theorem gs15_6_2 : ∀ D ∈ Ds2, D.G ∈ Gs15_6 ∨ pc Tx2 D.G.j ≠ pc Y15.T 6 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs15_6, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs15_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy15_6) (by decide))
theorem gs15_6_3 : ∀ D ∈ Ds3, D.G ∈ Gs15_6 ∨ pc Tx3 D.G.j ≠ pc Y15.T 6 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs15_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy15_6) (by decide))
theorem gs15_7_0 : ∀ D ∈ Ds0, D.G ∈ Gs15_7 ∨ pc Tx0 D.G.j ≠ pc Y15.T 7 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy15_7) (by decide))
  · exact Or.inl (by simp only [D1, Gs15_7, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy15_7) (by decide))
theorem gs15_7_1 : ∀ D ∈ Ds1, D.G ∈ Gs15_7 ∨ pc Tx1 D.G.j ≠ pc Y15.T 7 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs15_7, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy15_7) (by decide))
theorem gs15_7_2 : ∀ D ∈ Ds2, D.G ∈ Gs15_7 ∨ pc Tx2 D.G.j ≠ pc Y15.T 7 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs15_7, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs15_7, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy15_7) (by decide))
theorem gs15_7_3 : ∀ D ∈ Ds3, D.G ∈ Gs15_7 ∨ pc Tx3 D.G.j ≠ pc Y15.T 7 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs15_7, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy15_7) (by decide))
theorem gs15_8_0 : ∀ D ∈ Ds0, D.G ∈ Gs15_8 ∨ pc Tx0 D.G.j ≠ pc Y15.T 8 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy15_8) (by decide))
  · exact Or.inl (by simp only [D1, Gs15_8, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy15_8) (by decide))
theorem gs15_8_1 : ∀ D ∈ Ds1, D.G ∈ Gs15_8 ∨ pc Tx1 D.G.j ≠ pc Y15.T 8 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs15_8, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy15_8) (by decide))
theorem gs15_8_2 : ∀ D ∈ Ds2, D.G ∈ Gs15_8 ∨ pc Tx2 D.G.j ≠ pc Y15.T 8 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs15_8, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs15_8, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy15_8) (by decide))
theorem gs15_8_3 : ∀ D ∈ Ds3, D.G ∈ Gs15_8 ∨ pc Tx3 D.G.j ≠ pc Y15.T 8 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs15_8, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy15_8) (by decide))
theorem gs15_9_0 : ∀ D ∈ Ds0, D.G ∈ Gs15_9 ∨ pc Tx0 D.G.j ≠ pc Y15.T 9 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D0, Gs15_9, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy15_9) (by decide))
  · exact Or.inl (by simp only [D2, Gs15_9, List.mem_cons, true_or, or_true])
theorem gs15_9_1 : ∀ D ∈ Ds1, D.G ∈ Gs15_9 ∨ pc Tx1 D.G.j ≠ pc Y15.T 9 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy15_9) (by decide))
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy15_9) (by decide))
theorem gs15_9_2 : ∀ D ∈ Ds2, D.G ∈ Gs15_9 ∨ pc Tx2 D.G.j ≠ pc Y15.T 9 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy15_9) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy15_9) (by decide))
  · exact Or.inl (by simp only [D7, Gs15_9, List.mem_cons, true_or, or_true])
theorem gs15_9_3 : ∀ D ∈ Ds3, D.G ∈ Gs15_9 ∨ pc Tx3 D.G.j ≠ pc Y15.T 9 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy15_9) (by decide))
  · exact Or.inl (by simp only [D9, Gs15_9, List.mem_cons, true_or, or_true])
theorem gs15_10_0 : ∀ D ∈ Ds0, D.G ∈ Gs15_10 ∨ pc Tx0 D.G.j ≠ pc Y15.T 10 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D0, Gs15_10, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy15_10) (by decide))
  · exact Or.inl (by simp only [D2, Gs15_10, List.mem_cons, true_or, or_true])
theorem gs15_10_1 : ∀ D ∈ Ds1, D.G ∈ Gs15_10 ∨ pc Tx1 D.G.j ≠ pc Y15.T 10 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy15_10) (by decide))
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy15_10) (by decide))
theorem gs15_10_2 : ∀ D ∈ Ds2, D.G ∈ Gs15_10 ∨ pc Tx2 D.G.j ≠ pc Y15.T 10 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy15_10) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy15_10) (by decide))
  · exact Or.inl (by simp only [D7, Gs15_10, List.mem_cons, true_or, or_true])
theorem gs15_10_3 : ∀ D ∈ Ds3, D.G ∈ Gs15_10 ∨ pc Tx3 D.G.j ≠ pc Y15.T 10 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy15_10) (by decide))
  · exact Or.inl (by simp only [D9, Gs15_10, List.mem_cons, true_or, or_true])
theorem gs15_11_0 : ∀ D ∈ Ds0, D.G ∈ Gs15_11 ∨ pc Tx0 D.G.j ≠ pc Y15.T 11 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy15_11) (by decide))
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy15_11) (by decide))
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy15_11) (by decide))
theorem gs15_11_1 : ∀ D ∈ Ds1, D.G ∈ Gs15_11 ∨ pc Tx1 D.G.j ≠ pc Y15.T 11 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy15_11) (by decide))
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy15_11) (by decide))
theorem gs15_11_2 : ∀ D ∈ Ds2, D.G ∈ Gs15_11 ∨ pc Tx2 D.G.j ≠ pc Y15.T 11 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy15_11) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy15_11) (by decide))
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy15_11) (by decide))
theorem gs15_11_3 : ∀ D ∈ Ds3, D.G ∈ Gs15_11 ∨ pc Tx3 D.G.j ≠ pc Y15.T 11 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy15_11) (by decide))
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy15_11) (by decide))
theorem hp15 : Y15.p.Prime := by
  show Nat.Prime 524309
  norm_num
theorem co15_0 : ∀ e ∈ rp15, ∀ q FF, Hyp q FF → Lab Y15.T 12 FF id → ∀ σ0, Lab Tx0 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp15, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx0 0 Ds0 okx0 0 (by norm_num) hl15_0 bd15_0 Gs15_0 run15_0 gs15_0_0 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx0 0 Ds0 okx0 1 (by norm_num) hl15_0 bd15_0 Gs15_1 run15_1 gs15_1_0 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx0 0 Ds0 okx0 2 (by norm_num) hl15_0 bd15_0 Gs15_2 run15_2 gs15_2_0 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx0 0 Ds0 okx0 3 (by norm_num) hl15_0 bd15_0 Gs15_3 run15_3 gs15_3_0 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx0 0 Ds0 okx0 4 (by norm_num) hl15_0 bd15_0 Gs15_4 run15_4 gs15_4_0 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx0 0 Ds0 okx0 5 (by norm_num) hl15_0 bd15_0 Gs15_5 run15_5 gs15_5_0 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx0 0 Ds0 okx0 6 (by norm_num) hl15_0 bd15_0 Gs15_6 run15_6 gs15_6_0 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx0 0 Ds0 okx0 7 (by norm_num) hl15_0 bd15_0 Gs15_7 run15_7 gs15_7_0 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx0 0 Ds0 okx0 8 (by norm_num) hl15_0 bd15_0 Gs15_8 run15_8 gs15_8_0 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx0 0 Ds0 okx0 9 (by norm_num) hl15_0 bd15_0 Gs15_9 run15_9 gs15_9_0 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx0 0 Ds0 okx0 10 (by norm_num) hl15_0 bd15_0 Gs15_10 run15_10 gs15_10_0 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx0 0 Ds0 okx0 11 (by norm_num) hl15_0 bd15_0 Gs15_11 run15_11 gs15_11_0 q FF H h1 σ0 h2
theorem co15_1 : ∀ e ∈ rp15, ∀ q FF, Hyp q FF → Lab Y15.T 12 FF id → ∀ σ0, Lab Tx1 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp15, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx1 1 Ds1 okx1 0 (by norm_num) hl15_1 bd15_1 Gs15_0 run15_0 gs15_0_1 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx1 1 Ds1 okx1 1 (by norm_num) hl15_1 bd15_1 Gs15_1 run15_1 gs15_1_1 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx1 1 Ds1 okx1 2 (by norm_num) hl15_1 bd15_1 Gs15_2 run15_2 gs15_2_1 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx1 1 Ds1 okx1 3 (by norm_num) hl15_1 bd15_1 Gs15_3 run15_3 gs15_3_1 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx1 1 Ds1 okx1 4 (by norm_num) hl15_1 bd15_1 Gs15_4 run15_4 gs15_4_1 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx1 1 Ds1 okx1 5 (by norm_num) hl15_1 bd15_1 Gs15_5 run15_5 gs15_5_1 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx1 1 Ds1 okx1 6 (by norm_num) hl15_1 bd15_1 Gs15_6 run15_6 gs15_6_1 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx1 1 Ds1 okx1 7 (by norm_num) hl15_1 bd15_1 Gs15_7 run15_7 gs15_7_1 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx1 1 Ds1 okx1 8 (by norm_num) hl15_1 bd15_1 Gs15_8 run15_8 gs15_8_1 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx1 1 Ds1 okx1 9 (by norm_num) hl15_1 bd15_1 Gs15_9 run15_9 gs15_9_1 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx1 1 Ds1 okx1 10 (by norm_num) hl15_1 bd15_1 Gs15_10 run15_10 gs15_10_1 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx1 1 Ds1 okx1 11 (by norm_num) hl15_1 bd15_1 Gs15_11 run15_11 gs15_11_1 q FF H h1 σ0 h2
theorem co15_2 : ∀ e ∈ rp15, ∀ q FF, Hyp q FF → Lab Y15.T 12 FF id → ∀ σ0, Lab Tx2 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp15, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx2 2 Ds2 okx2 0 (by norm_num) hl15_2 bd15_2 Gs15_0 run15_0 gs15_0_2 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx2 2 Ds2 okx2 1 (by norm_num) hl15_2 bd15_2 Gs15_1 run15_1 gs15_1_2 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx2 2 Ds2 okx2 2 (by norm_num) hl15_2 bd15_2 Gs15_2 run15_2 gs15_2_2 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx2 2 Ds2 okx2 3 (by norm_num) hl15_2 bd15_2 Gs15_3 run15_3 gs15_3_2 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx2 2 Ds2 okx2 4 (by norm_num) hl15_2 bd15_2 Gs15_4 run15_4 gs15_4_2 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx2 2 Ds2 okx2 5 (by norm_num) hl15_2 bd15_2 Gs15_5 run15_5 gs15_5_2 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx2 2 Ds2 okx2 6 (by norm_num) hl15_2 bd15_2 Gs15_6 run15_6 gs15_6_2 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx2 2 Ds2 okx2 7 (by norm_num) hl15_2 bd15_2 Gs15_7 run15_7 gs15_7_2 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx2 2 Ds2 okx2 8 (by norm_num) hl15_2 bd15_2 Gs15_8 run15_8 gs15_8_2 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx2 2 Ds2 okx2 9 (by norm_num) hl15_2 bd15_2 Gs15_9 run15_9 gs15_9_2 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx2 2 Ds2 okx2 10 (by norm_num) hl15_2 bd15_2 Gs15_10 run15_10 gs15_10_2 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx2 2 Ds2 okx2 11 (by norm_num) hl15_2 bd15_2 Gs15_11 run15_11 gs15_11_2 q FF H h1 σ0 h2
theorem co15_3 : ∀ e ∈ rp15, ∀ q FF, Hyp q FF → Lab Y15.T 12 FF id → ∀ σ0, Lab Tx3 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp15, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx3 3 Ds3 okx3 0 (by norm_num) hl15_3 bd15_3 Gs15_0 run15_0 gs15_0_3 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx3 3 Ds3 okx3 1 (by norm_num) hl15_3 bd15_3 Gs15_1 run15_1 gs15_1_3 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx3 3 Ds3 okx3 2 (by norm_num) hl15_3 bd15_3 Gs15_2 run15_2 gs15_2_3 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx3 3 Ds3 okx3 3 (by norm_num) hl15_3 bd15_3 Gs15_3 run15_3 gs15_3_3 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx3 3 Ds3 okx3 4 (by norm_num) hl15_3 bd15_3 Gs15_4 run15_4 gs15_4_3 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx3 3 Ds3 okx3 5 (by norm_num) hl15_3 bd15_3 Gs15_5 run15_5 gs15_5_3 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx3 3 Ds3 okx3 6 (by norm_num) hl15_3 bd15_3 Gs15_6 run15_6 gs15_6_3 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx3 3 Ds3 okx3 7 (by norm_num) hl15_3 bd15_3 Gs15_7 run15_7 gs15_7_3 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx3 3 Ds3 okx3 8 (by norm_num) hl15_3 bd15_3 Gs15_8 run15_8 gs15_8_3 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx3 3 Ds3 okx3 9 (by norm_num) hl15_3 bd15_3 Gs15_9 run15_9 gs15_9_3 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx3 3 Ds3 okx3 10 (by norm_num) hl15_3 bd15_3 Gs15_10 run15_10 gs15_10_3 q FF H h1 σ0 h2
  · exact core Y15 hp15 (by decide +kernel) y15F y15N y15A y15D y15T HL15 Tx3 3 Ds3 okx3 11 (by norm_num) hl15_3 bd15_3 Gs15_11 run15_11 gs15_11_3 q FF H h1 σ0 h2
theorem run16_0 : ∀ w ∈ Y16.sols, ∃ C : XC, C.e = 0 ∧ okXc Y16.p w.2 Y16.T C ∧ big Y16 w.2 C Gs16_0 (hardB HL16 0) = true := by
  have h : Y16.sols.map Prod.snd = [W16_0_0, W16_0_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C16_0_0, rfl, xc16_0_0, bg16_0_0⟩
  · rw [h]; exact ⟨C16_0_1, rfl, xc16_0_1, bg16_0_1⟩
theorem run16_2 : ∀ w ∈ Y16.sols, ∃ C : XC, C.e = 2 ∧ okXc Y16.p w.2 Y16.T C ∧ big Y16 w.2 C Gs16_2 (hardB HL16 2) = true := by
  have h : Y16.sols.map Prod.snd = [W16_2_0, W16_2_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C16_2_0, rfl, xc16_2_0, bg16_2_0⟩
  · rw [h]; exact ⟨C16_2_1, rfl, xc16_2_1, bg16_2_1⟩
theorem run16_3 : ∀ w ∈ Y16.sols, ∃ C : XC, C.e = 3 ∧ okXc Y16.p w.2 Y16.T C ∧ big Y16 w.2 C Gs16_3 (hardB HL16 3) = true := by
  have h : Y16.sols.map Prod.snd = [W16_3_0, W16_3_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C16_3_0, rfl, xc16_3_0, bg16_3_0⟩
  · rw [h]; exact ⟨C16_3_1, rfl, xc16_3_1, bg16_3_1⟩
theorem run16_6 : ∀ w ∈ Y16.sols, ∃ C : XC, C.e = 6 ∧ okXc Y16.p w.2 Y16.T C ∧ big Y16 w.2 C Gs16_6 (hardB HL16 6) = true := by
  have h : Y16.sols.map Prod.snd = [W16_6_0, W16_6_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C16_6_0, rfl, xc16_6_0, bg16_6_0⟩
  · rw [h]; exact ⟨C16_6_1, rfl, xc16_6_1, bg16_6_1⟩
theorem run16_7 : ∀ w ∈ Y16.sols, ∃ C : XC, C.e = 7 ∧ okXc Y16.p w.2 Y16.T C ∧ big Y16 w.2 C Gs16_7 (hardB HL16 7) = true := by
  have h : Y16.sols.map Prod.snd = [W16_7_0, W16_7_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C16_7_0, rfl, xc16_7_0, bg16_7_0⟩
  · rw [h]; exact ⟨C16_7_1, rfl, xc16_7_1, bg16_7_1⟩
theorem run16_9 : ∀ w ∈ Y16.sols, ∃ C : XC, C.e = 9 ∧ okXc Y16.p w.2 Y16.T C ∧ big Y16 w.2 C Gs16_9 (hardB HL16 9) = true := by
  have h : Y16.sols.map Prod.snd = [W16_9_0, W16_9_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C16_9_0, rfl, xc16_9_0, bg16_9_0⟩
  · rw [h]; exact ⟨C16_9_1, rfl, xc16_9_1, bg16_9_1⟩
theorem run16_11 : ∀ w ∈ Y16.sols, ∃ C : XC, C.e = 11 ∧ okXc Y16.p w.2 Y16.T C ∧ big Y16 w.2 C Gs16_11 (hardB HL16 11) = true := by
  have h : Y16.sols.map Prod.snd = [W16_11_0, W16_11_1] := by decide +kernel
  intro w hw
  have hw2 := List.mem_map_of_mem (f := Prod.snd) hw
  rw [h] at hw2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
  rcases hw2 with h | h
  · rw [h]; exact ⟨C16_11_0, rfl, xc16_11_0, bg16_11_0⟩
  · rw [h]; exact ⟨C16_11_1, rfl, xc16_11_1, bg16_11_1⟩
theorem gs16_0_0 : ∀ D ∈ Ds0, D.G ∈ Gs16_0 ∨ pc Tx0 D.G.j ≠ pc Y16.T 0 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy16_0) (by decide))
  · exact Or.inl (by simp only [D1, Gs16_0, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy16_0) (by decide))
theorem gs16_0_1 : ∀ D ∈ Ds1, D.G ∈ Gs16_0 ∨ pc Tx1 D.G.j ≠ pc Y16.T 0 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs16_0, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy16_0) (by decide))
theorem gs16_0_2 : ∀ D ∈ Ds2, D.G ∈ Gs16_0 ∨ pc Tx2 D.G.j ≠ pc Y16.T 0 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs16_0, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs16_0, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy16_0) (by decide))
theorem gs16_0_3 : ∀ D ∈ Ds3, D.G ∈ Gs16_0 ∨ pc Tx3 D.G.j ≠ pc Y16.T 0 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs16_0, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy16_0) (by decide))
theorem gs16_2_0 : ∀ D ∈ Ds0, D.G ∈ Gs16_2 ∨ pc Tx0 D.G.j ≠ pc Y16.T 2 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy16_2) (by decide))
  · exact Or.inl (by simp only [D1, Gs16_2, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy16_2) (by decide))
theorem gs16_2_1 : ∀ D ∈ Ds1, D.G ∈ Gs16_2 ∨ pc Tx1 D.G.j ≠ pc Y16.T 2 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs16_2, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy16_2) (by decide))
theorem gs16_2_2 : ∀ D ∈ Ds2, D.G ∈ Gs16_2 ∨ pc Tx2 D.G.j ≠ pc Y16.T 2 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs16_2, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs16_2, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy16_2) (by decide))
theorem gs16_2_3 : ∀ D ∈ Ds3, D.G ∈ Gs16_2 ∨ pc Tx3 D.G.j ≠ pc Y16.T 2 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs16_2, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy16_2) (by decide))
theorem gs16_3_0 : ∀ D ∈ Ds0, D.G ∈ Gs16_3 ∨ pc Tx0 D.G.j ≠ pc Y16.T 3 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy16_3) (by decide))
  · exact Or.inl (by simp only [D1, Gs16_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy16_3) (by decide))
theorem gs16_3_1 : ∀ D ∈ Ds1, D.G ∈ Gs16_3 ∨ pc Tx1 D.G.j ≠ pc Y16.T 3 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs16_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy16_3) (by decide))
theorem gs16_3_2 : ∀ D ∈ Ds2, D.G ∈ Gs16_3 ∨ pc Tx2 D.G.j ≠ pc Y16.T 3 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs16_3, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs16_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy16_3) (by decide))
theorem gs16_3_3 : ∀ D ∈ Ds3, D.G ∈ Gs16_3 ∨ pc Tx3 D.G.j ≠ pc Y16.T 3 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs16_3, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy16_3) (by decide))
theorem gs16_6_0 : ∀ D ∈ Ds0, D.G ∈ Gs16_6 ∨ pc Tx0 D.G.j ≠ pc Y16.T 6 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy16_6) (by decide))
  · exact Or.inl (by simp only [D1, Gs16_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy16_6) (by decide))
theorem gs16_6_1 : ∀ D ∈ Ds1, D.G ∈ Gs16_6 ∨ pc Tx1 D.G.j ≠ pc Y16.T 6 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs16_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy16_6) (by decide))
theorem gs16_6_2 : ∀ D ∈ Ds2, D.G ∈ Gs16_6 ∨ pc Tx2 D.G.j ≠ pc Y16.T 6 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs16_6, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs16_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy16_6) (by decide))
theorem gs16_6_3 : ∀ D ∈ Ds3, D.G ∈ Gs16_6 ∨ pc Tx3 D.G.j ≠ pc Y16.T 6 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs16_6, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy16_6) (by decide))
theorem gs16_7_0 : ∀ D ∈ Ds0, D.G ∈ Gs16_7 ∨ pc Tx0 D.G.j ≠ pc Y16.T 7 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx0.symm.trans h).trans pcy16_7) (by decide))
  · exact Or.inl (by simp only [D1, Gs16_7, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx2.symm.trans h).trans pcy16_7) (by decide))
theorem gs16_7_1 : ∀ D ∈ Ds1, D.G ∈ Gs16_7 ∨ pc Tx1 D.G.j ≠ pc Y16.T 7 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D3, Gs16_7, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy16_7) (by decide))
theorem gs16_7_2 : ∀ D ∈ Ds2, D.G ∈ Gs16_7 ∨ pc Tx2 D.G.j ≠ pc Y16.T 7 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D5, Gs16_7, List.mem_cons, true_or, or_true])
  · exact Or.inl (by simp only [D6, Gs16_7, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx7.symm.trans h).trans pcy16_7) (by decide))
theorem gs16_7_3 : ∀ D ∈ Ds3, D.G ∈ Gs16_7 ∨ pc Tx3 D.G.j ≠ pc Y16.T 7 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inl (by simp only [D8, Gs16_7, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx9.symm.trans h).trans pcy16_7) (by decide))
theorem gs16_9_0 : ∀ D ∈ Ds0, D.G ∈ Gs16_9 ∨ pc Tx0 D.G.j ≠ pc Y16.T 9 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D0, Gs16_9, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy16_9) (by decide))
  · exact Or.inl (by simp only [D2, Gs16_9, List.mem_cons, true_or, or_true])
theorem gs16_9_1 : ∀ D ∈ Ds1, D.G ∈ Gs16_9 ∨ pc Tx1 D.G.j ≠ pc Y16.T 9 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy16_9) (by decide))
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy16_9) (by decide))
theorem gs16_9_2 : ∀ D ∈ Ds2, D.G ∈ Gs16_9 ∨ pc Tx2 D.G.j ≠ pc Y16.T 9 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy16_9) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy16_9) (by decide))
  · exact Or.inl (by simp only [D7, Gs16_9, List.mem_cons, true_or, or_true])
theorem gs16_9_3 : ∀ D ∈ Ds3, D.G ∈ Gs16_9 ∨ pc Tx3 D.G.j ≠ pc Y16.T 9 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy16_9) (by decide))
  · exact Or.inl (by simp only [D9, Gs16_9, List.mem_cons, true_or, or_true])
theorem gs16_11_0 : ∀ D ∈ Ds0, D.G ∈ Gs16_11 ∨ pc Tx0 D.G.j ≠ pc Y16.T 11 := by
  intro D hD
  simp only [Ds0, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl (by simp only [D0, Gs16_11, List.mem_cons, true_or, or_true])
  · exact Or.inr (fun h => absurd ((pcx1.symm.trans h).trans pcy16_11) (by decide))
  · exact Or.inl (by simp only [D2, Gs16_11, List.mem_cons, true_or, or_true])
theorem gs16_11_1 : ∀ D ∈ Ds1, D.G ∈ Gs16_11 ∨ pc Tx1 D.G.j ≠ pc Y16.T 11 := by
  intro D hD
  simp only [Ds1, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx3.symm.trans h).trans pcy16_11) (by decide))
  · exact Or.inr (fun h => absurd ((pcx4.symm.trans h).trans pcy16_11) (by decide))
theorem gs16_11_2 : ∀ D ∈ Ds2, D.G ∈ Gs16_11 ∨ pc Tx2 D.G.j ≠ pc Y16.T 11 := by
  intro D hD
  simp only [Ds2, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx5.symm.trans h).trans pcy16_11) (by decide))
  · exact Or.inr (fun h => absurd ((pcx6.symm.trans h).trans pcy16_11) (by decide))
  · exact Or.inl (by simp only [D7, Gs16_11, List.mem_cons, true_or, or_true])
theorem gs16_11_3 : ∀ D ∈ Ds3, D.G ∈ Gs16_11 ∨ pc Tx3 D.G.j ≠ pc Y16.T 11 := by
  intro D hD
  simp only [Ds3, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl
  · exact Or.inr (fun h => absurd ((pcx8.symm.trans h).trans pcy16_11) (by decide))
  · exact Or.inl (by simp only [D9, Gs16_11, List.mem_cons, true_or, or_true])
theorem hp16 : Y16.p.Prime := by
  show Nat.Prime 524351
  norm_num
theorem co16_0 : ∀ e ∈ rp16, ∀ q FF, Hyp q FF → Lab Y16.T 12 FF id → ∀ σ0, Lab Tx0 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp16, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact core Y16 hp16 (by decide +kernel) y16F y16N y16A y16D y16T HL16 Tx0 0 Ds0 okx0 0 (by norm_num) hl16_0 bd16_0 Gs16_0 run16_0 gs16_0_0 q FF H h1 σ0 h2
  · exact core Y16 hp16 (by decide +kernel) y16F y16N y16A y16D y16T HL16 Tx0 0 Ds0 okx0 2 (by norm_num) hl16_0 bd16_0 Gs16_2 run16_2 gs16_2_0 q FF H h1 σ0 h2
  · exact core Y16 hp16 (by decide +kernel) y16F y16N y16A y16D y16T HL16 Tx0 0 Ds0 okx0 3 (by norm_num) hl16_0 bd16_0 Gs16_3 run16_3 gs16_3_0 q FF H h1 σ0 h2
  · exact core Y16 hp16 (by decide +kernel) y16F y16N y16A y16D y16T HL16 Tx0 0 Ds0 okx0 6 (by norm_num) hl16_0 bd16_0 Gs16_6 run16_6 gs16_6_0 q FF H h1 σ0 h2
  · exact core Y16 hp16 (by decide +kernel) y16F y16N y16A y16D y16T HL16 Tx0 0 Ds0 okx0 7 (by norm_num) hl16_0 bd16_0 Gs16_7 run16_7 gs16_7_0 q FF H h1 σ0 h2
  · exact core Y16 hp16 (by decide +kernel) y16F y16N y16A y16D y16T HL16 Tx0 0 Ds0 okx0 9 (by norm_num) hl16_0 bd16_0 Gs16_9 run16_9 gs16_9_0 q FF H h1 σ0 h2
  · exact core Y16 hp16 (by decide +kernel) y16F y16N y16A y16D y16T HL16 Tx0 0 Ds0 okx0 11 (by norm_num) hl16_0 bd16_0 Gs16_11 run16_11 gs16_11_0 q FF H h1 σ0 h2
theorem co16_1 : ∀ e ∈ rp16, ∀ q FF, Hyp q FF → Lab Y16.T 12 FF id → ∀ σ0, Lab Tx1 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp16, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact core Y16 hp16 (by decide +kernel) y16F y16N y16A y16D y16T HL16 Tx1 1 Ds1 okx1 0 (by norm_num) hl16_1 bd16_1 Gs16_0 run16_0 gs16_0_1 q FF H h1 σ0 h2
  · exact core Y16 hp16 (by decide +kernel) y16F y16N y16A y16D y16T HL16 Tx1 1 Ds1 okx1 2 (by norm_num) hl16_1 bd16_1 Gs16_2 run16_2 gs16_2_1 q FF H h1 σ0 h2
  · exact core Y16 hp16 (by decide +kernel) y16F y16N y16A y16D y16T HL16 Tx1 1 Ds1 okx1 3 (by norm_num) hl16_1 bd16_1 Gs16_3 run16_3 gs16_3_1 q FF H h1 σ0 h2
  · exact core Y16 hp16 (by decide +kernel) y16F y16N y16A y16D y16T HL16 Tx1 1 Ds1 okx1 6 (by norm_num) hl16_1 bd16_1 Gs16_6 run16_6 gs16_6_1 q FF H h1 σ0 h2
  · exact core Y16 hp16 (by decide +kernel) y16F y16N y16A y16D y16T HL16 Tx1 1 Ds1 okx1 7 (by norm_num) hl16_1 bd16_1 Gs16_7 run16_7 gs16_7_1 q FF H h1 σ0 h2
  · exact core Y16 hp16 (by decide +kernel) y16F y16N y16A y16D y16T HL16 Tx1 1 Ds1 okx1 9 (by norm_num) hl16_1 bd16_1 Gs16_9 run16_9 gs16_9_1 q FF H h1 σ0 h2
  · exact core Y16 hp16 (by decide +kernel) y16F y16N y16A y16D y16T HL16 Tx1 1 Ds1 okx1 11 (by norm_num) hl16_1 bd16_1 Gs16_11 run16_11 gs16_11_1 q FF H h1 σ0 h2
theorem co16_2 : ∀ e ∈ rp16, ∀ q FF, Hyp q FF → Lab Y16.T 12 FF id → ∀ σ0, Lab Tx2 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp16, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact core Y16 hp16 (by decide +kernel) y16F y16N y16A y16D y16T HL16 Tx2 2 Ds2 okx2 0 (by norm_num) hl16_2 bd16_2 Gs16_0 run16_0 gs16_0_2 q FF H h1 σ0 h2
  · exact core Y16 hp16 (by decide +kernel) y16F y16N y16A y16D y16T HL16 Tx2 2 Ds2 okx2 2 (by norm_num) hl16_2 bd16_2 Gs16_2 run16_2 gs16_2_2 q FF H h1 σ0 h2
  · exact core Y16 hp16 (by decide +kernel) y16F y16N y16A y16D y16T HL16 Tx2 2 Ds2 okx2 3 (by norm_num) hl16_2 bd16_2 Gs16_3 run16_3 gs16_3_2 q FF H h1 σ0 h2
  · exact core Y16 hp16 (by decide +kernel) y16F y16N y16A y16D y16T HL16 Tx2 2 Ds2 okx2 6 (by norm_num) hl16_2 bd16_2 Gs16_6 run16_6 gs16_6_2 q FF H h1 σ0 h2
  · exact core Y16 hp16 (by decide +kernel) y16F y16N y16A y16D y16T HL16 Tx2 2 Ds2 okx2 7 (by norm_num) hl16_2 bd16_2 Gs16_7 run16_7 gs16_7_2 q FF H h1 σ0 h2
  · exact core Y16 hp16 (by decide +kernel) y16F y16N y16A y16D y16T HL16 Tx2 2 Ds2 okx2 9 (by norm_num) hl16_2 bd16_2 Gs16_9 run16_9 gs16_9_2 q FF H h1 σ0 h2
  · exact core Y16 hp16 (by decide +kernel) y16F y16N y16A y16D y16T HL16 Tx2 2 Ds2 okx2 11 (by norm_num) hl16_2 bd16_2 Gs16_11 run16_11 gs16_11_2 q FF H h1 σ0 h2
theorem co16_3 : ∀ e ∈ rp16, ∀ q FF, Hyp q FF → Lab Y16.T 12 FF id → ∀ σ0, Lab Tx3 e FF σ0 → FF.card ≤ 53 := by
  intro e he q FF H h1 σ0 h2
  simp only [rp16, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact core Y16 hp16 (by decide +kernel) y16F y16N y16A y16D y16T HL16 Tx3 3 Ds3 okx3 0 (by norm_num) hl16_3 bd16_3 Gs16_0 run16_0 gs16_0_3 q FF H h1 σ0 h2
  · exact core Y16 hp16 (by decide +kernel) y16F y16N y16A y16D y16T HL16 Tx3 3 Ds3 okx3 2 (by norm_num) hl16_3 bd16_3 Gs16_2 run16_2 gs16_2_3 q FF H h1 σ0 h2
  · exact core Y16 hp16 (by decide +kernel) y16F y16N y16A y16D y16T HL16 Tx3 3 Ds3 okx3 3 (by norm_num) hl16_3 bd16_3 Gs16_3 run16_3 gs16_3_3 q FF H h1 σ0 h2
  · exact core Y16 hp16 (by decide +kernel) y16F y16N y16A y16D y16T HL16 Tx3 3 Ds3 okx3 6 (by norm_num) hl16_3 bd16_3 Gs16_6 run16_6 gs16_6_3 q FF H h1 σ0 h2
  · exact core Y16 hp16 (by decide +kernel) y16F y16N y16A y16D y16T HL16 Tx3 3 Ds3 okx3 7 (by norm_num) hl16_3 bd16_3 Gs16_7 run16_7 gs16_7_3 q FF H h1 σ0 h2
  · exact core Y16 hp16 (by decide +kernel) y16F y16N y16A y16D y16T HL16 Tx3 3 Ds3 okx3 9 (by norm_num) hl16_3 bd16_3 Gs16_9 run16_9 gs16_9_3 q FF H h1 σ0 h2
  · exact core Y16 hp16 (by decide +kernel) y16F y16N y16A y16D y16T HL16 Tx3 3 Ds3 okx3 11 (by norm_num) hl16_3 bd16_3 Gs16_11 run16_11 gs16_11_3 q FF H h1 σ0 h2
end
end OMA.P_maximum_four_point_circles_in_the_plane_R1_H3

open OMA.P_maximum_four_point_circles_in_the_plane_R1_H3 in
theorem OMA.solution : OMA.R_maximum_four_point_circles_in_the_plane_R1.H3 := by
  intro P i j M hl hij E m s hE hd hc U A x y hxy hy hx hyl
  clear hxy hy
  refine (?_ : AP P s i (UU[x]!) → AP P s j (UU[y]!) → m ≤ 53)
  have hl1 : ∀ a b c, (a ≠ b ∧ a ≠ c ∧ b ≠ c) → ∃ n, Mv P n a ∧ Mv P n b ∧ ¬ Mv P n c := hl
  have hE1 : ∀ t, Ee P (fun u => s u t) := hE
  have hc1 : ∀ S, Ee P S → ∃ t, ∀ u, s u t ↔ S u := hc
  clear hl hE hc
  clear A U E M
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hyl
  rcases hyl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hx with rfl | rfl | rfl | rfl
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx0 Y4.T ux0 uy4 rp4 Ls4 hrp4 co4_0
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx1 Y4.T ux1 uy4 rp4 Ls4 hrp4 co4_1
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx2 Y4.T ux2 uy4 rp4 Ls4 hrp4 co4_2
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx3 Y4.T ux3 uy4 rp4 Ls4 hrp4 co4_3
  · rcases hx with rfl | rfl | rfl | rfl
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx0 Y5.T ux0 uy5 rp5 Ls5 hrp5 co5_0
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx1 Y5.T ux1 uy5 rp5 Ls5 hrp5 co5_1
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx2 Y5.T ux2 uy5 rp5 Ls5 hrp5 co5_2
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx3 Y5.T ux3 uy5 rp5 Ls5 hrp5 co5_3
  · rcases hx with rfl | rfl | rfl | rfl
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx0 Y6.T ux0 uy6 rp6 Ls6 hrp6 co6_0
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx1 Y6.T ux1 uy6 rp6 Ls6 hrp6 co6_1
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx2 Y6.T ux2 uy6 rp6 Ls6 hrp6 co6_2
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx3 Y6.T ux3 uy6 rp6 Ls6 hrp6 co6_3
  · rcases hx with rfl | rfl | rfl | rfl
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx0 Y7.T ux0 uy7 rp7 Ls7 hrp7 co7_0
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx1 Y7.T ux1 uy7 rp7 Ls7 hrp7 co7_1
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx2 Y7.T ux2 uy7 rp7 Ls7 hrp7 co7_2
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx3 Y7.T ux3 uy7 rp7 Ls7 hrp7 co7_3
  · rcases hx with rfl | rfl | rfl | rfl
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx0 Y8.T ux0 uy8 rp8 Ls8 hrp8 co8_0
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx1 Y8.T ux1 uy8 rp8 Ls8 hrp8 co8_1
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx2 Y8.T ux2 uy8 rp8 Ls8 hrp8 co8_2
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx3 Y8.T ux3 uy8 rp8 Ls8 hrp8 co8_3
  · rcases hx with rfl | rfl | rfl | rfl
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx0 Y9.T ux0 uy9 rp9 Ls9 hrp9 co9_0
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx1 Y9.T ux1 uy9 rp9 Ls9 hrp9 co9_1
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx2 Y9.T ux2 uy9 rp9 Ls9 hrp9 co9_2
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx3 Y9.T ux3 uy9 rp9 Ls9 hrp9 co9_3
  · rcases hx with rfl | rfl | rfl | rfl
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx0 Y10.T ux0 uy10 rp10 Ls10 hrp10 co10_0
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx1 Y10.T ux1 uy10 rp10 Ls10 hrp10 co10_1
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx2 Y10.T ux2 uy10 rp10 Ls10 hrp10 co10_2
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx3 Y10.T ux3 uy10 rp10 Ls10 hrp10 co10_3
  · rcases hx with rfl | rfl | rfl | rfl
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx0 Y11.T ux0 uy11 rp11 Ls11 hrp11 co11_0
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx1 Y11.T ux1 uy11 rp11 Ls11 hrp11 co11_1
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx2 Y11.T ux2 uy11 rp11 Ls11 hrp11 co11_2
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx3 Y11.T ux3 uy11 rp11 Ls11 hrp11 co11_3
  · rcases hx with rfl | rfl | rfl | rfl
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx0 Y12.T ux0 uy12 rp12 Ls12 hrp12 co12_0
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx1 Y12.T ux1 uy12 rp12 Ls12 hrp12 co12_1
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx2 Y12.T ux2 uy12 rp12 Ls12 hrp12 co12_2
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx3 Y12.T ux3 uy12 rp12 Ls12 hrp12 co12_3
  · rcases hx with rfl | rfl | rfl | rfl
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx0 Y13.T ux0 uy13 rp13 Ls13 hrp13 co13_0
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx1 Y13.T ux1 uy13 rp13 Ls13 hrp13 co13_1
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx2 Y13.T ux2 uy13 rp13 Ls13 hrp13 co13_2
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx3 Y13.T ux3 uy13 rp13 Ls13 hrp13 co13_3
  · rcases hx with rfl | rfl | rfl | rfl
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx0 Y14.T ux0 uy14 rp14 Ls14 hrp14 co14_0
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx1 Y14.T ux1 uy14 rp14 Ls14 hrp14 co14_1
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx2 Y14.T ux2 uy14 rp14 Ls14 hrp14 co14_2
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx3 Y14.T ux3 uy14 rp14 Ls14 hrp14 co14_3
  · rcases hx with rfl | rfl | rfl | rfl
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx0 Y15.T ux0 uy15 rp15 Ls15 hrp15 co15_0
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx1 Y15.T ux1 uy15 rp15 Ls15 hrp15 co15_1
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx2 Y15.T ux2 uy15 rp15 Ls15 hrp15 co15_2
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx3 Y15.T ux3 uy15 rp15 Ls15 hrp15 co15_3
  · rcases hx with rfl | rfl | rfl | rfl
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx0 Y16.T ux0 uy16 rp16 Ls16 hrp16 co16_0
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx1 Y16.T ux1 uy16 rp16 Ls16 hrp16 co16_1
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx2 Y16.T ux2 uy16 rp16 Ls16 hrp16 co16_2
    · exact glue P i j hl1 hij m s hE1 hd hc1 _ _ Tx3 Y16.T ux3 uy16 rp16 Ls16 hrp16 co16_3
