import OMAReductions.R_bounded_cfl_inherent_ambiguity_decidable_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_bounded_cfl_inherent_ambiguity_decidable_R1_H1
open OMA.S_bounded_cfl_inherent_ambiguity_decidable

/-! ### Leftmost derivations read from left to right -/

inductive D (rules : List EncRule) : List ℕ → List EncSym → List ℕ → Prop
  | nil : D rules [] [] []
  | tm (t : ℕ) (ds α w) : D rules ds α w → D rules ds (Sum.inl t :: α) (t :: w)
  | nt (r : ℕ) (hr : r < rules.length) (ds α w) : D rules ds ((rules[r]).2 ++ α) w →
      D rules (r :: ds) (Sum.inr (rules[r]).1 :: α) w

lemma D_pre {rules : List EncRule} {ds α w} (s : List ℕ) (h : D rules ds α w) :
    D rules ds (s.map Sum.inl ++ α) (s ++ w) := by
  induction s with
  | nil => simpa using h
  | cons a s ih => exact D.tm a _ _ _ ih

lemma D_pre_inv {rules : List EncRule} {ds α w} (s : List ℕ)
    (h : D rules ds (s.map Sum.inl ++ α) w) : ∃ w', w = s ++ w' ∧ D rules ds α w' := by
  induction s generalizing w with
  | nil => exact ⟨w, rfl, by simpa using h⟩
  | cons a s ih =>
    simp only [List.map_cons, List.cons_append] at h
    cases h with
    | tm _ _ _ w1 h1 =>
      obtain ⟨w', rfl, h2⟩ := ih h1
      exact ⟨w', rfl, h2⟩

lemma D_step {rules : List EncRule} {u v : List EncSym} {r ds w}
    (h : LeftmostStep rules u r v) (hv : D rules ds v w) : D rules (r :: ds) u w := by
  obtain ⟨p, r, hr, rest⟩ := h
  rw [List.append_assoc] at hv
  obtain ⟨w', rfl, h2⟩ := D_pre_inv p hv
  exact D_pre p (D.nt r hr _ _ _ h2)

lemma D_of_deriv {rules : List EncRule} {ds : List ℕ} {u z : List EncSym}
    (h : IsLeftmostDeriv rules ds u z) : ∀ w : List ℕ, z = w.map Sum.inl → D rules ds u w := by
  induction h with
  | nil u =>
    rintro w rfl
    simpa using D_pre w (D.nil (rules := rules))
  | cons r ds u v z hs _ ih =>
    intro w hw
    exact D_step hs (ih w hw)

lemma deriv_of_D {rules : List EncRule} {ds α w} (h : D rules ds α w) :
    ∀ p : List ℕ, IsLeftmostDeriv rules ds (p.map Sum.inl ++ α) ((p ++ w).map Sum.inl) := by
  induction h with
  | nil => intro p; simpa using IsLeftmostDeriv.nil _
  | tm t ds α w _ ih =>
    intro p
    have := ih (p ++ [t])
    simpa using this
  | nt r hr ds α w _ ih =>
    intro p
    refine IsLeftmostDeriv.cons r ds _ _ _ (LeftmostStep.apply p r hr α) ?_
    have := ih p
    simpa [List.append_assoc] using this

lemma mem_derivs {G : EncCFG} {w ds} :
    ds ∈ leftmostDerivs G w ↔ D G.rules ds [Sum.inr G.start] w :=
  ⟨fun h => D_of_deriv h w rfl, fun h => by
    have h1 := deriv_of_D h []
    simp only [List.map_nil, List.nil_append] at h1
    exact h1⟩

/-! ### Codes: a small class of unambiguous grammars -/

inductive Code : Type
  | void : Code
  | const (w : List ℕ) : Code
  | seq (a b : Code) : Code
  | wrap (s t : List ℕ) (a : Code) : Code
  | alt (a b : Code) : Code
  deriving DecidableEq

def pow (w : List ℕ) (n : ℕ) : List ℕ := (List.replicate n w).flatten

@[simp] lemma pow_zero' (w : List ℕ) : pow w 0 = [] := rfl
lemma pow_succ' (w : List ℕ) (n : ℕ) : pow w (n+1) = w ++ pow w n := by
  simp [pow, List.replicate_succ]
lemma pow_add' (w : List ℕ) (m n : ℕ) : pow w (m+n) = pow w m ++ pow w n := by
  simp only [pow, List.replicate_add, List.flatten_append]
@[simp] lemma pow_one' (w : List ℕ) : pow w 1 = w := by simp [pow]
lemma pow_succ_right (w : List ℕ) (n : ℕ) : pow w (n+1) = pow w n ++ w := by
  rw [pow_add', pow_one']
@[simp] lemma pow_nil (n : ℕ) : pow [] n = [] := by simp [pow]
lemma pow_mul' (w : List ℕ) (m n : ℕ) : pow w (m*n) = pow (pow w m) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, pow_succ_right, pow_add', ih]

def Val : Code → Type
  | .void => Empty
  | .const _ => Unit
  | .seq a b => Val a × Val b
  | .wrap _ _ a => ℕ × Val a
  | .alt a b => Val a ⊕ Val b

def yld : (c : Code) → Val c → List ℕ
  | .void, v => nomatch v
  | .const w, _ => w
  | .seq a b, v => yld a v.1 ++ yld b v.2
  | .wrap s t a, v => pow s v.1 ++ (yld a v.2 ++ pow t v.1)
  | .alt a _, .inl v => yld a v
  | .alt _ b, .inr v => yld b v

def prods : Code → List (List (ℕ ⊕ Code))
  | .void => []
  | .const w => [w.map Sum.inl]
  | .seq a b => [[Sum.inr a, Sum.inr b]]
  | .wrap s t a => [s.map Sum.inl ++ Sum.inr (.wrap s t a) :: t.map Sum.inl, [Sum.inr a]]
  | .alt a b => [[Sum.inr a], [Sum.inr b]]

def subs : Code → List Code
  | .void => [.void]
  | .const w => [.const w]
  | .seq a b => .seq a b :: (subs a ++ subs b)
  | .wrap s t a => .wrap s t a :: subs a
  | .alt a b => .alt a b :: (subs a ++ subs b)

lemma self_mem (c : Code) : c ∈ subs c := by cases c <;> simp [subs]

lemma subs_trans {c a b : Code} (h : a ∈ subs c) (h' : b ∈ subs a) : b ∈ subs c := by
  induction c with
  | void => simp [subs] at h; subst h; exact h'
  | const w => simp [subs] at h; subst h; exact h'
  | seq x y hx hy =>
    simp only [subs, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact h'
    · simp [subs, hx h]
    · simp [subs, hy h]
  | wrap s t x hx =>
    simp only [subs, List.mem_cons] at h
    rcases h with rfl | h
    · exact h'
    · simp [subs, hx h]
  | alt x y hx hy =>
    simp only [subs, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact h'
    · simp [subs, hx h]
    · simp [subs, hy h]

lemma prods_sub {c a : Code} {r} (hr : r ∈ prods c) (ha : Sum.inr a ∈ r) : a ∈ subs c := by
  cases c with
  | void => simp [prods] at hr
  | const w => simp [prods] at hr; subst hr; simp at ha
  | seq x y =>
    simp [prods] at hr; subst hr
    simp at ha
    rcases ha with rfl | rfl <;> simp [subs, self_mem]
  | wrap s t x =>
    simp [prods] at hr
    rcases hr with rfl | rfl
    · simp at ha; subst ha; exact self_mem _
    · simp at ha; subst ha; simp [subs, self_mem]
  | alt x y =>
    simp [prods] at hr
    rcases hr with rfl | rfl <;> (simp at ha; subst ha; simp [subs, self_mem])

local instance instBR : BEq EncRule := instBEqOfDecidableEq

section enc
variable (idx : Code → ℕ) (rules : List EncRule)

def E (r : List (ℕ ⊕ Code)) : List EncSym := r.map (Sum.map id idx)

@[simp] lemma E_append (r s) : E idx (r ++ s) = E idx r ++ E idx s := by simp [E]
@[simp] lemma E_inl (s : List ℕ) : E idx (s.map Sum.inl) = s.map Sum.inl := by
  simp [E, Function.comp_def]
@[simp] lemma E_cons (a : Code) (s) : E idx (Sum.inr a :: s) = Sum.inr (idx a) :: E idx s := by
  simp [E]
@[simp] lemma E_nil : E idx [] = [] := rfl

def ri (c : Code) (r : List (ℕ ⊕ Code)) : ℕ := rules.idxOf (idx c, E idx r)

def encV : (c : Code) → Val c → List ℕ
  | .void, v => nomatch v
  | .const w, _ => [ri idx rules (.const w) (w.map Sum.inl)]
  | .seq a b, v => ri idx rules (.seq a b) [Sum.inr a, Sum.inr b] :: (encV a v.1 ++ encV b v.2)
  | .wrap s t a, v =>
      List.replicate v.1 (ri idx rules (.wrap s t a)
        (s.map Sum.inl ++ Sum.inr (.wrap s t a) :: t.map Sum.inl)) ++
      ri idx rules (.wrap s t a) [Sum.inr a] :: encV a v.2
  | .alt a b, .inl v => ri idx rules (.alt a b) [Sum.inr a] :: encV a v
  | .alt a b, .inr v => ri idx rules (.alt a b) [Sum.inr b] :: encV b v

structure Ok (N : List Code) : Prop where
  nodup : rules.Nodup
  mem : ∀ c ∈ N, ∀ r ∈ prods c, (idx c, E idx r) ∈ rules
  inv : ∀ c ∈ N, ∀ x ∈ rules, x.1 = idx c → ∃ r ∈ prods c, x.2 = E idx r
  sub : ∀ c ∈ N, ∀ a ∈ subs c, a ∈ N

variable {idx rules}

lemma use {N} (ok : Ok idx rules N) {c} (hc : c ∈ N) {r} (hr : r ∈ prods c) {ds α w}
    (h : D rules ds (E idx r ++ α) w) :
    D rules (ri idx rules c r :: ds) (Sum.inr (idx c) :: α) w := by
  have hl : ri idx rules c r < rules.length := List.idxOf_lt_length_of_mem (ok.mem c hc r hr)
  have he : rules[ri idx rules c r] = (idx c, E idx r) := List.getElem_idxOf hl
  have := D.nt (rules := rules) (ri idx rules c r) hl ds α w (by rw [he]; exact h)
  rwa [he] at this

lemma unuse {N} (ok : Ok idx rules N) {c} (hc : c ∈ N) {ds α w}
    (h : D rules ds (Sum.inr (idx c) :: α) w) :
    ∃ r ∈ prods c, ∃ ds', ds = ri idx rules c r :: ds' ∧ D rules ds' (E idx r ++ α) w := by
  generalize hβ : (Sum.inr (idx c) :: α : List EncSym) = β at h
  cases h with
  | nil => simp at hβ
  | tm => simp at hβ
  | nt r hr ds' α' w h =>
    simp only [List.cons.injEq, Sum.inr.injEq] at hβ
    obtain ⟨h1, rfl⟩ := hβ
    obtain ⟨q, hq, h2⟩ := ok.inv c hc _ (List.getElem_mem hr) h1.symm
    refine ⟨q, hq, ds', ?_, by rwa [h2] at h⟩
    have : rules[r] = (idx c, E idx q) := Prod.ext h1.symm h2
    rw [ri, ← this, ok.nodup.idxOf_getElem]

lemma gen {N} (ok : Ok idx rules N) (c : Code) : c ∈ N → ∀ (v : Val c) {ds α w},
    D rules ds α w →
    D rules (encV idx rules c v ++ ds) (Sum.inr (idx c) :: α) (yld c v ++ w) := by
  induction c with
  | void => intro _ v; exact nomatch v
  | const w0 =>
    intro hc v ds α w h
    refine use ok hc (r := w0.map Sum.inl) (by simp [prods]) ?_
    simpa [yld] using D_pre w0 h
  | seq a b ha hb =>
    intro hc v ds α w h
    refine use ok hc (r := [Sum.inr a, Sum.inr b]) (by simp [prods]) ?_
    have h2 := hb (ok.sub _ hc b (by simp [subs, self_mem])) v.2 h
    have h1 := ha (ok.sub _ hc a (by simp [subs, self_mem])) v.1 h2
    simpa [yld] using h1
  | alt a b ha hb =>
    intro hc v ds α w h
    rcases v with v | v
    · refine use ok hc (r := [Sum.inr a]) (by simp [prods]) ?_
      simpa [yld] using ha (ok.sub _ hc a (by simp [subs, self_mem])) v h
    · refine use ok hc (r := [Sum.inr b]) (by simp [prods]) ?_
      simpa [yld] using hb (ok.sub _ hc b (by simp [subs, self_mem])) v h
  | wrap s t a ha =>
    rintro hc ⟨n, v⟩ ds α w h
    induction n generalizing ds α w with
    | zero =>
      refine use ok hc (r := [Sum.inr a]) (by simp [prods]) ?_
      simpa [yld] using ha (ok.sub _ hc a (by simp [subs, self_mem])) v h
    | succ n ih =>
      have h1 := D_pre s (ih (D_pre t h))
      have h2 := use ok hc (r := s.map Sum.inl ++ Sum.inr (.wrap s t a) :: t.map Sum.inl)
        (ds := encV idx rules (.wrap s t a) (n, v) ++ ds) (α := α)
        (w := yld (.wrap s t a) (n+1, v) ++ w) (by simp [prods]) (by
          simpa [yld, pow_succ' s, pow_succ_right t] using h1)
      simpa [encV, List.replicate_succ] using h2

lemma snd {N} (ok : Ok idx rules N) (c : Code) : c ∈ N → ∀ {ds α w},
    D rules ds (Sum.inr (idx c) :: α) w →
    ∃ (v : Val c) (ds' : List ℕ) (w' : List ℕ), ds = encV idx rules c v ++ ds' ∧
      w = yld c v ++ w' ∧ D rules ds' α w' := by
  induction c with
  | void =>
    intro hc ds α w h
    obtain ⟨r, hr, _⟩ := unuse ok hc h
    simp [prods] at hr
  | const w0 =>
    intro hc ds α w h
    obtain ⟨r, hr, ds', rfl, h0⟩ := unuse ok hc h
    replace h := h0
    clear h0
    simp only [prods, List.mem_singleton] at hr
    subst hr
    rw [E_inl] at h
    obtain ⟨w', rfl, h0⟩ := D_pre_inv _ h
    replace h := h0
    clear h0
    exact ⟨(), ds', w', rfl, rfl, h⟩
  | seq a b ha hb =>
    intro hc ds α w h
    obtain ⟨r, hr, ds', rfl, h0⟩ := unuse ok hc h
    replace h := h0
    clear h0
    simp only [prods, List.mem_singleton] at hr
    subst hr
    simp only [E_cons, E_nil, List.cons_append, List.nil_append] at h
    obtain ⟨v1, ds1, w1, rfl, rfl, h0⟩ := ha (ok.sub _ hc a (by simp [subs, self_mem])) h
    replace h := h0
    clear h0
    obtain ⟨v2, ds2, w2, rfl, rfl, h0⟩ := hb (ok.sub _ hc b (by simp [subs, self_mem])) h
    replace h := h0
    clear h0
    exact ⟨(v1, v2), ds2, w2, by simp [encV], by simp [yld], h⟩
  | alt a b ha hb =>
    intro hc ds α w h
    obtain ⟨r, hr, ds', rfl, h0⟩ := unuse ok hc h
    replace h := h0
    clear h0
    simp only [prods, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · simp only [E_cons, E_nil, List.cons_append, List.nil_append] at h
      obtain ⟨v1, ds1, w1, rfl, rfl, h0⟩ := ha (ok.sub _ hc a (by simp [subs, self_mem])) h
      replace h := h0
      clear h0
      exact ⟨.inl v1, ds1, w1, by simp [encV], by simp [yld], h⟩
    · simp only [E_cons, E_nil, List.cons_append, List.nil_append] at h
      obtain ⟨v1, ds1, w1, rfl, rfl, h0⟩ := hb (ok.sub _ hc b (by simp [subs, self_mem])) h
      replace h := h0
      clear h0
      exact ⟨.inr v1, ds1, w1, by simp [encV], by simp [yld], h⟩
  | wrap s t a ha =>
    intro hc ds
    induction hn : ds.length using Nat.strong_induction_on generalizing ds with
    | _ n ih =>
    intro α w h
    obtain ⟨r, hr, ds', rfl, h0⟩ := unuse ok hc h
    replace h := h0
    clear h0
    simp only [prods, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · simp only [E_append, E_inl, E_cons, List.cons_append, List.append_assoc] at h
      obtain ⟨w1, rfl, h0⟩ := D_pre_inv _ h
      replace h := h0
      clear h0
      obtain ⟨⟨k, v⟩, ds1, w2, rfl, rfl, h0⟩ := ih ds'.length (by simp at hn; omega) rfl h
      replace h := h0
      clear h0
      obtain ⟨w3, rfl, h0⟩ := D_pre_inv _ h
      replace h := h0
      clear h0
      refine ⟨(k+1, v), ds1, w3, by simp [encV, List.replicate_succ], ?_, h⟩
      simp [yld, pow_succ' s, pow_succ_right t]
    · simp only [E_cons, E_nil, List.cons_append, List.nil_append] at h
      obtain ⟨v1, ds1, w1, rfl, rfl, h0⟩ := ha (ok.sub _ hc a (by simp [subs, self_mem])) h
      replace h := h0
      clear h0
      exact ⟨(0, v1), ds1, w1, by simp [encV], by simp [yld], h⟩

end enc

theorem code_grammar (c : Code) (inj : Function.Injective (yld c)) :
    ∃ H, ValidCFG H ∧ IsUnambiguous H ∧ language H = Set.range (yld c) := by
  let N := subs c
  let idx : Code → ℕ := fun a => N.idxOf a
  let rules : List EncRule := (N.flatMap fun a => (prods a).map fun r => (idx a, E idx r)).dedup
  let nT : ℕ := (rules.flatMap fun r => r.2.map (Sum.elim (· + 1) (fun _ => 0))).sum
  have memr : ∀ x, x ∈ rules ↔ ∃ a ∈ N, ∃ r ∈ prods a, (idx a, E idx r) = x := by
    intro x; simp [rules]
  have ok : Ok idx rules N := by
    refine ⟨List.nodup_dedup _, ?_, ?_, ?_⟩
    · intro a ha r hr
      exact (memr _).2 ⟨a, ha, r, hr, rfl⟩
    · intro a ha x hx h
      obtain ⟨b, hb, r, hr, rfl⟩ := (memr _).1 hx
      have : b = a := (List.idxOf_inj hb).1 h
      subst this
      exact ⟨r, hr, rfl⟩
    · intro a ha b hb
      exact subs_trans ha hb
  have hcN : c ∈ N := self_mem c
  have key : ∀ w ds, ds ∈ leftmostDerivs (nT, N.length, idx c, rules) w ↔
      ∃ v, yld c v = w ∧ ds = encV idx rules c v := by
    intro w ds
    rw [mem_derivs]
    constructor
    · intro h
      obtain ⟨v, ds', w', rfl, rfl, h0⟩ := snd ok c hcN h
      replace h := h0
      clear h0
      cases h
      exact ⟨v, by simp, by simp⟩
    · rintro ⟨v, rfl, rfl⟩
      have h1 := gen ok c hcN v D.nil
      simp only [List.append_nil] at h1
      exact h1
  refine ⟨(nT, N.length, idx c, rules), ⟨List.idxOf_lt_length_of_mem hcN, ok.nodup, ?_⟩, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ rules := hx
    obtain ⟨a, ha, r, hr, rfl⟩ := (memr _).1 hx'
    refine ⟨List.idxOf_lt_length_of_mem ha, ?_⟩
    rintro (t | b) hs
    · change t < nT
      have : t + 1 ∈ (rules.flatMap fun r => r.2.map (Sum.elim (· + 1) (fun _ => 0))) := by
        rw [List.mem_flatMap]
        exact ⟨_, hx', List.mem_map.2 ⟨_, hs, rfl⟩⟩
      exact List.le_sum_of_mem this
    · change b < N.length
      simp only [E, List.mem_map] at hs
      obtain ⟨(t | b'), h1, h2⟩ := hs
      · simp at h2
      · simp only [Sum.map_inr, Sum.inr.injEq] at h2
        subst h2
        exact List.idxOf_lt_length_of_mem (subs_trans ha (prods_sub hr h1))
  · intro w
    have ss : (leftmostDerivs (nT, N.length, idx c, rules) w).Subsingleton := by
      intro x hx y hy
      obtain ⟨v, h1, rfl⟩ := (key _ _).1 hx
      obtain ⟨v', h2, rfl⟩ := (key _ _).1 hy
      rw [inj (h1.trans h2.symm)]
    exact ⟨ss.finite, (Set.ncard_le_one ss.finite).2 fun a ha b hb => ss ha hb⟩
  · ext w
    constructor
    · rintro ⟨ds, h⟩
      obtain ⟨v, h1, _⟩ := (key _ _).1 h
      exact ⟨v, h1⟩
    · rintro ⟨v, h⟩
      exact ⟨_, (key _ _).2 ⟨v, h, rfl⟩⟩


lemma P_apply {d k : ℕ} (P : (Fin k → ℕ) →+ (Fin d → ℕ)) (v : Fin k → ℕ) (j : Fin d) :
    P v j = ∑ i, v i * P (Pi.single i 1) j := by
  have h : v = ∑ i, v i • (Pi.single i 1 : Fin k → ℕ) := by
    funext a
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_nsmul]; rfl


/-! ### Noncrossing linear sets have codes -/

section seg
variable (w : ℕ → List ℕ)

def seg (x : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | _, 0 => []
  | l, n+1 => pow (w l) (x l) ++ seg x (l+1) n

lemma seg_congr {x y : ℕ → ℕ} {l n : ℕ} (h : ∀ j, l ≤ j → j < l + n → x j = y j) :
    seg w x l n = seg w y l n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    simp only [seg]
    rw [h l le_rfl (by omega), ih (fun j h1 h2 => h j (by omega) (by omega))]

lemma seg_add (x : ℕ → ℕ) (l m n : ℕ) :
    seg w x l (m+n) = seg w x l m ++ seg w x (l+m) n := by
  induction m generalizing l with
  | zero => simp [seg]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [seg, ih, List.append_assoc]
    rw [show l + 1 + m = l + (m+1) by omega]

lemma seg_share {x x1 x2 : ℕ → ℕ} {l a c : ℕ} (h1 : ∀ j, j < l + a → x j = x1 j)
    (h2 : ∀ j, l + a < j → x j = x2 j) (h : x (l+a) = x1 (l+a) + x2 (l+a)) :
    seg w x l (a+1+c) = seg w x1 l (a+1) ++ seg w x2 (l+a) (c+1) := by
  rw [add_assoc, seg_add, seg_add w x1, add_comm 1 c]
  simp only [seg, h, pow_add', List.append_assoc, List.append_nil]
  rw [seg_congr w (fun j _ h3 => h1 j h3),
    seg_congr w (x := x) (y := x2) (l := l+a+1) (fun j h3 _ => h2 j (by omega))]

variable {k : ℕ}

def Rep (J : Finset (Fin k)) (F : (Fin k → ℕ) → List ℕ) : Prop :=
  ∃ (c : Code) (g : Val c → Fin k → ℕ), Function.Injective g ∧
    (∀ u, (∃ v, g v = u) ↔ ∀ i, i ∉ J → u i = 0) ∧ ∀ v, yld c v = F (g v)

lemma rep_const (F : (Fin k → ℕ) → List ℕ) : Rep ∅ F := by
  refine ⟨.const (F 0), fun _ => 0, ?_, ?_, fun _ => rfl⟩
  · intro a b _; exact Subsingleton.elim (α := Unit) a b
  · intro u
    constructor
    · rintro ⟨_, rfl⟩ i _; rfl
    · intro h; exact ⟨(), (funext fun i => h i (by simp)).symm⟩

lemma rep_wrap {J : Finset (Fin k)} {F F'} {i : Fin k} (hi : i ∉ J) (s t : List ℕ)
    (h : Rep J F) (hF : ∀ u n, u i = 0 → F' (Function.update u i n) = pow s n ++ (F u ++ pow t n)) :
    Rep (insert i J) F' := by
  obtain ⟨c, g, inj, sur, y⟩ := h
  have z : ∀ v, g v i = 0 := fun v => (sur _).1 ⟨v, rfl⟩ i hi
  refine ⟨.wrap s t c, fun v => Function.update (g v.2) i v.1, ?_, ?_, ?_⟩
  · rintro ⟨n, v⟩ ⟨n', v'⟩ h
    simp only at h
    have h1 : n = n' := by simpa using congrFun h i
    have h2 : v = v' := by
      apply inj
      funext j
      by_cases hj : j = i
      · subst hj; rw [z, z]
      · simpa [hj] using congrFun h j
    rw [h1, h2]
  · intro u
    constructor
    · rintro ⟨⟨n, v⟩, rfl⟩ j hj
      simp only [Finset.mem_insert, not_or] at hj
      simp only [Function.update_of_ne hj.1]
      exact (sur _).1 ⟨v, rfl⟩ j hj.2
    · intro h
      obtain ⟨v, hv⟩ := (sur (Function.update u i 0)).2 (by
        intro j hj
        by_cases hji : j = i
        · subst hji; simp
        · simpa [hji] using h j (by simp [hji, hj]))
      refine ⟨(u i, v), ?_⟩
      simp [hv]
  · rintro ⟨n, v⟩
    simp only [yld, y]
    exact (hF _ _ (z v)).symm

lemma rep_seq {J1 J2 : Finset (Fin k)} {F1 F2 F'} (hd : ∀ i ∈ J1, i ∉ J2)
    (h1 : Rep J1 F1) (h2 : Rep J2 F2)
    (hF : ∀ u1 u2 : Fin k → ℕ, (∀ i, i ∉ J1 → u1 i = 0) → (∀ i, i ∉ J2 → u2 i = 0) →
      F' (u1 + u2) = F1 u1 ++ F2 u2) :
    Rep (J1 ∪ J2) F' := by
  obtain ⟨c1, g1, inj1, sur1, y1⟩ := h1
  obtain ⟨c2, g2, inj2, sur2, y2⟩ := h2
  have z1 : ∀ v, ∀ i, i ∉ J1 → g1 v i = 0 := fun v => (sur1 _).1 ⟨v, rfl⟩
  have z2 : ∀ v, ∀ i, i ∉ J2 → g2 v i = 0 := fun v => (sur2 _).1 ⟨v, rfl⟩
  refine ⟨.seq c1 c2, fun v => g1 v.1 + g2 v.2, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have e : ∀ i, g1 a i + g2 b i = g1 a' i + g2 b' i := fun i => congrFun h i
    have h1 : a = a' := inj1 (funext fun i => by
      by_cases hi : i ∈ J1
      · simpa [z2 _ i (hd i hi)] using e i
      · rw [z1 _ i hi, z1 _ i hi])
    have h2 : b = b' := inj2 (funext fun i => by
      by_cases hi : i ∈ J2
      · have : i ∉ J1 := fun h => hd i h hi
        simpa [z1 _ i this] using e i
      · rw [z2 _ i hi, z2 _ i hi])
    rw [h1, h2]
  · intro u
    constructor
    · rintro ⟨⟨a, b⟩, rfl⟩ i hi
      simp only [Finset.mem_union, not_or] at hi
      simp [z1 _ i hi.1, z2 _ i hi.2]
    · intro h
      classical
      obtain ⟨a, ha⟩ := (sur1 (fun i => if i ∈ J1 then u i else 0)).2 (by
        intro i hi; simp [hi])
      obtain ⟨b, hb⟩ := (sur2 (fun i => if i ∈ J1 then 0 else u i)).2 (by
        intro i hi
        by_cases h1 : i ∈ J1
        · simp [h1]
        · simpa [h1] using h i (by simp [h1, hi]))
      refine ⟨(a, b), ?_⟩
      funext i
      simp only [ha, hb, Pi.add_apply]
      split <;> simp
  · rintro ⟨a, b⟩
    simp only [yld, y1, y2]
    exact (hF _ _ (z1 a) (z2 b)).symm

variable (p : Fin k → ℕ → ℕ)

def lin (b : ℕ → ℕ) (u : Fin k → ℕ) (j : ℕ) : ℕ := b j + ∑ i, u i * p i j

lemma lin_update (b : ℕ → ℕ) (u : Fin k → ℕ) (i : Fin k) (n j : ℕ) (h : u i = 0) :
    lin p b (Function.update u i n) j = n * p i j + lin p b u j := by
  unfold lin
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (a := i) _ (fun i => u i * p i j) (Finset.mem_univ i)]
  simp only [Function.update_self, h, zero_mul, zero_add]
  rw [Finset.sum_congr rfl (g := fun i => u i * p i j)]
  · ring
  · intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]

lemma sum_zero {J : Finset (Fin k)} {u : Fin k → ℕ} {j : ℕ} (hu : ∀ i, i ∉ J → u i = 0)
    (hp : ∀ i ∈ J, p i j = 0) : ∑ i, u i * p i j = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h : i ∈ J
  · rw [hp i h, mul_zero]
  · rw [hu i h, zero_mul]

theorem rep_lin
    (two : ∀ i a b c, a < b → b < c → p i a = 0 ∨ p i b = 0 ∨ p i c = 0)
    (nc : ∀ i j a b c e, a < b → b < c → c < e →
      p i a = 0 ∨ p j b = 0 ∨ p i c = 0 ∨ p j e = 0) :
    ∀ (n l : ℕ) (J : Finset (Fin k)) (b : ℕ → ℕ),
      (∀ i ∈ J, ∀ j, p i j ≠ 0 → l ≤ j ∧ j ≤ l + n) →
      Rep J (fun u => seg w (lin p b u) l (n+1)) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro l J
  induction hJ : J.card generalizing J with
  | zero =>
    intro b _
    rw [Finset.card_eq_zero.1 hJ]
    exact rep_const _
  | succ m ihJ =>
  intro b supp
  by_cases ends : ∃ i ∈ J, ∀ j, p i j ≠ 0 → j = l ∨ j = l + n
  · obtain ⟨i, hi, he⟩ := ends
    rw [← Finset.insert_erase hi]
    have ih := ihJ (J.erase i) (by rw [Finset.card_erase_of_mem hi, hJ]; rfl) b
      (fun i' h' => supp i' (Finset.mem_of_mem_erase h'))
    have mid : ∀ j, l < j → j < l + n → p i j = 0 := by
      intro j h1 h2
      by_contra h
      have := he j h
      omega
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine rep_wrap (Finset.notMem_erase _ _) (pow (w l) (p i l)) [] ih ?_
      intro u r hu
      simp only [seg, lin_update p b u i r _ hu, List.append_nil, pow_nil]
      rw [pow_add', mul_comm, pow_mul']
    · refine rep_wrap (Finset.notMem_erase _ _) (pow (w l) (p i l))
        (pow (w (l+n)) (p i (l+n))) ih ?_
      intro u r hu
      obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
      have key : ∀ x : ℕ → ℕ, seg w x l (q+1+1) = pow (w l) (x l) ++
          (seg w x (l+1) q ++ pow (w (l+(q+1))) (x (l+(q+1)))) := by
        intro x
        rw [show q+1+1 = 1+q+1 by omega, seg_add, seg_add, show l+(1+q) = l+(q+1) by omega]
        simp [seg]
      simp only [key, lin_update p b u i r _ hu]
      rw [seg_congr w (y := lin p b u) (l := l+1) (n := q) (fun j h1 h2 => by
        rw [lin_update p b u i r _ hu, mid j (by omega) (by omega), mul_zero, zero_add])]
      rw [pow_add' (w l), mul_comm, pow_mul', add_comm (r * p i (l+(q+1))), pow_add',
        mul_comm r, pow_mul']
      simp only [List.append_assoc]
  · push Not at ends
    by_cases hl : ∃ i ∈ J, p i l ≠ 0
    · -- choose the largest partner of l
      let M := (Finset.Icc (l+1) (l+n)).filter (fun m => ∃ i ∈ J, p i l ≠ 0 ∧ p i m ≠ 0)
      have partner : ∀ i ∈ J, p i l ≠ 0 → ∃ m ∈ M, p i m ≠ 0 ∧ m < l + n := by
        intro i hi h
        obtain ⟨j, h1, h2, h3⟩ := ends i hi
        obtain ⟨h4, h5⟩ := supp i hi j h1
        refine ⟨j, ?_, h1, by omega⟩
        simp only [M, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨by omega, i, hi, h, h1⟩
      have hM : M.Nonempty := by
        obtain ⟨i, hi, h⟩ := hl
        obtain ⟨m, hm, _⟩ := partner i hi h
        exact ⟨m, hm⟩
      obtain ⟨q, hqM, hmax⟩ : ∃ q ∈ M, ∀ m ∈ M, m ≤ q := ⟨M.max' hM, M.max'_mem hM, fun m hm => M.le_max' m hm⟩
      have hq := hqM
      simp only [M, Finset.mem_filter, Finset.mem_Icc] at hq
      obtain ⟨⟨hq1, hq2⟩, i0, hi0, hp0, hp1⟩ := hq
      have hq3 : q < l + n := by
        obtain ⟨m', hm', h1, h2⟩ := partner i0 hi0 hp0
        rcases lt_trichotomy m' q with h | h | h
        · have hm'' := hm'
          simp only [M, Finset.mem_filter, Finset.mem_Icc] at hm''
          rcases two i0 l m' q (by omega) h with h3 | h3 | h3 <;> contradiction
        · omega
        · exact absurd (hmax m' hm') (by omega)
      obtain ⟨a, rfl⟩ : ∃ a, q = l + a := ⟨q - l, by omega⟩
      obtain ⟨c, rfl⟩ : ∃ c, n = a + c := ⟨n - a, by omega⟩
      let J1 := J.filter (fun i => ∀ j, p i j ≠ 0 → j ≤ l + a)
      let J2 := J.filter (fun i => ¬ ∀ j, p i j ≠ 0 → j ≤ l + a)
      have hJ12 : J = J1 ∪ J2 := (Finset.filter_union_filter_not_eq _ _).symm
      have s1 : ∀ i ∈ J1, ∀ j, p i j ≠ 0 → l ≤ j ∧ j ≤ l + a := by
        intro i hi j hj
        simp only [J1, Finset.mem_filter] at hi
        exact ⟨(supp i hi.1 j hj).1, hi.2 j hj⟩
      have s2 : ∀ i ∈ J2, ∀ j, p i j ≠ 0 → l + a ≤ j ∧ j ≤ l + a + c := by
        intro i hi j hj
        simp only [J2, Finset.mem_filter, not_forall] at hi
        obtain ⟨hiJ, e, he1, he2⟩ := hi
        have b1 := supp i hiJ j hj
        have b2 := supp i hiJ e he1
        refine ⟨?_, by omega⟩
        by_contra hlt
        rcases Nat.eq_or_lt_of_le b1.1 with h | h
        · subst h
          have : e ∈ M := by
            simp only [M, Finset.mem_filter, Finset.mem_Icc]
            exact ⟨by omega, i, hiJ, hj, he1⟩
          have := hmax e this
          omega
        · rcases nc i0 i l j (l+a) e h (by omega) (by omega) with h3 | h3 | h3 | h3 <;> contradiction
      rw [hJ12]
      refine rep_seq (F1 := fun u => seg w (lin p b u) l (a+1))
        (F2 := fun u => seg w (lin p (fun j => if j = l + a then 0 else b j) u) (l+a) (c+1)) ?_
        (ihn a (by omega) l J1 b s1) (ihn c (by omega) (l+a) J2 _ s2) ?_
      · intro i h1 h2
        simp only [J1, J2, Finset.mem_filter] at h1 h2
        exact h2.2 h1.2
      · intro u1 u2 hu1 hu2
        have add : ∀ j, ∑ i, (u1 + u2) i * p i j = ∑ i, u1 i * p i j + ∑ i, u2 i * p i j := by
          intro j; simp [add_mul, Finset.sum_add_distrib]
        rw [show a + c + 1 = a + 1 + c by omega]
        apply seg_share
        · intro j hj
          have : ∑ i, u2 i * p i j = 0 := sum_zero p hu2 (fun i hi => by
            by_contra h; have := s2 i hi j h; omega)
          simp only [lin, add, this, add_zero]
        · intro j hj
          have : ∑ i, u1 i * p i j = 0 := sum_zero p hu1 (fun i hi => by
            by_contra h; have := s1 i hi j h; omega)
          simp only [lin, add, this, zero_add, if_neg (show j ≠ l + a by omega)]
        · simp only [lin, add, if_true, zero_add, add_assoc]
    · push Not at hl
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | h
        · exfalso
          obtain ⟨i, hi⟩ : J.Nonempty := Finset.card_pos.1 (by omega)
          obtain ⟨j, h1, h2, h3⟩ := ends i hi
          have := supp i hi j h1
          omega
        · exact h
      obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
      rw [← Finset.empty_union J]
      refine rep_seq (F1 := fun _ => pow (w l) (b l)) (by simp) (rep_const _)
        (ihn q (by omega) (l+1) J b ?_) ?_
      · intro i hi j hj
        have h1 := supp i hi j hj
        have : j ≠ l := by rintro rfl; exact hj (hl i hi)
        omega
      · intro u1 u2 hu1 hu2
        have : u1 = 0 := funext fun i => hu1 i (by simp)
        subst this
        rw [zero_add]
        change pow (w l) (lin p b u2 l) ++ _ = _
        rw [show lin p b u2 l = b l by rw [lin, sum_zero p hu2 (fun i hi => hl i hi), add_zero]]

end seg

/-! ### Canonical exponent vectors form a recognizable cross-section -/

lemma len_pow (w : List ℕ) (n : ℕ) : (pow w n).length = n * w.length := by
  simp [pow]

def pw (ws : List (List ℕ)) (es : List ℕ) : List ℕ :=
  (List.zipWith (fun u k => (List.replicate k u).flatten) ws es).flatten

@[simp] lemma pw_nil : pw [] [] = [] := rfl
@[simp] lemma pw_cons (w ws e es) : pw (w :: ws) (e :: es) = pow w e ++ pw ws es := by
  simp [pw, pow]

def W (ws : List (List ℕ)) : Set (List ℕ) := {v | ∃ es, es.length = ws.length ∧ v = pw ws es}

lemma mem_W_cons {w ws v} : v ∈ W (w :: ws) ↔ ∃ e, ∃ v' ∈ W ws, v = pow w e ++ v' := by
  constructor
  · rintro ⟨es, hl, rfl⟩
    cases es with
    | nil => simp at hl
    | cons e es => exact ⟨e, pw ws es, ⟨es, by simpa using hl, rfl⟩, by simp⟩
  · rintro ⟨e, v', ⟨es, hl, rfl⟩, rfl⟩
    exact ⟨e :: es, by simp [hl], by simp⟩

def Canon : List (List ℕ) → List ℕ → Prop
  | w :: ws, e :: es =>
      ((w = [] ∧ e = 0) ∨ (w ≠ [] ∧ ¬ ∃ v ∈ W (w :: ws), w ++ v = pw ws es)) ∧ Canon ws es
  | _, _ => True

lemma canon_lt {w ws e e' es es'} (hw : w ≠ []) (hl' : es'.length = ws.length)
    (hc : Canon (w :: ws) (e :: es))
    (h : pow w e ++ pw ws es = pow w e' ++ pw ws es') (hlt : e < e') : False := by
  obtain ⟨r, rfl⟩ : ∃ r, e' = e + (r + 1) := ⟨e' - e - 1, by omega⟩
  rw [pow_add', List.append_assoc, List.append_cancel_left_eq, pow_succ', List.append_assoc] at h
  rcases hc.1 with h1 | h1
  · exact hw h1.1
  · exact h1.2 ⟨_, mem_W_cons.2 ⟨r, _, ⟨es', hl', rfl⟩, rfl⟩, h.symm⟩

lemma canon_inj : ∀ (ws : List (List ℕ)) (es es' : List ℕ), es.length = ws.length →
    es'.length = ws.length → Canon ws es → Canon ws es' → pw ws es = pw ws es' → es = es' := by
  intro ws
  induction ws with
  | nil =>
    intro es es' h h' _ _ _
    rw [List.length_eq_zero_iff.1 h, List.length_eq_zero_iff.1 h']
  | cons w ws ih =>
    intro es es' h h' c c' e
    cases es with
    | nil => simp at h
    | cons x es =>
    cases es' with
    | nil => simp at h'
    | cons y es' =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h h'
    rw [pw_cons, pw_cons] at e
    by_cases hw : w = []
    · subst hw
      have h1 : x = 0 := by rcases c.1 with h | h <;> simp_all
      have h2 : y = 0 := by rcases c'.1 with h | h <;> simp_all
      subst h1; subst h2
      rw [ih es es' h h' c.2 c'.2 (by simpa using e)]
    · rcases lt_trichotomy x y with hlt | rfl | hlt
      · exact (canon_lt hw h' c e hlt).elim
      · rw [ih es es' h h' c.2 c'.2 (List.append_cancel_left e)]
      · exact (canon_lt hw h c' e.symm hlt).elim

lemma canon_ex : ∀ (ws : List (List ℕ)) (v : List ℕ), v ∈ W ws →
    ∃ es, es.length = ws.length ∧ Canon ws es ∧ pw ws es = v := by
  classical
  intro ws
  induction ws with
  | nil =>
    rintro v ⟨es, h, rfl⟩
    exact ⟨es, h, by cases es <;> trivial, rfl⟩
  | cons w ws ih =>
    intro v hv
    obtain ⟨e, v', hv', rfl⟩ := mem_W_cons.1 hv
    by_cases hw : w = []
    · subst hw
      obtain ⟨es, h1, h2, h3⟩ := ih v' hv'
      exact ⟨0 :: es, by simp [h1], ⟨Or.inl ⟨rfl, rfl⟩, h2⟩, by simp [h3]⟩
    · set v := pow w e ++ v' with hvdef
      let P : ℕ → Prop := fun n => ∃ v' ∈ W ws, v = pow w n ++ v'
      have hP : P e := ⟨v', hv', rfl⟩
      have hb : ∀ n, P n → n ≤ v.length := by
        rintro n ⟨x, _, hx⟩
        rw [hx, List.length_append, len_pow]
        have : 1 ≤ w.length := List.length_pos_iff.2 hw
        nlinarith
      have hs : P (Nat.findGreatest P v.length) := Nat.findGreatest_spec (hb e hP) hP
      set m := Nat.findGreatest P v.length with hm
      obtain ⟨x, hx, hvx⟩ := hs
      obtain ⟨es, h1, h2, h3⟩ := ih x hx
      refine ⟨m :: es, by simp [h1], ⟨Or.inr ⟨hw, ?_⟩, h2⟩, by simp [h3, ← hvx]⟩
      rintro ⟨y, hy, hyx⟩
      obtain ⟨r, y', hy', rfl⟩ := mem_W_cons.1 hy
      have hP' : P (m + (r+1)) := ⟨y', hy', by
        rw [hvx, ← h3, ← hyx, pow_add', pow_succ']; simp⟩
      have := Nat.le_findGreatest (hb _ hP') hP'
      omega

/-! Finitely many left quotients -/

def quo (K : Set (List ℕ)) (u : List ℕ) : Set (List ℕ) := {v | u ++ v ∈ K}

lemma quo_append (K : Set (List ℕ)) (u v : List ℕ) : quo K (u ++ v) = quo (quo K u) v := by
  ext x; simp [quo]

def FinQ (K : Set (List ℕ)) : Prop := (Set.range (quo K)).Finite

lemma finQ_of_family {K : Set (List ℕ)} (F : Set (Set (List ℕ))) (hF : F.Finite)
    (h : ∀ u v, u ++ v ∈ K → ∃ f ∈ F, v ∈ f ∧ ∀ x ∈ f, u ++ x ∈ K) : FinQ K := by
  refine (hF.finite_subsets.image Set.sUnion).subset ?_
  rintro _ ⟨u, rfl⟩
  refine ⟨{f ∈ F | f ⊆ quo K u}, fun f hf => hf.1, ?_⟩
  ext v
  constructor
  · rintro ⟨f, hf, hv⟩
    exact hf.2 hv
  · intro hv
    obtain ⟨f, hf, h1, h2⟩ := h u v hv
    exact ⟨f, ⟨hf, h2⟩, h1⟩

def pre (s : List ℕ) (K : Set (List ℕ)) : Set (List ℕ) := {v | ∃ x ∈ K, s ++ x = v}

lemma tails_fin (w : List ℕ) (K : Set (List ℕ)) :
    {f | ∃ s, s <:+ w ∧ f = pre s K}.Finite := by
  refine ((List.finite_toSet w.tails).image (fun s => pre s K)).subset ?_
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨s, (List.mem_tails _ _).2 hs, rfl⟩

lemma finQ_pre {K : Set (List ℕ)} (w : List ℕ) (hK : FinQ K) : FinQ (pre w K) := by
  refine finQ_of_family ({f | ∃ s, s <:+ w ∧ f = pre s K} ∪ Set.range (quo K))
    ((tails_fin w K).union hK) ?_
  rintro u v ⟨k, hk, h⟩
  rcases List.append_eq_append_iff.1 h with ⟨a, h1, h2⟩ | ⟨a, h1, h2⟩
  · -- u = w ++ a, k = a ++ v
    refine ⟨quo K a, Or.inr ⟨a, rfl⟩, by simpa [quo, ← h2] using hk, ?_⟩
    intro x hx
    exact ⟨a ++ x, hx, by simp [h1]⟩
  · -- w = u ++ a, v = a ++ k
    refine ⟨pre a K, Or.inl ⟨a, ⟨u, h1.symm⟩, rfl⟩, ⟨k, hk, h2.symm⟩, ?_⟩
    rintro x ⟨y, hy, rfl⟩
    exact ⟨y, hy, by simp [h1]⟩

lemma pow_split {w u a : List ℕ} : ∀ e, pow w e = u ++ a →
    (u = pow w e ∧ a = []) ∨ ∃ i j r s, u = pow w i ++ r ∧ a = s ++ pow w j ∧ r ++ s = w := by
  intro e
  induction e generalizing u with
  | zero =>
    intro h
    left
    simpa [eq_comm] using h
  | succ e ih =>
    intro h
    rw [pow_succ'] at h
    rcases List.append_eq_append_iff.1 h with ⟨x, h1, h2⟩ | ⟨x, h1, h2⟩
    · rcases ih h2 with ⟨h3, h4⟩ | ⟨i, j, r, s, h3, h4, h5⟩
      · left; exact ⟨by rw [h1, h3, pow_succ'], h4⟩
      · right; exact ⟨i+1, j, r, s, by rw [h1, h3, pow_succ']; simp, h4, h5⟩
    · right; exact ⟨0, e, u, x, by simp, h2, h1.symm⟩

lemma finQ_star {ws : List (List ℕ)} (w : List ℕ) (hK : FinQ (W ws)) : FinQ (W (w :: ws)) := by
  refine finQ_of_family ({f | ∃ s, s <:+ w ∧ f = pre s (W (w :: ws))} ∪ Set.range (quo (W ws)))
    ((tails_fin w _).union hK) ?_
  rintro u v h
  obtain ⟨e, k, hk, h⟩ := mem_W_cons.1 h
  rcases List.append_eq_append_iff.1 h with ⟨a, h1, h2⟩ | ⟨a, h1, h2⟩
  · -- pow = u ++ a, v = a ++ k
    rcases pow_split e h1 with ⟨h3, h4⟩ | ⟨i, j, r, s, h3, h4, h5⟩
    · refine ⟨quo (W ws) [], Or.inr ⟨[], rfl⟩, by simpa [quo, h2, h4] using hk, ?_⟩
      intro x hx
      exact mem_W_cons.2 ⟨e, x, hx, by rw [h3]⟩
    · refine ⟨pre s (W (w :: ws)), Or.inl ⟨s, ⟨r, h5⟩, rfl⟩,
        ⟨pow w j ++ k, mem_W_cons.2 ⟨j, k, hk, rfl⟩, by simp [h2, h4]⟩, ?_⟩
      rintro x ⟨y, hy, rfl⟩
      obtain ⟨q, y', hy', rfl⟩ := mem_W_cons.1 hy
      refine mem_W_cons.2 ⟨i + (1 + q), y', hy', ?_⟩
      rw [pow_add', pow_add', pow_one', h3, ← h5]
      simp
  · -- u = pow ++ a, k = a ++ v
    refine ⟨quo (W ws) a, Or.inr ⟨a, rfl⟩, by simpa [quo, ← h2] using hk, ?_⟩
    intro x hx
    exact mem_W_cons.2 ⟨e, a ++ x, hx, by simp [h1]⟩

lemma finQ_W : ∀ ws, FinQ (W ws) := by
  intro ws
  induction ws with
  | nil =>
    refine finQ_of_family {{[]}} (Set.finite_singleton _) ?_
    rintro u v ⟨es, h, h'⟩
    have : es = [] := List.length_eq_zero_iff.1 h
    subst this
    simp at h'
    refine ⟨{[]}, rfl, h'.2, ?_⟩
    rintro x rfl
    exact ⟨[], rfl, by simp [h'.1]⟩
  | cons w ws ih => exact finQ_star w ih

/-! Eventually periodic behaviour in every coordinate -/

def Per (Q : ℕ → ℕ → Prop) : Prop := ∃ t p, 0 < p ∧ ∀ t' ≥ t, ∀ m, 0 < m → Q t' (p * m)

lemma Per.and {Q R : ℕ → ℕ → Prop} (h : Per Q) (h' : Per R) : Per (fun t p => Q t p ∧ R t p) := by
  obtain ⟨t, p, hp, h⟩ := h
  obtain ⟨t', p', hp', h'⟩ := h'
  refine ⟨max t t', p * p', Nat.mul_pos hp hp', fun s hs m hm => ⟨?_, ?_⟩⟩
  · rw [mul_assoc]; exact h s (le_trans (le_max_left _ _) hs) _ (Nat.mul_pos hp' hm)
  · rw [mul_comm p, mul_assoc]; exact h' s (le_trans (le_max_right _ _) hs) _ (Nat.mul_pos hp hm)

lemma Per.mono {Q R : ℕ → ℕ → Prop} (h : Per Q) (i : ∀ t p, Q t p → R t p) : Per R := by
  obtain ⟨t, p, hp, h⟩ := h
  exact ⟨t, p, hp, fun s hs m hm => i _ _ (h s hs m hm)⟩

lemma per_true : Per (fun _ _ => True) := ⟨0, 1, one_pos, fun _ _ _ _ => trivial⟩

lemma per_of {Q : ℕ → ℕ → Prop} {t p : ℕ} (hp : 0 < p) (h : Q t p)
    (m1 : ∀ t t' p, t ≤ t' → Q t p → Q t' p) (m2 : ∀ t p q, Q t p → Q t q → Q t (p+q)) : Per Q := by
  refine ⟨t, p, hp, fun s hs m hm => ?_⟩
  refine m1 t s _ hs ?_
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · simpa using h
    · rw [Nat.mul_succ]; exact m2 _ _ _ (ih h0) h

lemma per_quo {K : Set (List ℕ)} (hK : FinQ K) (u : List ℕ) :
    Per (fun t p => ∀ e ≥ t, ∀ A, quo K (A ++ pow u e) = quo K (A ++ pow u (e+p))) := by
  haveI : Finite (Set.range (quo K)) := hK
  let F : ℕ → (Set.range (quo K) → Set.range (quo K)) := fun e q =>
    ⟨quo q.1 (pow u e), by
      obtain ⟨_, A, rfl⟩ := q
      exact ⟨A ++ pow u e, quo_append _ _ _⟩⟩
  obtain ⟨a, b, hab, h⟩ := Finite.exists_ne_map_eq_of_infinite F
  have main : ∀ a b, a < b → F a = F b →
      Per (fun t p => ∀ e ≥ t, ∀ A, quo K (A ++ pow u e) = quo K (A ++ pow u (e+p))) := by
    intro a b hlt h
    refine per_of (t := a) (p := b - a) (by omega) ?_ ?_ ?_
    · intro e he A
      obtain ⟨r, rfl⟩ : ∃ r, e = a + r := ⟨e - a, by omega⟩
      have h1 : quo (quo K A) (pow u a) = quo (quo K A) (pow u b) :=
        congrArg Subtype.val (congrFun h ⟨quo K A, A, rfl⟩)
      rw [show a + r + (b - a) = b + r by omega, pow_add', pow_add', ← List.append_assoc,
        ← List.append_assoc, quo_append, quo_append K (A ++ pow u b), quo_append, quo_append K A, h1]
    · intro t t' p h1 h2 e he A
      exact h2 e (by omega) A
    · intro t p q h1 h2 e he A
      rw [h1 e he A, h2 (e+p) (by omega) A, add_assoc]
  rcases Nat.lt_or_gt_of_ne hab with h1 | h1
  · exact main a b h1 h
  · exact main b a h1 h.symm

lemma pw_at : ∀ (ws : List (List ℕ)) (l1 l2 : List ℕ) (e0 : ℕ), (l1 ++ e0 :: l2).length = ws.length →
    ∃ A, ∃ u ∈ ws, ∃ B, ∀ e, pw ws (l1 ++ e :: l2) = A ++ pow u e ++ B := by
  intro ws
  induction ws with
  | nil => intro l1 l2 e0 h; simp at h
  | cons w ws ih =>
    intro l1 l2 e0 h
    cases l1 with
    | nil => exact ⟨[], w, by simp, pw ws l2, fun e => by simp⟩
    | cons x l1 =>
      obtain ⟨A, u, hu, B, hB⟩ := ih l1 l2 e0 (by simpa using h)
      exact ⟨pow w x ++ A, u, by simp [hu], B, fun e => by simp [hB]⟩

lemma per_mem {K : Set (List ℕ)} (hK : FinQ K) (ws : List (List ℕ)) :
    Per (fun t p => ∀ l1 l2 e, (l1 ++ e :: l2).length = ws.length → t ≤ e →
      (pw ws (l1 ++ e :: l2) ∈ K ↔ pw ws (l1 ++ (e+p) :: l2) ∈ K)) := by
  have h : ∀ us : List (List ℕ), Per (fun t p => ∀ u ∈ us, ∀ e ≥ t, ∀ A,
      quo K (A ++ pow u e) = quo K (A ++ pow u (e+p))) := by
    intro us
    induction us with
    | nil => exact per_true.mono (fun _ _ _ => by simp)
    | cons u us ih =>
      refine ((per_quo hK u).and ih).mono ?_
      rintro t p ⟨h1, h2⟩ v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact h1
      · exact h2 v hv
  refine (h ws).mono ?_
  intro t p h l1 l2 e hl he
  obtain ⟨A, u, hu, B, hB⟩ := pw_at ws l1 l2 e hl
  rw [hB, hB]
  have := h u hu e he A
  exact iff_of_eq (congrArg (fun s => B ∈ s) this)

lemma per_canon : ∀ ws : List (List ℕ),
    Per (fun t p => ∀ l1 l2 e, (l1 ++ e :: l2).length = ws.length → t ≤ e →
      (Canon ws (l1 ++ e :: l2) ↔ Canon ws (l1 ++ (e+p) :: l2))) := by
  intro ws
  induction ws with
  | nil => exact per_true.mono (fun _ _ _ l1 l2 e h => by simp at h)
  | cons w ws ih =>
    have one : Per (fun t _ => 1 ≤ t) := ⟨1, 1, one_pos, fun _ h _ _ => h⟩
    refine ((one.and ih).and (per_mem (finQ_pre w (finQ_W (w :: ws))) ws)).mono ?_
    rintro t p ⟨⟨h0, h1⟩, h2⟩ l1 l2 e hl he
    cases l1 with
    | nil =>
      simp only [List.nil_append, Canon]
      have a : ¬ e = 0 := by omega
      have b : ¬ e + p = 0 := by omega
      simp only [a, b, and_false, false_or]
    | cons x l1 =>
      have hl' : (l1 ++ e :: l2).length = ws.length := by simpa using hl
      have h3 := h1 l1 l2 e hl' he
      have h4 := h2 l1 l2 e hl' he
      simp only [pre, Set.mem_setOf_eq] at h4
      simp only [List.cons_append, Canon, h3, h4]

/-! ### From a stratified partition to an unambiguous grammar -/

section back
variable {d : ℕ}

def ext0 (x : Fin d → ℕ) (j : ℕ) : ℕ := if h : j < d then x ⟨j, h⟩ else 0

lemma seg_shift (w : ℕ → List ℕ) (x : ℕ → ℕ) (l n : ℕ) :
    seg w x (l+1) n = seg (fun j => w (j+1)) (fun j => x (j+1)) l n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => simp only [seg, ih]

lemma pw_seg : ∀ (ws : List (List ℕ)) (es : List ℕ), es.length = ws.length →
    pw ws es = seg (fun j => ws.getD j []) (fun j => es.getD j 0) 0 ws.length := by
  intro ws
  induction ws with
  | nil => intro es h; rw [List.length_eq_zero_iff.1 h]; rfl
  | cons w ws ih =>
    intro es h
    cases es with
    | nil => simp at h
    | cons e es =>
      rw [pw_cons, ih es (by simpa using h), List.length_cons]
      simp only [seg, seg_shift, List.getD_cons_zero, List.getD_cons_succ]

lemma words_seg (ws : List (List ℕ)) (hd : ws.length = d) (x : Fin d → ℕ) :
    pw ws (List.ofFn x) = seg (fun j => ws.getD j []) (ext0 x) 0 (d+1) := by
  rw [pw_seg ws _ (by simp [hd]), hd, seg_add]
  simp only [seg, zero_add]
  rw [show ws.getD d [] = [] by simp [List.getD, hd.le]]
  simp only [pow_nil, List.append_nil]
  apply seg_congr
  intro j _ hj
  have hj' : j < d := by omega
  simp [ext0, hj', List.getD]

lemma piece_rep (ws : List (List ℕ)) (hd : ws.length = d) {k : ℕ}
    (P : (Fin k → ℕ) →+ (Fin d → ℕ)) (b : Fin d → ℕ)
    (two : ∀ i a b c, a < b → b < c → P (Pi.single i 1) a = 0 ∨ P (Pi.single i 1) b = 0 ∨
      P (Pi.single i 1) c = 0)
    (nc : ∀ i j a b c e, a < b → b < c → c < e → P (Pi.single i 1) a = 0 ∨
      P (Pi.single j 1) b = 0 ∨ P (Pi.single i 1) c = 0 ∨ P (Pi.single j 1) e = 0)
    (p : ℕ) (r : Fin k → ℕ) (J : Finset (Fin k)) :
    Rep J (fun u => pw ws (List.ofFn (b + P (r + p • u)))) := by
  let q : Fin k → ℕ → ℕ := fun i => ext0 (p • P (Pi.single i 1))
  have qz : ∀ i j, q i j ≠ 0 → ∃ h : j < d, P (Pi.single i 1) ⟨j, h⟩ ≠ 0 := by
    intro i j h
    by_cases hj : j < d
    · refine ⟨hj, fun h0 => h ?_⟩
      simp [q, ext0, hj, h0]
    · simp [q, ext0, hj] at h
  have h := rep_lin (fun j => ws.getD j []) q
    (by
      intro i a b c hab hbc
      by_contra hcon
      push Not at hcon
      obtain ⟨ha, h1⟩ := qz _ _ hcon.1
      obtain ⟨hb, h2⟩ := qz _ _ hcon.2.1
      obtain ⟨hc, h3⟩ := qz _ _ hcon.2.2
      rcases two i ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ hab hbc with h | h | h <;> contradiction)
    (by
      intro i j a b c e hab hbc hce
      by_contra hcon
      push Not at hcon
      obtain ⟨ha, h1⟩ := qz _ _ hcon.1
      obtain ⟨hb, h2⟩ := qz _ _ hcon.2.1
      obtain ⟨hc, h3⟩ := qz _ _ hcon.2.2.1
      obtain ⟨he, h4⟩ := qz _ _ hcon.2.2.2
      rcases nc i j ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨e, he⟩ hab hbc hce with h | h | h | h <;> contradiction)
    d 0 J (ext0 (b + P r))
    (by
      intro i _ j hj
      obtain ⟨h, _⟩ := qz i j hj
      omega)
  have e : (fun u => pw ws (List.ofFn (b + P (r + p • u)))) =
      fun u => seg (fun j => ws.getD j []) (lin q (ext0 (b + P r)) u) 0 (d+1) := by
    funext u
    rw [words_seg ws hd]
    apply seg_congr
    intro j _ _
    by_cases hj : j < d
    · simp only [ext0, hj, dif_pos, lin, q, map_add, map_nsmul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [P_apply P u, Finset.mul_sum, add_assoc]
      congr 2
      exact Finset.sum_congr rfl fun i _ => by ring
    · simp [ext0, hj, lin, q]
  rw [e]
  exact h

lemma rdec_ex {t p : ℕ} (hp : 0 < p) (v : ℕ) :
    ∃ r, r < t + p ∧ ∃ u, v = r + p * u ∧ (r < t → u = 0) := by
  by_cases h : v < t
  · exact ⟨v, by omega, 0, by simp, fun _ => rfl⟩
  · refine ⟨t + (v - t) % p, by have := Nat.mod_lt (v - t) hp; omega, (v - t) / p, ?_, ?_⟩
    · have := Nat.mod_add_div (v - t) p
      omega
    · intro h; omega

lemma rdec_le {t p r r' u u' : ℕ} (hr : r < t + p) (hu' : r' < t → u' = 0)
    (h : r + p * u = r' + p * u') : u' ≤ u := by
  by_contra hlt
  obtain ⟨q, rfl⟩ : ∃ q, u' = u + 1 + q := ⟨u' - u - 1, by omega⟩
  have h1 : t ≤ r' := by
    by_contra h2
    have := hu' (by omega)
    omega
  have h2 : p * (u + 1 + q) = p * u + p + p * q := by ring
  omega

lemma rdec_uniq {t p r r' u u' : ℕ} (hr : r < t + p) (hr' : r' < t + p)
    (hu : r < t → u = 0) (hu' : r' < t → u' = 0)
    (h : r + p * u = r' + p * u') : r = r' ∧ u = u' := by
  have h1 := le_antisymm (rdec_le hr' hu h.symm) (rdec_le hr hu' h)
  subst h1
  exact ⟨by omega, rfl⟩

/-- canonical vectors -/
def Can (ws : List (List ℕ)) : Set (Fin d → ℕ) := {x | Canon ws (List.ofFn x)}

lemma words_inj (ws : List (List ℕ)) (hd : ws.length = d) {x y : Fin d → ℕ}
    (hx : x ∈ Can ws) (hy : y ∈ Can ws) (h : pw ws (List.ofFn x) = pw ws (List.ofFn y)) :
    x = y :=
  List.ofFn_injective (canon_inj ws _ _ (by simp [hd]) (by simp [hd]) hx hy h)

lemma set_eq_split {l : List ℕ} {n v : ℕ} (h : n < l.length) :
    l.set n v = l.take n ++ v :: l.drop (n+1) := by
  rw [List.set_eq_take_append_cons_drop, if_pos h]

lemma ofFn_update (x : Fin d → ℕ) (i : Fin d) (v : ℕ) :
    List.ofFn (Function.update x i v) =
      (List.ofFn x).take i ++ v :: (List.ofFn x).drop (i+1) := by
  rw [← set_eq_split]
  · apply List.ext_getElem
    · simp
    · intro n h1 h2
      simp only [List.getElem_ofFn, List.getElem_set, Function.update_apply, Fin.ext_iff]
      by_cases h : n = i
      · simp [h]
      · simp [h, Ne.symm h]
  · simp

lemma can_shift (ws : List (List ℕ)) (hd : ws.length = d) :
    ∃ t p, 0 < p ∧ ∀ (x y : Fin d → ℕ), (∀ i, y i = 0 ∨ t ≤ x i) →
      (x ∈ Can ws ↔ x + p • y ∈ Can ws) := by
  classical
  obtain ⟨t, p, hp, h⟩ := per_canon ws
  refine ⟨t, p, hp, ?_⟩
  have one : ∀ (x : Fin d → ℕ) i c, t ≤ x i →
      (x ∈ Can ws ↔ Function.update x i (x i + p * c) ∈ Can ws) := by
    intro x i c hx
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp
    · have h1 := h t le_rfl c hc ((List.ofFn x).take i) ((List.ofFn x).drop (i+1)) (x i)
        (by rw [← ofFn_update]; simp [hd]) hx
      rw [← ofFn_update, ← ofFn_update, Function.update_eq_self] at h1
      exact h1
  intro x y hy
  have key : ∀ s : Finset (Fin d),
      (x ∈ Can ws ↔ (fun i => x i + if i ∈ s then p * y i else 0) ∈ Can ws) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [ih]
      rcases hy a with h0 | h0
      · have : (fun i => x i + if i ∈ insert a s then p * y i else 0) =
            (fun i => x i + if i ∈ s then p * y i else 0) := by
          funext i
          by_cases hi : i = a
          · subst hi; simp [h0]
          · simp [hi]
        rw [this]
      · rw [one _ a (y a) (by simp [ha, h0])]
        have : (fun i => x i + if i ∈ insert a s then p * y i else 0) =
            Function.update (fun i => x i + if i ∈ s then p * y i else 0) a
              ((x a + if a ∈ s then p * y a else 0) + p * y a) := by
          funext i
          by_cases hi : i = a
          · subst hi; simp [ha]
          · simp [hi]
        rw [this]
  have := key Finset.univ
  have e : x + p • y = fun i => x i + p * y i := rfl
  rw [e]
  simpa using this

def Coded (ws : List (List ℕ)) (Z : Set (Fin d → ℕ)) : Prop :=
  Z ⊆ Can ws ∧ ∃ c, Function.Injective (yld c) ∧
    ∀ v, v ∈ Set.range (yld c) ↔ ∃ x ∈ Z, pw ws (List.ofFn x) = v

lemma coded_empty (ws : List (List ℕ)) : Coded (d := d) ws ∅ := by
  refine ⟨Set.empty_subset _, .void, by intro a; exact Empty.elim a, fun v => ?_⟩
  constructor
  · rintro ⟨a, _⟩; exact Empty.elim a
  · rintro ⟨x, hx, _⟩; exact hx.elim

lemma coded_union (ws : List (List ℕ)) (hd : ws.length = d) {Y Z : Set (Fin d → ℕ)}
    (hY : Coded ws Y) (hZ : Coded ws Z) (dis : ∀ x ∈ Y, x ∉ Z) : Coded ws (Y ∪ Z) := by
  obtain ⟨sY, c, ic, rc⟩ := hY
  obtain ⟨sZ, c', ic', rc'⟩ := hZ
  have ne : ∀ a b, yld c a ≠ yld c' b := by
    intro a b h
    obtain ⟨x, hx, h1⟩ := (rc _).1 ⟨a, rfl⟩
    obtain ⟨y, hy, h2⟩ := (rc' _).1 ⟨b, rfl⟩
    have := words_inj ws hd (sY hx) (sZ hy) (by rw [h1, h2, h])
    subst this
    exact dis _ hx hy
  refine ⟨Set.union_subset sY sZ, .alt c c', ?_, ?_⟩
  · rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (ic h)
    · exact (ne _ _ h).elim
    · exact (ne _ _ (Eq.symm h)).elim
    · exact congrArg Sum.inr (ic' h)
  · intro v
    constructor
    · rintro ⟨a | a, rfl⟩
      · obtain ⟨x, hx, h⟩ := (rc _).1 ⟨a, rfl⟩
        exact ⟨x, Or.inl hx, h⟩
      · obtain ⟨x, hx, h⟩ := (rc' _).1 ⟨a, rfl⟩
        exact ⟨x, Or.inr hx, h⟩
    · rintro ⟨x, hx | hx, h⟩
      · obtain ⟨a, ha⟩ := (rc v).2 ⟨x, hx, h⟩
        exact ⟨Sum.inl a, ha⟩
      · obtain ⟨a, ha⟩ := (rc' v).2 ⟨x, hx, h⟩
        exact ⟨Sum.inr a, ha⟩

lemma coded_biUnion (ws : List (List ℕ)) (hd : ws.length = d) {ι : Type*} (s : Finset ι)
    (Z : ι → Set (Fin d → ℕ)) (hZ : ∀ i ∈ s, Coded ws (Z i))
    (dis : ∀ i ∈ s, ∀ j ∈ s, ∀ x ∈ Z i, x ∈ Z j → i = j) :
    Coded ws {x | ∃ i ∈ s, x ∈ Z i} := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coded_empty ws
  | insert a s ha ih =>
    have h1 := ih (fun i hi => hZ i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj => dis i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
    have h2 := coded_union ws hd (hZ a (Finset.mem_insert_self _ _)) h1 (by
      rintro x hx ⟨i, hi, hx'⟩
      have := dis a (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi) x hx hx'
      subst this
      exact ha hi)
    convert h2 using 1
    ext x
    simp

lemma coded_linear (ws : List (List ℕ)) (hd : ws.length = d) {k : ℕ}
    (P : (Fin k → ℕ) →+ (Fin d → ℕ)) (b : Fin d → ℕ) (inj : Function.Injective P)
    (two : ∀ i a b c, a < b → b < c → P (Pi.single i 1) a = 0 ∨ P (Pi.single i 1) b = 0 ∨
      P (Pi.single i 1) c = 0)
    (nc : ∀ i j a b c e, a < b → b < c → c < e → P (Pi.single i 1) a = 0 ∨
      P (Pi.single j 1) b = 0 ∨ P (Pi.single i 1) c = 0 ∨ P (Pi.single j 1) e = 0) :
    Coded ws ({x | ∃ u, x = b + P u} ∩ Can ws) := by
  classical
  obtain ⟨t, p, hp, shift⟩ := can_shift ws hd
  let Good : (Fin k → Fin (t+p)) → (Fin k → ℕ) → Prop := fun r u => ∀ i, (r i : ℕ) < t → u i = 0
  let vec : (Fin k → Fin (t+p)) → (Fin k → ℕ) → (Fin k → ℕ) := fun r u => (fun i => (r i : ℕ)) + p • u
  have uniq : ∀ r r' u u', Good r u → Good r' u' → vec r u = vec r' u' → r = r' ∧ u = u' := by
    intro r r' u u' h h' e
    have := fun i => rdec_uniq (r i).2 (r' i).2 (h i) (h' i) (by simpa [vec] using congrFun e i)
    exact ⟨funext fun i => Fin.ext (this i).1, funext fun i => (this i).2⟩
  have canr : ∀ r u, Good r u →
      (b + P (fun i => (r i : ℕ)) ∈ Can ws ↔ b + P (vec r u) ∈ Can ws) := by
    intro r u hu
    have := shift (b + P (fun i => (r i : ℕ))) (P u) (by
      intro j
      by_cases h : P u j = 0
      · exact Or.inl h
      · right
        rw [P_apply] at h
        obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        have h1 : u i ≠ 0 := left_ne_zero_of_mul hi
        have h2 : P (Pi.single i 1) j ≠ 0 := right_ne_zero_of_mul hi
        have h3 : t ≤ (r i : ℕ) := by
          by_contra h3
          exact h1 (hu i (by omega))
        have h4 : (r i : ℕ) * P (Pi.single i 1) j ≤ P (fun i => (r i : ℕ)) j := by
          rw [P_apply P (fun i => (r i : ℕ))]
          exact Finset.single_le_sum (f := fun i => (r i : ℕ) * P (Pi.single i 1) j)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have h5 : (r i : ℕ) ≤ (r i : ℕ) * P (Pi.single i 1) j :=
          Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h2)
        simp only [Pi.add_apply]
        omega)
    rw [this]
    simp only [vec, map_add, map_nsmul, add_assoc]
  let Z : (Fin k → Fin (t+p)) → Set (Fin d → ℕ) := fun r =>
    {x | b + P (fun i => (r i : ℕ)) ∈ Can ws ∧ ∃ u, Good r u ∧ x = b + P (vec r u)}
  have hZ : ∀ r ∈ (Finset.univ : Finset (Fin k → Fin (t+p))), Coded ws (Z r) := by
    intro r _
    by_cases hr : b + P (fun i => (r i : ℕ)) ∈ Can ws
    · have sub : Z r ⊆ Can ws := by
        rintro x ⟨_, u, hu, rfl⟩
        exact (canr r u hu).1 hr
      obtain ⟨c, g, ig, sg, yg⟩ := piece_rep ws hd P b two nc p (fun i => (r i : ℕ))
        (Finset.univ.filter fun i => t ≤ (r i : ℕ))
      have gg : ∀ v, Good r (g v) := fun v i hi =>
        (sg _).1 ⟨v, rfl⟩ i (by simp; omega)
      refine ⟨sub, c, ?_, ?_⟩
      · intro v v' h
        rw [yg, yg] at h
        have h1 := words_inj ws hd ((canr r _ (gg v)).1 hr) ((canr r _ (gg v')).1 hr) h
        exact ig (uniq r r _ _ (gg v) (gg v') (inj (add_left_cancel h1))).2
      · intro w
        constructor
        · rintro ⟨v, rfl⟩
          exact ⟨_, ⟨hr, g v, gg v, rfl⟩, (yg v).symm⟩
        · rintro ⟨x, ⟨_, u, hu, rfl⟩, rfl⟩
          obtain ⟨v, rfl⟩ := (sg u).2 (by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact hu i (by omega))
          exact ⟨v, yg v⟩
    · have : Z r = ∅ := by
        ext x; simp only [Z, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hr h.1
      rw [this]; exact coded_empty ws
  have := coded_biUnion ws hd Finset.univ Z hZ (by
    rintro r _ r' _ x ⟨_, u, hu, rfl⟩ ⟨_, u', hu', h⟩
    exact (uniq r r' u u' hu hu' (inj (add_left_cancel h))).1)
  convert this using 1
  ext x
  constructor
  · rintro ⟨⟨v, rfl⟩, hx⟩
    choose r hr u hu hu' using fun i => rdec_ex (t := t) hp (v i)
    have hv : v = vec (fun i => ⟨r i, hr i⟩) u := funext fun i => by simp [vec, hu i]
    rw [hv] at hx ⊢
    exact ⟨_, Finset.mem_univ _, (canr _ u hu').2 hx, u, hu', rfl⟩
  · rintro ⟨r, _, hr, u, hu, rfl⟩
    exact ⟨⟨_, rfl⟩, (canr r u hu).1 hr⟩

end back

/-- The set-level goodness and partition predicates of H1. -/
def GoodP {d : ℕ} (k : ℕ) (P : (Fin k → ℕ) →+ (Fin d → ℕ)) : Prop :=
  let p := fun i : Fin k => P (Pi.single i 1)
  Function.Injective P ∧
  (∀ i a b c, a < b → b < c → p i a = 0 ∨ p i b = 0 ∨ p i c = 0) ∧
  (∀ i j a b c e, a < b → b < c → c < e →
    p i a = 0 ∨ p j b = 0 ∨ p i c = 0 ∨ p j e = 0)

def PartP {d : ℕ} (S : Set (Fin d → ℕ)) (L : Set (Fin d → ℕ) → Prop) : Prop :=
  ∃ A : Set (Set (Fin d → ℕ)), A.Finite ∧ (∀ x, x ∈ S ↔ ∃ U ∈ A, x ∈ U) ∧
    (∀ U ∈ A, ∀ V ∈ A, ∀ x ∈ U, x ∈ V → U = V) ∧ ∀ U ∈ A, L U

def LinP {d : ℕ} (U : Set (Fin d → ℕ)) : Prop :=
  ∃ (k : ℕ) (P : (Fin k → ℕ) →+ (Fin d → ℕ)) (b : Fin d → ℕ),
    GoodP k P ∧ U = {x | ∃ u, x = b + P u}

theorem backward {d : ℕ} (L : Set (List ℕ)) (ws : List (List ℕ)) (hd : ws.length = d)
    (cover : ∀ w ∈ L, ∃ x : Fin d → ℕ, w = pw ws (List.ofFn x))
    (hS : PartP {x : Fin d → ℕ | pw ws (List.ofFn x) ∈ L} LinP) :
    ∃ H, ValidCFG H ∧ IsUnambiguous H ∧ language H = L := by
  classical
  obtain ⟨A, fA, sA, dA, lA⟩ := hS
  have h := coded_biUnion ws hd fA.toFinset (fun U => U ∩ Can ws) (by
      intro U hU
      obtain ⟨k, P, b, ⟨inj, two, nc⟩, rfl⟩ := lA U (fA.mem_toFinset.1 hU)
      exact coded_linear ws hd P b inj two nc)
    (fun U hU V hV x hx hy => dA U (fA.mem_toFinset.1 hU) V (fA.mem_toFinset.1 hV) x hx.1 hy.1)
  obtain ⟨_, c, inj, rc⟩ := h
  obtain ⟨H, h1, h2, h3⟩ := code_grammar c inj
  refine ⟨H, h1, h2, ?_⟩
  rw [h3]
  ext w
  rw [rc]
  constructor
  · rintro ⟨x, ⟨U, hU, hx, _⟩, rfl⟩
    exact (sA x).2 ⟨U, fA.mem_toFinset.1 hU, hx⟩
  · intro hw
    obtain ⟨x, rfl⟩ := cover w hw
    obtain ⟨es, hl, hc, he⟩ := canon_ex ws _ ⟨List.ofFn x, by simp [hd], rfl⟩
    have hl' : es.length = d := hl.trans hd
    subst hl'
    have ho : List.ofFn es.get = es := List.ofFn_get es
    have hy : es.get ∈ {x : Fin es.length → ℕ | pw ws (List.ofFn x) ∈ L} := by
      change pw ws (List.ofFn es.get) ∈ L
      rw [ho, he]; exact hw
    obtain ⟨U, hU, hxU⟩ := (sA _).1 hy
    refine ⟨es.get, ⟨U, fA.mem_toFinset.2 hU, hxU, ?_⟩, by rw [ho, he]⟩
    change Canon ws (List.ofFn es.get)
    rw [ho]; exact hc

/-! ### Semilinear sets are finite disjoint unions of free linear sets -/

section semi
open OMA.R_bounded_cfl_inherent_ambiguity_decidable_R1 (refinePieces)

def FreeP {d : ℕ} (U : Set (Fin d → ℕ)) : Prop :=
  ∃ (k : ℕ) (P : (Fin k → ℕ) →+ (Fin d → ℕ)) (b : Fin d → ℕ),
    Function.Injective P ∧ U = {x | ∃ u, x = b + P u}

lemma dickson {α σ : Type} [Finite σ] (Φ : α → (σ → ℕ)) (A : Set α) :
    ∃ B : Set α, B.Finite ∧ B ⊆ A ∧ ∀ x ∈ A, ∃ b ∈ B, Φ b ≤ Φ x := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨a0, _⟩
  · exact ⟨∅, Set.finite_empty, Set.Subset.rfl, fun x hx => hx.elim⟩
  haveI : Nonempty α := ⟨a0⟩
  let P : (σ → ℕ) → Prop := fun m => ∃ a ∈ A, Φ a = m
  have fin : {m | Minimal P m}.Finite :=
    WellQuasiOrderedLE.finite_of_isAntichain (setOf_minimal_antichain P)
  have hP : ∀ m, Minimal P m → ∃ a, a ∈ A ∧ Φ a = m := fun m h => h.prop
  choose! g hg using hP
  refine ⟨g '' {m | Minimal P m}, fin.image _, ?_, ?_⟩
  · rintro _ ⟨m, hm, rfl⟩
    exact (hg m hm).1
  · intro x hx
    obtain ⟨m, hle, hm⟩ := exists_minimal_le_of_wellFoundedLT P (Φ x) ⟨x, hx, rfl⟩
    exact ⟨g m, ⟨m, hm, rfl⟩, by rw [(hg m hm).2]; exact hle⟩

lemma extE {n : ℕ} (J : Set (Fin n)) :
    ∃ (l : ℕ) (E : (Fin l → ℕ) →+ (Fin n → ℕ)), Function.Injective E ∧
      (∀ u, (∃ v, E v = u) ↔ ∀ j, j ∉ J → u j = 0) ∧
      ∀ i : Fin l, ∃ j : Fin n, E (Pi.single i 1) = Pi.single j 1 := by
  classical
  let l := Fintype.card J
  let e : J ≃ Fin l := Fintype.equivFin J
  let E : (Fin l → ℕ) →+ (Fin n → ℕ) := {
    toFun := fun u i => if h : i ∈ J then u (e ⟨i,h⟩) else 0
    map_zero' := by ext i; simp
    map_add' := by
      intro a b
      ext i
      by_cases h : i ∈ J <;> simp [h] }
  have ev : ∀ u (i : Fin n), E u i = if h : i ∈ J then u (e ⟨i,h⟩) else 0 := fun _ _ => rfl
  have read : ∀ u (a : Fin l), E u (e.symm a).val = u a := by
    intro u a
    rw [ev, dif_pos (e.symm a).property]
    simp
  refine ⟨l, E, ?_, ?_, ?_⟩
  rotate_left 2
  · intro i
    refine ⟨(e.symm i).val, ?_⟩
    funext j
    by_cases h : j ∈ J
    · have eq : e ⟨j,h⟩ = i ↔ j = (e.symm i).val := by
        rw [← e.eq_symm_apply, Subtype.ext_iff]
      simp only [ev, dif_pos h, Pi.single_apply, eq]
    · have ne : j ≠ (e.symm i).val := fun he => h (he.symm ▸ (e.symm i).property)
      rw [ev, dif_neg h, Pi.single_apply, if_neg ne]
  · intro u v h
    funext a
    rw [← read u a, h, read]
  · intro u
    constructor
    · rintro ⟨v, rfl⟩ j hj
      rw [ev, dif_neg hj]
    · intro h
      refine ⟨fun a => u (e.symm a).val, ?_⟩
      funext i
      by_cases hi : i ∈ J
      · rw [ev, dif_pos hi]; simp
      · rw [ev, dif_neg hi, h i hi]

lemma common_periods {d n N : ℕ} (β : Fin N → (Fin d → ℕ)) (Q : (Fin n → ℕ) →+ (Fin d → ℕ)) :
    PartP {x | ∃ i u, x = β i + Q u} FreeP := by
  classical
  let Bad : Fin N → (Fin n → ℕ) → Prop := fun i u => ∃ i' u', β i' + Q u' = β i + Q u ∧
    (i' < i ∨ (i' = i ∧ toLex u' < toLex u))
  have up : ∀ i u v, u ≤ v → Bad i u → Bad i v := by
    rintro i u v huv ⟨i', u', h1, h2⟩
    obtain ⟨t, rfl⟩ : ∃ t, v = u + t := ⟨v - u, (add_tsub_cancel_of_le huv).symm⟩
    refine ⟨i', u' + t, ?_, ?_⟩
    · rw [map_add, map_add, ← add_assoc, h1, add_assoc]
    · rcases h2 with h2 | ⟨h2, h3⟩
      · exact Or.inl h2
      · exact Or.inr ⟨h2, by rw [toLex_add, toLex_add]; exact add_lt_add_left h3 _⟩
  have dk := fun i => dickson (fun u : Fin n → ℕ => u) {u | Bad i u}
  choose B hBf hBs hBm using dk
  obtain ⟨T, hT⟩ : ∃ T : ℕ, ∀ i, ∀ b ∈ B i, ∀ j, b j ≤ T := by
    obtain ⟨c, hc⟩ := (Set.finite_iUnion hBf).bddAbove
    refine ⟨∑ j, c j, fun i b hb j => ?_⟩
    exact (hc (Set.mem_iUnion.2 ⟨i, hb⟩) j).trans
      (Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  have tr : ∀ i u, Bad i u → Bad i (fun j => min (u j) T) := by
    intro i u h
    obtain ⟨b, hb, hle⟩ := hBm i u h
    exact up i b _ (fun j => le_min (hle j) (hT i b hb j)) (hBs i hb)
  have uq : ∀ i u i' u', ¬ Bad i u → ¬ Bad i' u' → β i + Q u = β i' + Q u' → i = i' ∧ u = u' := by
    intro i u i' u' h h' e
    rcases lt_trichotomy i i' with h1 | rfl | h1
    · exact (h' ⟨i, u, e, Or.inl h1⟩).elim
    · rcases lt_trichotomy (toLex u) (toLex u') with h2 | h2 | h2
      · exact (h' ⟨i, u, e, Or.inr ⟨rfl, h2⟩⟩).elim
      · exact ⟨rfl, toLex.injective h2⟩
      · exact (h ⟨i, u', e.symm, Or.inr ⟨rfl, h2⟩⟩).elim
    · exact (h ⟨i', u', e.symm, Or.inl h1⟩).elim
  let nv : (Fin n → Fin (T+1)) → (Fin n → ℕ) := fun r j => (r j : ℕ)
  have trr : ∀ r u, (∀ j, nv r j < T → u j = 0) → (fun j => min ((nv r + u) j) T) = nv r := by
    intro r u h
    funext j
    have h1 : nv r j ≤ T := Nat.lt_succ_iff.1 (r j).2
    have h2 := h j
    simp only [Pi.add_apply]
    omega
  let Z : Fin N × (Fin n → Fin (T+1)) → Set (Fin d → ℕ) := fun a =>
    {x | ∃ u, (∀ j, nv a.2 j < T → u j = 0) ∧ x = β a.1 + Q (nv a.2 + u)}
  have good : ∀ i r u, ¬ Bad i (nv r) → (∀ j, nv r j < T → u j = 0) → ¬ Bad i (nv r + u) := by
    intro i r u h hu hb
    have := tr _ _ hb
    rw [trr r u hu] at this
    exact h this
  refine ⟨Z '' {a | ¬ Bad a.1 (nv a.2)}, (Set.toFinite _).image _, ?_, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨i, u, hx⟩
      -- least representation
      obtain ⟨i, ⟨u, hx⟩, hi⟩ := WellFounded.has_min (wellFounded_lt (α := Fin N))
        {i | ∃ u, x = β i + Q u} ⟨i, u, hx⟩
      obtain ⟨u, hx, hu⟩ := WellFounded.has_min (wellFounded_lt (α := Lex (Fin n → ℕ)))
        {u | x = β i + Q (ofLex u)} ⟨toLex u, hx⟩
      have nb : ¬ Bad i (ofLex u) := by
        rintro ⟨i', u', h1, h2 | ⟨rfl, h2⟩⟩
        · exact hi i' ⟨u', hx.trans h1.symm⟩ h2
        · exact hu (toLex u') (hx.trans h1.symm) h2
      set v := ofLex u with hv
      let r : Fin n → Fin (T+1) := fun j => ⟨min (v j) T, by omega⟩
      have hvr : v = nv r + fun j => v j - T := by
        funext j
        simp only [nv, r, Pi.add_apply]
        omega
      refine ⟨Z (i, r), ⟨(i, r), ?_, rfl⟩, fun j => v j - T, ?_, ?_⟩
      · intro hb
        exact nb (up i _ _ (fun j => by simp [nv, r]) hb)
      · intro j hj
        simp only [nv, r] at hj ⊢
        omega
      · simp only [← hvr]; exact hx
    · rintro ⟨_, ⟨a, _, rfl⟩, u, _, hx⟩
      exact ⟨_, _, hx⟩
  · rintro _ ⟨⟨i, r⟩, ha, rfl⟩ _ ⟨⟨i', r'⟩, ha', rfl⟩ x ⟨u, hu, hx⟩ ⟨u', hu', hx'⟩
    obtain ⟨h1, h2⟩ := uq _ _ _ _ (good i r u ha hu) (good i' r' u' ha' hu') (hx.symm.trans hx')
    subst h1
    have h3 : nv r = nv r' := by rw [← trr r u hu, ← trr r' u' hu', h2]
    have h4 : r = r' := funext fun j => Fin.ext (congrFun h3 j)
    rw [h4]
  · rintro _ ⟨⟨i, r⟩, ha, rfl⟩
    obtain ⟨l, E, iE, sE, _⟩ := extE {j | ¬ nv r j < T}
    have hE : ∀ v, ∀ j, nv r j < T → E v j = 0 := fun v j hj =>
      (sE _).1 ⟨v, rfl⟩ j (by simpa using hj)
    refine ⟨l, Q.comp E, β i + Q (nv r), ?_, ?_⟩
    · intro v v' h
      have h1 : Q (E v) = Q (E v') := h
      have := (uq i (nv r + E v) i (nv r + E v') (good i r _ ha (hE v)) (good i r _ ha (hE v'))
        (by rw [map_add, map_add, h1])).2
      exact iE (add_left_cancel this)
    · ext x
      constructor
      · rintro ⟨u, hu, hx⟩
        obtain ⟨v, rfl⟩ := (sE u).2 (by intro j hj; exact hu j (by simpa using hj))
        exact ⟨v, by rw [hx, map_add, add_assoc]; rfl⟩
      · rintro ⟨v, hx⟩
        exact ⟨E v, hE v, by rw [hx, map_add, add_assoc]; rfl⟩

def Nice {d : ℕ} (S : Set (Fin d → ℕ)) : Prop :=
  ∃ (m : ℕ) (σ : Type) (_ : Finite σ) (f g : σ → (Fin d → ℕ) → ℤ), 0 < m ∧
    (∀ l x k, f l (x + k) = f l x + g l k) ∧
    ∀ x y, (∀ i, x i % m = y i % m) →
      (∀ l, (0 < f l x ↔ 0 < f l y) ∧ (f l x < 0 ↔ f l y < 0)) → x ∈ S → y ∈ S

lemma nice_empty {d : ℕ} : Nice (∅ : Set (Fin d → ℕ)) :=
  ⟨1, Empty, inferInstance, fun l => l.elim, fun l => l.elim, one_pos,
    fun l => l.elim, fun _ _ _ _ h => h.elim⟩

lemma nice_union {d : ℕ} {S S' : Set (Fin d → ℕ)} (h : Nice S) (h' : Nice S') :
    Nice (S ∪ S') := by
  obtain ⟨m, σ, _, f, g, hm, hf, hS⟩ := h
  obtain ⟨m', σ', _, f', g', hm', hf', hS'⟩ := h'
  refine ⟨m * m', σ ⊕ σ', inferInstance, Sum.elim f f', Sum.elim g g', Nat.mul_pos hm hm', ?_, ?_⟩
  · rintro (l | l) x k
    · exact hf l x k
    · exact hf' l x k
  · rintro x y hxy hl (hx | hx)
    · refine Or.inl (hS x y (fun i => ?_) (fun l => hl (Sum.inl l)) hx)
      exact Nat.ModEq.of_mul_right m' (hxy i)
    · refine Or.inr (hS' x y (fun i => ?_) (fun l => hl (Sum.inr l)) hx)
      exact Nat.ModEq.of_mul_left m (hxy i)

lemma cell_part {d m : ℕ} (hm : 0 < m) {σ : Type} [Finite σ] (f g : σ → (Fin d → ℕ) → ℤ)
    (hf : ∀ l x k, f l (x + k) = f l x + g l k) (x0 : Fin d → ℕ) :
    PartP {y | (∀ i, x0 i % m = y i % m) ∧
      ∀ l, (0 < f l x0 ↔ 0 < f l y) ∧ (f l x0 < 0 ↔ f l y < 0)} FreeP := by
  classical
  have g0 : ∀ l, g l 0 = 0 := by
    intro l; have := hf l 0 0; simp at this; exact this
  have ga : ∀ l k k', g l (k + k') = g l k + g l k' := by
    intro l k k'
    have h1 := hf l 0 (k + k')
    have h2 := hf l (0 + k) k'
    have h3 := hf l 0 k
    rw [add_assoc] at h2
    omega
  let K : AddSubmonoid (Fin d → ℕ) := {
    carrier := {k | (∀ i, m ∣ k i) ∧ ∀ l, (0 < f l x0 → 0 ≤ g l k) ∧
      (f l x0 < 0 → g l k ≤ 0) ∧ (f l x0 = 0 → g l k = 0)}
    zero_mem' := ⟨fun i => by simp, fun l => by simp [g0]⟩
    add_mem' := by
      rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
      refine ⟨fun i => dvd_add (h1 i) (h3 i), fun l => ?_⟩
      have := h2 l
      have := h4 l
      rw [ga]
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega }
  have Kfg : K.FG := by
    obtain ⟨B, fB, sB, mB⟩ := dickson
      (fun k : Fin d → ℕ => (Sum.elim k (fun l => (g l k).natAbs) : Fin d ⊕ σ → ℕ))
      {k | k ∈ K ∧ k ≠ 0}
    refine ⟨fB.toFinset, le_antisymm ?_ ?_⟩
    · rw [AddSubmonoid.closure_le]
      intro b hb
      exact (sB (by simpa using hb)).1
    · intro k hk
      induction hn : ∑ i, k i using Nat.strong_induction_on generalizing k with
      | _ n ih =>
      by_cases h0 : k = 0
      · subst h0; exact zero_mem _
      · obtain ⟨b, hb, hle⟩ := mB k ⟨hk, h0⟩
        have hbK := sB hb
        have h1 : ∀ i, b i ≤ k i := fun i => hle (Sum.inl i)
        have h2 : ∀ l, (g l b).natAbs ≤ (g l k).natAbs := fun l => hle (Sum.inr l)
        have hsplit : k = b + (k - b) := (add_tsub_cancel_of_le h1).symm
        have hK' : k - b ∈ K := by
          refine ⟨fun i => Nat.dvd_sub (hk.1 i) (hbK.1.1 i), fun l => ?_⟩
          have e : g l k = g l b + g l (k - b) := by rw [← ga, ← hsplit]
          have a1 := hk.2 l
          have a2 := hbK.1.2 l
          have a3 := h2 l
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega
        have hlt : ∑ i, (k - b) i < n := by
          rw [← hn]
          have : ∑ i, k i = ∑ i, b i + ∑ i, (k - b) i := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => congrFun hsplit i
          have hb0 : 0 < ∑ i, b i := by
            by_contra hc
            apply hbK.2
            funext i
            have : ∑ i, b i = 0 := by omega
            exact (Finset.sum_eq_zero_iff.1 this) i (Finset.mem_univ i)
          omega
        rw [hsplit]
        exact add_mem (AddSubmonoid.subset_closure (by simpa using hb)) (ih _ hlt hK' rfl)
  obtain ⟨n, Q, hQ⟩ := AddSubmonoid.fg_iff_exists_fin_addMonoidHom.1 Kfg
  obtain ⟨B, fB, sB, mB⟩ := dickson
    (fun k : Fin d → ℕ => (Sum.elim k (fun l => (f l k).natAbs) : Fin d ⊕ σ → ℕ))
    {y | (∀ i, x0 i % m = y i % m) ∧
      ∀ l, (0 < f l x0 ↔ 0 < f l y) ∧ (f l x0 < 0 ↔ f l y < 0)}
  let e := fB.toFinset.equivFin
  have := common_periods (fun i => (e.symm i).1) Q
  convert this using 1
  ext y
  constructor
  · intro hy
    obtain ⟨b, hb, hle⟩ := mB y hy
    have hbU := sB hb
    have h1 : ∀ i, b i ≤ y i := fun i => hle (Sum.inl i)
    have h2 : ∀ l, (f l b).natAbs ≤ (f l y).natAbs := fun l => hle (Sum.inr l)
    have hsplit : y = b + (y - b) := (add_tsub_cancel_of_le h1).symm
    have hK : y - b ∈ K := by
      refine ⟨fun i => ?_, fun l => ?_⟩
      · exact (Nat.modEq_iff_dvd' (h1 i)).1 ((hbU.1 i).symm.trans (hy.1 i))
      · have e : f l y = f l b + g l (y - b) := by rw [← hf, ← hsplit]
        have a1 := hy.2 l
        have a2 := hbU.2 l
        have a3 := h2 l
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega
    rw [← hQ] at hK
    obtain ⟨u, hu⟩ := hK
    refine ⟨e ⟨b, by simpa using hb⟩, u, ?_⟩
    simp only [Equiv.symm_apply_apply]
    rw [hu]; exact hsplit
  · rintro ⟨i, u, rfl⟩
    have hbU := sB (show (e.symm i).1 ∈ B from fB.mem_toFinset.1 (e.symm i).2)
    set b := (e.symm i).1
    have hK : Q u ∈ K := by rw [← hQ]; exact ⟨u, rfl⟩
    refine ⟨fun j => ?_, fun l => ?_⟩
    · obtain ⟨c, hc⟩ := hK.1 j
      rw [hbU.1 j, Pi.add_apply, hc, Nat.add_mul_mod_self_left]
    · have a1 := hbU.2 l
      have a2 := hK.2 l
      rw [hf]
      refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩ <;> omega

lemma nice_part {d : ℕ} {S : Set (Fin d → ℕ)} (h : Nice S) : PartP S FreeP := by
  classical
  obtain ⟨m, σ, _, f, g, hm, hf, hS⟩ := h
  let cell : (Fin d → ℕ) → Set (Fin d → ℕ) := fun x0 => {y | (∀ i, x0 i % m = y i % m) ∧
      ∀ l, (0 < f l x0 ↔ 0 < f l y) ∧ (f l x0 < 0 ↔ f l y < 0)}
  let κ : (Fin d → ℕ) → (Fin d → Fin m) × (σ → Prop × Prop) := fun x =>
    (fun i => ⟨x i % m, Nat.mod_lt _ hm⟩, fun l => (0 < f l x, f l x < 0))
  have hκ : ∀ x y, y ∈ cell x ↔ κ x = κ y := by
    intro x y
    simp only [cell, κ, Set.mem_setOf_eq, Prod.mk.injEq, funext_iff, Fin.mk.injEq, eq_iff_iff]
  refine refinePieces FreeP (A := cell '' S) ?_ ?_ ?_ ?_
  · refine (Set.finite_range (fun c => {y | c = κ y})).subset ?_
    rintro _ ⟨x, _, rfl⟩
    exact ⟨κ x, by ext y; exact (hκ x y).symm⟩
  · intro x
    constructor
    · intro hx
      exact ⟨cell x, ⟨x, hx, rfl⟩, (hκ x x).2 rfl⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, hx⟩
      exact hS y x hx.1 hx.2 hy
  · rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ z hz hz'
    ext a
    rw [hκ, hκ, (hκ x z).1 hz, (hκ y z).1 hz']
  · rintro _ ⟨x, _, rfl⟩
    exact cell_part hm f g hf x

end semi

section semi2

lemma left_inv {d k : ℕ} (P : (Fin k → ℕ) →+ (Fin d → ℕ)) (inj : Function.Injective P) :
    ∃ (D : ℕ) (G : Fin k → Fin d → ℤ), 0 < D ∧
      ∀ u j, ∑ i, G j i * ((P u i : ℕ) : ℤ) = D * (u j : ℤ) := by
  classical
  let M : Matrix (Fin d) (Fin k) ℤ := fun a i => (P (Pi.single i 1) a : ℤ)
  have hM : ∀ u : Fin k → ℕ, M.mulVec (fun i => (u i : ℤ)) = fun a => (P u a : ℤ) := by
    intro u
    funext a
    simp only [Matrix.mulVec, dotProduct, M]
    rw [P_apply P u a]
    push_cast
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hdet : (M.transpose * M).det ≠ 0 := by
    intro h
    obtain ⟨v, hv, h1⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    have h2 : dotProduct (M.mulVec v) (M.mulVec v) = 0 := by
      have : dotProduct v ((M.transpose * M).mulVec v) = 0 := by rw [h1]; simp
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at this
      exact this
    have h3 : M.mulVec v = 0 := dotProduct_self_eq_zero.1 h2
    apply hv
    have e : v = (fun i => (((v i).toNat : ℕ) : ℤ)) - fun i => (((-(v i)).toNat : ℕ) : ℤ) := by
      funext i; simp only [Pi.sub_apply]; omega
    rw [e, Matrix.mulVec_sub, hM, hM, sub_eq_zero] at h3
    have h4 : (fun i => (v i).toNat) = fun i => (-(v i)).toNat := by
      apply inj
      funext a
      exact_mod_cast congrFun h3 a
    funext i
    have := congrFun h4 i
    simp only [Pi.zero_apply]
    omega
  set D := (M.transpose * M).det with hD
  let H : Matrix (Fin k) (Fin d) ℤ := (M.transpose * M).adjugate * M.transpose
  have hH : H * M = D • (1 : Matrix (Fin k) (Fin k) ℤ) := by
    simp only [H, Matrix.mul_assoc]
    exact Matrix.adjugate_mul _
  refine ⟨(D * D).toNat, fun j i => D * H j i, ?_, ?_⟩
  · have : 0 < D * D := mul_self_pos.2 hdet
    omega
  · intro u j
    have h1 : (H * M).mulVec (fun i => (u i : ℤ)) = D • fun i => (u i : ℤ) := by
      rw [hH, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec, hM] at h1
    have h2 := congrFun h1 j
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
    rw [Int.toNat_of_nonneg (mul_self_nonneg D)]
    simp only [mul_assoc]
    rw [← Finset.mul_sum, h2]

lemma nice_free {d : ℕ} {U : Set (Fin d → ℕ)} (h : FreeP U) : Nice U := by
  classical
  obtain ⟨k, P, b, inj, rfl⟩ := h
  obtain ⟨D, G, hD, hG⟩ := left_inv P inj
  let F : Fin k → (Fin d → ℕ) → ℤ := fun j x => ∑ i, G j i * ((x i : ℤ) - b i)
  let F' : Fin k → (Fin d → ℕ) → ℤ := fun j x => ∑ i, G j i * (x i : ℤ)
  let H : Fin d → (Fin d → ℕ) → ℤ := fun a x =>
    (D : ℤ) * ((x a : ℤ) - b a) - ∑ j, F j x * (P (Pi.single j 1) a : ℤ)
  let H' : Fin d → (Fin d → ℕ) → ℤ := fun a x =>
    (D : ℤ) * (x a : ℤ) - ∑ j, F' j x * (P (Pi.single j 1) a : ℤ)
  have hF : ∀ j x y, F j (x + y) = F j x + F' j y := by
    intro j x y
    simp only [F, F', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply]; push_cast; ring
  have char : ∀ x, (∃ u, x = b + P u) ↔
      (∀ j, (D : ℤ) ∣ F j x ∧ 0 ≤ F j x) ∧ ∀ a, H a x = 0 := by
    intro x
    constructor
    · rintro ⟨u, rfl⟩
      have h1 : ∀ j, F j (b + P u) = D * (u j : ℤ) := by
        intro j
        rw [← hG u j]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.add_apply]; push_cast; ring
      refine ⟨fun j => ⟨by rw [h1]; exact dvd_mul_right _ _, by rw [h1]; positivity⟩, fun a => ?_⟩
      simp only [H, h1]
      rw [Pi.add_apply, P_apply P u a]
      push_cast
      rw [add_sub_cancel_left, Finset.mul_sum, sub_eq_zero]
      exact Finset.sum_congr rfl fun i _ => by ring
    · rintro ⟨h1, h2⟩
      choose c hc using fun j => (h1 j).1
      have hc0 : ∀ j, 0 ≤ c j := by
        intro j
        have h3 := (h1 j).2
        rw [hc j] at h3
        exact nonneg_of_mul_nonneg_right h3 (by exact_mod_cast hD)
      refine ⟨fun j => (c j).toNat, ?_⟩
      funext a
      have h3 := h2 a
      simp only [H, hc] at h3
      rw [Pi.add_apply, P_apply P _ a]
      have h4 : (D : ℤ) * ((x a : ℤ) - b a) =
          D * ((∑ j, (c j).toNat * P (Pi.single j 1) a : ℕ) : ℤ) := by
        rw [sub_eq_zero.1 h3]
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Int.toNat_of_nonneg (hc0 j)]; ring
      have h5 := mul_left_cancel₀ (by exact_mod_cast hD.ne') h4
      omega
  refine ⟨D, Fin k ⊕ Fin d, inferInstance, Sum.elim F H, Sum.elim F' H', hD, ?_, ?_⟩
  · rintro (l | l) x y
    · exact hF l x y
    · simp only [Sum.elim_inr, H, H', hF, add_mul, Finset.sum_add_distrib, Pi.add_apply]
      push_cast; ring
  · intro x y hxy hs hx
    rw [Set.mem_setOf_eq, char] at hx ⊢
    refine ⟨fun j => ⟨?_, ?_⟩, fun a => ?_⟩
    · have h1 : (D : ℤ) ∣ F j y - F j x := by
        simp only [F, ← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun i _ => ?_
        have h2 : (D : ℤ) ∣ (y i : ℤ) - x i := (Nat.modEq_iff_dvd).1 (hxy i)
        have h3 : G j i * ((y i : ℤ) - b i) - G j i * ((x i : ℤ) - b i) =
            G j i * ((y i : ℤ) - x i) := by ring
        rw [h3]; exact h2.mul_left _
      have := dvd_add h1 (hx.1 j).1
      simpa using this
    · have h1 := (hx.1 j).2
      have h2 := (hs (Sum.inl j)).2
      simp only [Sum.elim_inl] at h2
      omega
    · have h1 := hx.2 a
      have h2 := hs (Sum.inr a)
      simp only [Sum.elim_inr] at h2
      omega

lemma nice_of_part {d : ℕ} {S : Set (Fin d → ℕ)} (h : PartP S FreeP) : Nice S := by
  obtain ⟨A, fA, sA, dA, lA⟩ := h
  clear dA
  have e : S = ⋃₀ A := by ext x; rw [sA]; simp
  rw [e]
  clear sA e
  induction A, fA using Set.Finite.induction_on with
  | empty => simpa using nice_empty
  | insert _ _ ih =>
    rw [Set.sUnion_insert]
    exact nice_union (nice_free (lA _ (Set.mem_insert _ _)))
      (ih (fun U hU => lA U (Set.mem_insert_of_mem _ hU)))

theorem semilinear_part {d : ℕ} {S : Set (Fin d → ℕ)} (h : IsSemilinearSet S) :
    PartP S FreeP := by
  apply nice_part
  obtain ⟨A, fA, lA, rfl⟩ := h
  induction A, fA using Set.Finite.induction_on with
  | empty => simpa using nice_empty
  | insert _ _ ih =>
    rw [Set.sUnion_insert]
    refine nice_union ?_ (ih (fun U hU => lA U (Set.mem_insert_of_mem _ hU)))
    obtain ⟨a, n, f, hf⟩ := isLinearSet_iff_exists_fin_addMonoidHom.1 (lA _ (Set.mem_insert _ _))
    have h1 := nice_of_part (common_periods (fun _ : Fin 1 => a) f)
    convert h1 using 1
    rw [hf]
    ext x
    simp only [Set.mem_vadd_set, Set.mem_range, vadd_eq_add, Set.mem_setOf_eq]
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨0, u, rfl⟩
    · rintro ⟨_, u, rfl⟩; exact ⟨_, ⟨u, rfl⟩, rfl⟩

/-! Sums of pieces -/

def SumInj {d : ℕ} (S T : Set (Fin d → ℕ)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ T, ∀ x' ∈ S, ∀ y' ∈ T, x + y = x' + y' → x = x' ∧ y = y'

def Sm {d : ℕ} (S T : Set (Fin d → ℕ)) : Set (Fin d → ℕ) := {z | ∃ x ∈ S, ∃ y ∈ T, z = x + y}

lemma part_sum {d : ℕ} {S T : Set (Fin d → ℕ)} {L1 L2 L : Set (Fin d → ℕ) → Prop}
    (hS : PartP S L1) (hT : PartP T L2) (inj : SumInj S T)
    (hL : ∀ U V, U ⊆ S → V ⊆ T → L1 U → L2 V → L (Sm U V)) : PartP (Sm S T) L := by
  obtain ⟨A, fA, sA, dA, lA⟩ := hS
  obtain ⟨B, fB, sB, dB, lB⟩ := hT
  have subA : ∀ U ∈ A, U ⊆ S := fun U hU x hx => (sA x).2 ⟨U, hU, hx⟩
  have subB : ∀ U ∈ B, U ⊆ T := fun U hU x hx => (sB x).2 ⟨U, hU, hx⟩
  refine ⟨Set.image2 Sm A B, fA.image2 _ fB, ?_, ?_, ?_⟩
  · intro z
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      obtain ⟨U, hU, hxU⟩ := (sA x).1 hx
      obtain ⟨V, hV, hyV⟩ := (sB y).1 hy
      exact ⟨_, ⟨U, hU, V, hV, rfl⟩, x, hxU, y, hyV, rfl⟩
    · rintro ⟨_, ⟨U, hU, V, hV, rfl⟩, x, hx, y, hy, rfl⟩
      exact ⟨x, subA U hU hx, y, subB V hV hy, rfl⟩
  · rintro _ ⟨U, hU, V, hV, rfl⟩ _ ⟨U', hU', V', hV', rfl⟩ z ⟨x, hx, y, hy, rfl⟩ ⟨x', hx', y', hy', h⟩
    obtain ⟨rfl, rfl⟩ := inj x (subA U hU hx) y (subB V hV hy) x' (subA U' hU' hx') y'
      (subB V' hV' hy') h
    rw [dA U hU U' hU' x hx hx', dB V hV V' hV' y hy hy']
  · rintro _ ⟨U, hU, V, hV, rfl⟩
    exact hL U V (subA U hU) (subB V hV) (lA U hU) (lB V hV)

/-- Stratified free linear set with supports in `[lo,hi]`. -/
def StrP {d : ℕ} (lo hi : ℕ) (U : Set (Fin d → ℕ)) : Prop :=
  ∃ (k : ℕ) (P : (Fin k → ℕ) →+ (Fin d → ℕ)) (b : Fin d → ℕ),
    GoodP k P ∧ (∀ i a, P (Pi.single i 1) a ≠ 0 → lo ≤ (a : ℕ) ∧ (a : ℕ) ≤ hi) ∧
    U = {x | ∃ u, x = b + P u}

lemma good_sum {d k l : ℕ} {P : (Fin k → ℕ) →+ (Fin d → ℕ)} {Q : (Fin l → ℕ) →+ (Fin d → ℕ)}
    {b c : Fin d → ℕ}
    (hP : ∀ i a b c, a < b → b < c → P (Pi.single i 1) a = 0 ∨ P (Pi.single i 1) b = 0 ∨
      P (Pi.single i 1) c = 0)
    (hQ : ∀ i a b c, a < b → b < c → Q (Pi.single i 1) a = 0 ∨ Q (Pi.single i 1) b = 0 ∨
      Q (Pi.single i 1) c = 0)
    (n11 : ∀ i j a b c e, a < b → b < c → c < e → P (Pi.single i 1) a = 0 ∨
      P (Pi.single j 1) b = 0 ∨ P (Pi.single i 1) c = 0 ∨ P (Pi.single j 1) e = 0)
    (n22 : ∀ i j a b c e, a < b → b < c → c < e → Q (Pi.single i 1) a = 0 ∨
      Q (Pi.single j 1) b = 0 ∨ Q (Pi.single i 1) c = 0 ∨ Q (Pi.single j 1) e = 0)
    (n12 : ∀ i j a b c e, a < b → b < c → c < e → P (Pi.single i 1) a = 0 ∨
      Q (Pi.single j 1) b = 0 ∨ P (Pi.single i 1) c = 0 ∨ Q (Pi.single j 1) e = 0)
    (n21 : ∀ i j a b c e, a < b → b < c → c < e → Q (Pi.single i 1) a = 0 ∨
      P (Pi.single j 1) b = 0 ∨ Q (Pi.single i 1) c = 0 ∨ P (Pi.single j 1) e = 0)
    (iP : Function.Injective P) (iQ : Function.Injective Q)
    (inj : SumInj {x | ∃ u, x = b + P u} {x | ∃ u, x = c + Q u}) {lo hi : ℕ}
    (sP : ∀ i a, P (Pi.single i 1) a ≠ 0 → lo ≤ (a : ℕ) ∧ (a : ℕ) ≤ hi)
    (sQ : ∀ i a, Q (Pi.single i 1) a ≠ 0 → lo ≤ (a : ℕ) ∧ (a : ℕ) ≤ hi) :
    StrP lo hi (Sm {x | ∃ u, x = b + P u} {x | ∃ u, x = c + Q u}) := by
  let A : (Fin (k + l) → ℕ) →+ (Fin k → ℕ) :=
    { toFun := fun u i => u (Fin.castAdd l i), map_zero' := rfl, map_add' := fun _ _ => rfl }
  let B : (Fin (k + l) → ℕ) →+ (Fin l → ℕ) :=
    { toFun := fun u i => u (Fin.natAdd k i), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have Aap : ∀ u i, A u i = u (Fin.castAdd l i) := fun _ _ => rfl
  have Bap : ∀ u i, B u i = u (Fin.natAdd k i) := fun _ _ => rfl
  let R := P.comp A + Q.comp B
  have R1 : ∀ i, R (Pi.single (Fin.castAdd l i) 1) = P (Pi.single i 1) := by
    intro i
    have h1 : A (Pi.single (Fin.castAdd l i) 1) = Pi.single i 1 := by
      funext j
      simp only [Aap, Pi.single_apply, Fin.ext_iff, Fin.val_castAdd]
    have h2 : B (Pi.single (Fin.castAdd l i) 1) = 0 := by
      funext j
      simp only [Bap, Pi.single_apply, Fin.ext_iff, Fin.val_castAdd,
        Fin.val_natAdd, Pi.zero_apply]
      rw [if_neg]; omega
    change P (A _) + Q (B _) = _
    rw [h1, h2, map_zero, add_zero]
  have R2 : ∀ i, R (Pi.single (Fin.natAdd k i) 1) = Q (Pi.single i 1) := by
    intro i
    have h1 : B (Pi.single (Fin.natAdd k i) 1) = Pi.single i 1 := by
      funext j
      simp only [Bap, Pi.single_apply, Fin.ext_iff, Fin.val_natAdd,
        Nat.add_left_cancel_iff]
    have h2 : A (Pi.single (Fin.natAdd k i) 1) = 0 := by
      funext j
      simp only [Aap, Pi.single_apply, Fin.ext_iff, Fin.val_castAdd,
        Fin.val_natAdd, Pi.zero_apply]
      rw [if_neg]; omega
    change P (A _) + Q (B _) = _
    rw [h1, h2, map_zero, zero_add]
  refine ⟨k + l, R, b + c, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro u v h
    have h1 : P (A u) + Q (B u) = P (A v) + Q (B v) := h
    have h2 := inj (b + P (A u)) ⟨_, rfl⟩ (c + Q (B u)) ⟨_, rfl⟩ (b + P (A v)) ⟨_, rfl⟩
      (c + Q (B v)) ⟨_, rfl⟩ (by rw [add_add_add_comm, h1, add_add_add_comm])
    have h3 := iP (add_left_cancel h2.1)
    have h4 := iQ (add_left_cancel h2.2)
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · exact congrFun h3 i
    · exact congrFun h4 i
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [R1]; exact hP i
    · simp only [R2]; exact hQ i
  · intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [R1]; exact n11 i j
    · simp only [R1, R2]; exact n12 i j
    · simp only [R1, R2]; exact n21 i j
    · simp only [R2]; exact n22 i j
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [R1]; exact sP i
    · simp only [R2]; exact sQ i
  · ext z
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
      refine ⟨Fin.addCases u v, ?_⟩
      have h1 : A (Fin.addCases u v) = u := by funext i; simp [Aap]
      have h2 : B (Fin.addCases u v) = v := by funext i; simp [Bap]
      change _ = b + c + (P (A _) + Q (B _))
      rw [h1, h2, add_add_add_comm]
    · rintro ⟨u, rfl⟩
      refine ⟨_, ⟨A u, rfl⟩, _, ⟨B u, rfl⟩, ?_⟩
      change b + c + (P (A _) + Q (B _)) = _
      rw [add_add_add_comm]

lemma str_split {d lo r hi : ℕ} (h1 : lo ≤ r) (h2 : r ≤ hi) {U V : Set (Fin d → ℕ)}
    (inj : SumInj U V) (hU : StrP lo r U) (hV : StrP r hi V) : StrP lo hi (Sm U V) := by
  obtain ⟨k, P, b, ⟨iP, tP, nP⟩, sP, rfl⟩ := hU
  obtain ⟨l, Q, c, ⟨iQ, tQ, nQ⟩, sQ, rfl⟩ := hV
  refine good_sum tP tQ nP nQ ?_ ?_ iP iQ inj ?_ ?_
  · intro i j a b c e hab hbc hce
    by_contra hcon
    push Not at hcon
    have := sP i c hcon.2.2.1
    have := sQ j b hcon.2.1
    have : (b : ℕ) < c := hbc
    omega
  · intro i j a b c e hab hbc hce
    by_contra hcon
    push Not at hcon
    have := sQ i a hcon.1
    have := sP j b hcon.2.1
    have : (a : ℕ) < b := hab
    omega
  · intro i a h; have := sP i a h; omega
  · intro i a h; have := sQ i a h; omega

lemma str_outer {d lo hi : ℕ} {U V : Set (Fin d → ℕ)} (hlh : lo ≤ hi)
    (inj : SumInj U V) (hU : FreeP U) (sU : ∀ x ∈ U, ∀ a : Fin d, x a ≠ 0 → (a : ℕ) = lo ∨ (a : ℕ) = hi)
    (hV : StrP lo hi V) : StrP lo hi (Sm U V) := by
  obtain ⟨k, P, b, iP, rfl⟩ := hU
  obtain ⟨l, Q, c, ⟨iQ, tQ, nQ⟩, sQ, rfl⟩ := hV
  have sP : ∀ i a, P (Pi.single i 1) a ≠ 0 → (a : ℕ) = lo ∨ (a : ℕ) = hi := by
    intro i a h
    exact sU (b + P (Pi.single i 1)) ⟨_, rfl⟩ a (by simp only [Pi.add_apply]; omega)
  refine good_sum ?_ tQ ?_ nQ ?_ ?_ iP iQ inj ?_ sQ
  · intro i a b c hab hbc
    by_contra hcon
    push Not at hcon
    have := sP i a hcon.1
    have := sP i b hcon.2.1
    have := sP i c hcon.2.2
    have : (a : ℕ) < b := hab
    have : (b : ℕ) < c := hbc
    omega
  · intro i j a b c e hab hbc hce
    by_contra hcon
    push Not at hcon
    have := sP i a hcon.1
    have := sP j b hcon.2.1
    have := sP i c hcon.2.2.1
    have : (a : ℕ) < b := hab
    have : (b : ℕ) < c := hbc
    omega
  · intro i j a b c e hab hbc hce
    by_contra hcon
    push Not at hcon
    have := sP i c hcon.2.2.1
    have := sQ j b hcon.2.1
    have := sQ j e hcon.2.2.2
    have : (b : ℕ) < c := hbc
    have : (c : ℕ) < e := hce
    omega
  · intro i j a b c e hab hbc hce
    by_contra hcon
    push Not at hcon
    have := sP j b hcon.2.1
    have := sQ i a hcon.1
    have := sQ i c hcon.2.2.1
    have : (a : ℕ) < b := hab
    have : (b : ℕ) < c := hbc
    omega
  · intro i a h; have := sP i a h; omega

end semi2

/-! ### Commutative context-free derivations are semilinear -/

lemma take_one {N : Type} [DecidableEq N] {α : N → ℕ} {B : N} (h : 1 ≤ α B) : ∃ α' : N → ℕ, α = α' + Pi.single B 1 := by
  refine ⟨α - Pi.single B 1, ?_⟩
  funext i
  by_cases hi : i = B
  · subst hi; simp; omega
  · simp [hi]

section parikh
open scoped Pointwise

variable {N X : Type} [DecidableEq N] [AddCommMonoid X]

inductive CD (R : N → Set (X × (N → ℕ))) (Q : Finset N) : (N → ℕ) → X → (N → ℕ) → Prop
  | done (β : N → ℕ) (h : ∀ B ∈ Q, β B = 0) : CD R Q β 0 β
  | step (B : N) (hB : B ∈ Q) (α : N → ℕ) (c : X) (m : N → ℕ) (v : X) (β : N → ℕ)
      (hr : (c, m) ∈ R B) (h : CD R Q (α + m) v β) : CD R Q (α + Pi.single B 1) (c + v) β

variable {R : N → Set (X × (N → ℕ))} {Q : Finset N}

lemma CD.out {α v β} (h : CD R Q α v β) : ∀ B ∈ Q, β B = 0 := by
  induction h with
  | done β h => exact h
  | step _ _ _ _ _ _ _ _ _ ih => exact ih

lemma CD.split {α v β} (h : CD R Q α v β) : ∀ α1 α2, α = α1 + α2 →
    ∃ v1 v2 β1 β2, CD R Q α1 v1 β1 ∧ CD R Q α2 v2 β2 ∧ v = v1 + v2 ∧ β = β1 + β2 := by
  induction h with
  | done β h =>
    rintro α1 α2 rfl
    refine ⟨0, 0, α1, α2, .done _ fun B hB => ?_, .done _ fun B hB => ?_, by simp, rfl⟩ <;>
    · have := h B hB
      simp only [Pi.add_apply] at this
      omega
  | step B hB α c m v β hr _ ih =>
    intro α1 α2 h
    have h1 := congrFun h B
    simp only [Pi.add_apply, Pi.single_eq_same] at h1
    by_cases h2 : 1 ≤ α1 B
    · obtain ⟨α1', rfl⟩ := take_one h2
      have h3 : α = α1' + α2 := by
        apply add_right_cancel (b := Pi.single B 1)
        rw [h]; abel
      obtain ⟨v1, v2, β1, β2, a, b, rfl, rfl⟩ := ih (α1' + m) α2 (by rw [h3]; abel)
      exact ⟨c + v1, v2, β1, β2, .step B hB _ c m _ _ hr a, b, by abel, rfl⟩
    · obtain ⟨α2', rfl⟩ := take_one (show 1 ≤ α2 B by omega)
      have h3 : α = α1 + α2' := by
        apply add_right_cancel (b := Pi.single B 1)
        rw [h]; abel
      obtain ⟨v1, v2, β1, β2, a, b, rfl, rfl⟩ := ih α1 (α2' + m) (by rw [h3]; abel)
      exact ⟨v1, c + v2, β1, β2, a, .step B hB _ c m _ _ hr b, by abel, rfl⟩

lemma CD.join {α1 v1 β1 α2 v2 β2} (h1 : CD R Q α1 v1 β1) (h2 : CD R Q α2 v2 β2) :
    CD R Q (α1 + α2) (v1 + v2) (β1 + β2) := by
  induction h1 with
  | done β h =>
    induction h2 with
    | done β' h' =>
      rw [add_zero]
      exact .done _ fun B hB => by simp [h B hB, h' B hB]
    | step B hB α c m v β' hr _ ih =>
      have := CD.step B hB (β + α) c m _ _ hr (by rw [add_assoc]; exact ih)
      rw [add_assoc] at this
      convert this using 1
      abel
  | step B hB α c m v β' hr _ ih =>
    have := CD.step B hB (α + α2) c m _ _ hr (by
      rw [show α + α2 + m = α + m + α2 by abel]; exact ih)
    convert this using 1 <;> abel

lemma CD.trans {Q' : Finset N} (hQ : Q ⊆ Q') {α v β w δ} (h1 : CD R Q α v β)
    (h2 : CD R Q' β w δ) : CD R Q' α (v + w) δ := by
  induction h1 with
  | done β h => rwa [zero_add]
  | step B hB α c m v β hr _ ih =>
    rw [add_assoc]
    exact .step B (hQ hB) _ c m _ _ hr (ih h2)

/-- replace one `A` and clean up with `Q`. -/
def GG (R : N → Set (X × (N → ℕ))) (Q : Finset N) (A : N) : Set (X × (N → ℕ)) :=
  {g | ∃ c m v, (c, m) ∈ R A ∧ CD R Q m v g.2 ∧ g.1 = c + v}

def G1 (R : N → Set (X × (N → ℕ))) (Q : Finset N) (A : N) : Set (X × (N → ℕ) × ℕ) :=
  {g | (g.1, g.2.1) ∈ GG R Q A ∧ g.2.2 = 1}

def zr (A : N) : (N → ℕ) →+ (N → ℕ) where
  toFun β i := if i = A then 0 else β i
  map_zero' := by funext i; simp
  map_add' a b := by funext i; by_cases h : i = A <;> simp [h]

lemma zr_add (A : N) (β : N → ℕ) : β = zr A β + β A • Pi.single A 1 := by
  funext i
  by_cases h : i = A
  · subst h; simp [zr]
  · simp [zr, h]

lemma comp_step {A : N} (hA : A ∉ Q) {β' γ u δ} {w : X} (hg : (w, γ) ∈ GG R Q A)
    (h0 : ∀ B ∈ Q, β' B = 0) (h : CD R (insert A Q) (β' + γ) u δ) :
    CD R (insert A Q) (β' + Pi.single A 1) (w + u) δ := by
  obtain ⟨c, m, v, hr, hm, hw⟩ := hg
  simp only at hw hm
  subst hw
  rw [add_assoc]
  refine .step A (Finset.mem_insert_self _ _) _ c m _ _ hr ?_
  have := (CD.done (R := R) β' h0).join hm
  rw [zero_add] at this
  exact this.trans (Finset.subset_insert _ _) h

lemma run_plus {A : N} (hA : A ∉ Q) {y : X × (N → ℕ) × ℕ}
    (hy : y ∈ AddSubmonoid.closure (G1 R Q A ∩ {g | g.2.1 A ≠ 0})) :
    ∀ β β' u δ, (∀ B ∈ Q, β B = 0) → 1 ≤ β A → β + y.2.1 = β' + y.2.2 • Pi.single A 1 →
      CD R (insert A Q) β' u δ → CD R (insert A Q) β (y.1 + u) δ := by
  induction hy using AddSubmonoid.closure_induction_left with
  | zero =>
    intro β β' u δ _ _ e h
    simp only [Prod.fst_zero, Prod.snd_zero, add_zero, zero_smul, zero_add] at e ⊢
    rwa [e]
  | add_left x hx y _ ih =>
    intro β β' u δ h0 h1 e h
    obtain ⟨⟨hg, h2⟩, h3⟩ := hx
    obtain ⟨β1, rfl⟩ := take_one h1
    have hz1 : ∀ B ∈ Q, β1 B = 0 := by
      intro B hB
      have := h0 B hB
      simp only [Pi.add_apply] at this
      omega
    have hz2 : ∀ B ∈ Q, x.2.1 B = 0 := by
      obtain ⟨_, _, _, _, hm, _⟩ := hg
      exact hm.out
    have h4 := ih (β1 + x.2.1) β' u δ (fun B hB => by simp [hz1 B hB, hz2 B hB])
      (by simp only [Set.mem_setOf_eq] at h3; simp only [Pi.add_apply]; omega)
      (by
        simp only [Prod.snd_add, Prod.fst_add, h2, add_smul, one_smul] at e
        apply add_right_cancel (b := Pi.single A 1)
        calc _ = β1 + Pi.single A 1 + (x.2.1 + y.2.1) := by abel
          _ = _ := by rw [e]; abel) h
    have := comp_step hA hg hz1 h4
    rw [Prod.fst_add, add_assoc]
    exact this

lemma run_zero {A : N} (hA : A ∉ Q) {y : X × (N → ℕ) × ℕ}
    (hy : y ∈ AddSubmonoid.closure (G1 R Q A ∩ {g | g.2.1 A = 0})) :
    y.2.1 A = 0 ∧ ∀ β β' u δ, (∀ B ∈ Q, β B = 0) → β + y.2.1 = β' + y.2.2 • Pi.single A 1 →
      CD R (insert A Q) β' u δ → CD R (insert A Q) β (y.1 + u) δ := by
  induction hy using AddSubmonoid.closure_induction_left with
  | zero =>
    refine ⟨rfl, ?_⟩
    intro β β' u δ _ e h
    simp only [Prod.fst_zero, Prod.snd_zero, add_zero, zero_smul, zero_add] at e ⊢
    rwa [e]
  | add_left x hx y _ ih =>
    obtain ⟨⟨hg, h2⟩, h3⟩ := hx
    obtain ⟨ih0, ih⟩ := ih
    simp only [Set.mem_setOf_eq] at h3
    refine ⟨by simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, h3, ih0], ?_⟩
    intro β β' u δ h0 e h
    have h1 : 1 ≤ β A := by
      have := congrFun e A
      simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, h3, ih0, h2, Pi.smul_apply,
        Pi.single_eq_same, smul_eq_mul] at this
      omega
    obtain ⟨β1, rfl⟩ := take_one h1
    have hz1 : ∀ B ∈ Q, β1 B = 0 := by
      intro B hB
      have := h0 B hB
      simp only [Pi.add_apply] at this
      omega
    have hz2 : ∀ B ∈ Q, x.2.1 B = 0 := by
      obtain ⟨_, _, _, _, hm, _⟩ := hg
      exact hm.out
    have h4 := ih (β1 + x.2.1) β' u δ (fun B hB => by simp [hz1 B hB, hz2 B hB])
      (by
        simp only [Prod.snd_add, Prod.fst_add, h2, add_smul, one_smul] at e
        apply add_right_cancel (b := Pi.single A 1)
        calc _ = β1 + Pi.single A 1 + (x.2.1 + y.2.1) := by abel
          _ = _ := by rw [e]; abel) h
    have := comp_step hA hg hz1 h4
    rw [Prod.fst_add, add_assoc]
    exact this

lemma clo_out {A : N} {S : Set (X × (N → ℕ) × ℕ)} (hS : S ⊆ G1 R Q A) {y : X × (N → ℕ) × ℕ}
    (hy : y ∈ AddSubmonoid.closure S) : ∀ B ∈ Q, y.2.1 B = 0 := by
  induction hy using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨⟨_, _, _, _, hm, _⟩, _⟩ := hS hx
    exact hm.out
  | zero => intro B _; rfl
  | add x y _ _ hx hy => intro B hB; simp [hx B hB, hy B hB]

lemma elim_iff {A : N} (hA : A ∉ Q) (α : N → ℕ) (v : X) (β : N → ℕ) :
    CD R (insert A Q) α v β ↔
      ((∃ v0 β0, ∃ y ∈ AddSubmonoid.closure (G1 R Q A), CD R Q α v0 β0 ∧ β0 A ≠ 0 ∧
          β0 A + y.2.1 A = y.2.2 ∧ v = v0 + y.1 ∧ β = zr A (β0 + y.2.1)) ∨
        (CD R Q α v β ∧ β A = 0)) := by
  constructor
  · intro h
    induction h with
    | done β h =>
      exact Or.inr ⟨.done _ fun B hB => h B (Finset.mem_insert_of_mem hB),
        h A (Finset.mem_insert_self _ _)⟩
    | step B hB α c m v β hr _ ih =>
      by_cases hBA : B = A
      · subst hBA
        have hone : CD R Q (Pi.single B 1) 0 (Pi.single B 1) := .done _ fun C hC => by
          have : C ≠ B := fun h => hA (h ▸ hC)
          simp [this]
        left
        rcases ih with ⟨v0, β0, y, hy, h1, h2, h3, rfl, rfl⟩ | ⟨h1, h2⟩
        · obtain ⟨v1, v2, β1, β2, a, b, rfl, rfl⟩ := h1.split α m rfl
          refine ⟨v1 + 0, β1 + Pi.single B 1, (c + v2, β2, 1) + y,
            add_mem (AddSubmonoid.subset_closure ⟨⟨c, m, v2, hr, b, rfl⟩, rfl⟩) hy,
            a.join hone, by simp, ?_, ?_, ?_⟩
          · simp only [Pi.add_apply, Pi.single_eq_same, Prod.snd_add, Prod.fst_add] at h3 ⊢
            omega
          · simp only [Prod.fst_add]; abel
          · funext i
            by_cases hi : i = B
            · subst hi; simp [zr]
            · simp [zr, hi]; omega
        · obtain ⟨v1, v2, β1, β2, a, b, rfl, rfl⟩ := h1.split α m rfl
          refine ⟨v1 + 0, β1 + Pi.single B 1, (c + v2, β2, 1),
            AddSubmonoid.subset_closure ⟨⟨c, m, v2, hr, b, rfl⟩, rfl⟩,
            a.join hone, by simp, ?_, ?_, ?_⟩
          · simp only [Pi.add_apply, Pi.single_eq_same] at h2 ⊢
            omega
          · simp only; abel
          · funext i
            by_cases hi : i = B
            · subst hi; simpa [zr] using h2
            · simp [zr, hi]
      · have hBQ : B ∈ Q := Finset.mem_of_mem_insert_of_ne hB hBA
        rcases ih with ⟨v0, β0, y, hy, h1, h2, h3, rfl, rfl⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨c + v0, β0, y, hy, .step B hBQ _ c m _ _ hr h1, h2, h3, by abel, rfl⟩
        · exact Or.inr ⟨.step B hBQ _ c m _ _ hr h1, h2⟩
  · rintro (⟨v0, β0, y, hy, h1, h2, h3, rfl, rfl⟩ | ⟨h1, h2⟩)
    · have hsplit : G1 R Q A = (G1 R Q A ∩ {g | g.2.1 A ≠ 0}) ∪ (G1 R Q A ∩ {g | g.2.1 A = 0}) := by
        ext g
        simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
        tauto
      rw [hsplit, AddSubmonoid.closure_union, AddSubmonoid.mem_sup] at hy
      obtain ⟨p, hp, z, hz, rfl⟩ := hy
      have hz0 := hz
      have hp0 := hp
      obtain ⟨z0, hz⟩ := run_zero hA hz
      have hp := run_plus hA hp
      refine h1.trans (Finset.subset_insert _ _) ?_
      have h3' : β0 A + p.2.1 A = p.2.2 + z.2.2 := by
        simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, z0] at h3
        omega
      have e1 : β0 + p.2.1 = (zr A (β0 + p.2.1) + z.2.2 • Pi.single A 1) + p.2.2 • Pi.single A 1 := by
        conv_lhs => rw [zr_add A (β0 + p.2.1)]
        rw [Pi.add_apply, h3', add_smul]; abel
      have pout : ∀ B ∈ Q, p.2.1 B = 0 := clo_out Set.inter_subset_left hp0
      have h5 : CD R (insert A Q) (zr A (β0 + (p + z).2.1)) 0 (zr A (β0 + (p + z).2.1)) := by
        refine .done _ fun B hB => ?_
        by_cases hBA : B = A
        · simp [zr, hBA]
        · have hBQ := Finset.mem_of_mem_insert_of_ne hB hBA
          have zout : z.2.1 B = 0 := clo_out Set.inter_subset_left hz0 B hBQ
          simp [zr, hBA, h1.out B hBQ, pout B hBQ, zout]
      have h6 := hz (zr A (β0 + p.2.1) + z.2.2 • Pi.single A 1) _ 0 _ (by
          intro B hB
          have hBA : B ≠ A := fun h => hA (h ▸ hB)
          simp [zr, hBA, h1.out B hB, pout B hB]) (by
          funext i
          by_cases hi : i = A
          · subst hi; simp [zr, z0]
          · simp [zr, hi]; omega) h5
      have h7 := hp β0 _ _ _ h1.out (by omega) e1 h6
      rw [add_zero] at h7
      exact h7
    · have := h1.trans (Finset.subset_insert A Q) (CD.done β (by
        intro B hB
        rcases Finset.mem_insert.1 hB with rfl | hB
        · exact h2
        · exact h1.out B hB))
      rwa [add_zero] at this

lemma semi_prod {M K : Type} [AddCommMonoid M] [AddCommMonoid K] {S : Set M} {T : Set K}
    (hS : IsSemilinearSet S) (hT : IsSemilinearSet T) : IsSemilinearSet (S ×ˢ T) := by
  have h := (hS.image (AddMonoidHom.inl M K)).add (hT.image (AddMonoidHom.inr M K))
  convert h using 1
  ext ⟨a, b⟩
  simp [Set.mem_add]

lemma semi_eq {M K : Type} [AddCommMonoid M] [IsCancelAdd M] [AddMonoid.FG M]
    [AddCommMonoid K] [IsCancelAdd K] (f g : M →+ K) : IsSemilinearSet {x | f x = g x} := by
  have := isSemilinearSet_setOfPred_eq (0 : K) 0 f g
  simpa using this

theorem parikh [Finite N] [IsCancelAdd X] [AddMonoid.FG X] (hR : ∀ B, IsSemilinearSet (R B)) (Q : Finset N) :
    IsSemilinearSet {t : (N → ℕ) × X × (N → ℕ) | CD R Q t.1 t.2.1 t.2.2} := by
  induction Q using Finset.induction_on with
  | empty =>
    have h := (IsSemilinearSet.univ (M := N → ℕ)).image
      ((AddMonoidHom.id (N → ℕ)).prod ((0 : (N → ℕ) →+ X).prod (AddMonoidHom.id (N → ℕ))))
    convert h using 1
    ext ⟨a, v, b⟩
    constructor
    · intro h
      cases h with
      | done β _ => exact ⟨a, trivial, rfl⟩
      | step B hB => simp at hB
    · rintro ⟨x, _, h⟩
      simp only [AddMonoidHom.prod_apply, AddMonoidHom.id_apply, AddMonoidHom.zero_apply,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact .done _ (by simp)
  | insert A Q hA ih =>
    -- the composite steps
    have hG : IsSemilinearSet (GG R Q A) := by
      have h1 := (semi_prod (hR A) ih).inter (semi_eq (M := (X × (N → ℕ)) × ((N → ℕ) × X × (N → ℕ))) (K := N → ℕ)
        ((AddMonoidHom.snd X (N → ℕ)).comp (AddMonoidHom.fst (X × (N → ℕ)) ((N → ℕ) × X × (N → ℕ))))
        ((AddMonoidHom.fst (N → ℕ) (X × (N → ℕ))).comp (AddMonoidHom.snd (X × (N → ℕ)) ((N → ℕ) × X × (N → ℕ)))))
      let φ : (X × (N → ℕ)) × ((N → ℕ) × X × (N → ℕ)) →+ (X × (N → ℕ)) := {
        toFun := fun p => (p.1.1 + p.2.2.1, p.2.2.2)
        map_zero' := Prod.ext (by simp) (by simp)
        map_add' := by
          intro a b
          refine Prod.ext ?_ rfl
          simp only [Prod.fst_add, Prod.snd_add]
          abel }
      convert h1.image φ using 1
      ext ⟨w, γ⟩
      constructor
      · rintro ⟨c, m, v, hr, h, hw⟩
        exact ⟨((c, m), (m, v, γ)), ⟨⟨hr, h⟩, rfl⟩, Prod.ext hw.symm rfl⟩
      · rintro ⟨⟨⟨c, m⟩, ⟨m', v, γ'⟩⟩, ⟨⟨hr, h⟩, e⟩, h2⟩
        change m = m' at e
        subst e
        have h3 : c + v = w := congrArg Prod.fst h2
        have h4 : γ' = γ := congrArg Prod.snd h2
        subst h4
        exact ⟨c, m, v, hr, h, h3.symm⟩
    have hG1 : IsSemilinearSet (G1 R Q A) := by
      have h := semi_prod hG (IsSemilinearSet.singleton (1 : ℕ))
      let ψ : (X × (N → ℕ)) × ℕ →+ X × (N → ℕ) × ℕ := {
        toFun := fun p => (p.1.1, p.1.2, p.2)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
      convert h.image ψ using 1
      ext ⟨w, γ, n⟩
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨((w, γ), n), ⟨h1, h2⟩, rfl⟩
      · rintro ⟨⟨⟨w', γ'⟩, n'⟩, ⟨h1, h2⟩, h3⟩
        cases h3
        exact ⟨h1, h2⟩
    let ev : (N → ℕ) →+ ℕ := Pi.evalAddMonoidHom (fun _ => ℕ) A
    let bY : ((N → ℕ) × X × (N → ℕ)) →+ (N → ℕ) := (AddMonoidHom.snd X (N → ℕ)).comp (AddMonoidHom.snd (N → ℕ) (X × (N → ℕ)))
    have hz : IsSemilinearSet {t : ((N → ℕ) × X × (N → ℕ)) | t.2.2 A = 0} := semi_eq (ev.comp bY) 0
    have h1 := (semi_prod (ih.inter hz.compl) hG1.closure).inter (semi_eq (M := ((N → ℕ) × X × (N → ℕ)) × (X × (N → ℕ) × ℕ)) (K := ℕ)
      ((ev.comp bY).comp (AddMonoidHom.fst ((N → ℕ) × X × (N → ℕ)) (X × (N → ℕ) × ℕ)) +
        (ev.comp ((AddMonoidHom.fst (N → ℕ) ℕ).comp (AddMonoidHom.snd X ((N → ℕ) × ℕ)))).comp
          (AddMonoidHom.snd ((N → ℕ) × X × (N → ℕ)) (X × (N → ℕ) × ℕ)))
      (((AddMonoidHom.snd (N → ℕ) ℕ).comp (AddMonoidHom.snd X ((N → ℕ) × ℕ))).comp
        (AddMonoidHom.snd ((N → ℕ) × X × (N → ℕ)) (X × (N → ℕ) × ℕ))))
    let φ : ((N → ℕ) × X × (N → ℕ)) × (X × (N → ℕ) × ℕ) →+ ((N → ℕ) × X × (N → ℕ)) := {
      toFun := fun p => (p.1.1, p.1.2.1 + p.2.1, zr A (p.1.2.2 + p.2.2.1))
      map_zero' := Prod.ext (by simp) (Prod.ext (by simp) (by simp))
      map_add' := by
        intro a b
        refine Prod.ext rfl (Prod.ext ?_ ?_)
        · simp only [Prod.fst_add, Prod.snd_add]; abel
        · simp only [Prod.fst_add, Prod.snd_add, ← map_add]; congr 1; abel }
    convert (h1.image φ).union (ih.inter hz) using 1
    ext ⟨α, v, β⟩
    rw [Set.mem_setOf_eq, elim_iff hA]
    refine or_congr ?_ Iff.rfl
    constructor
    · rintro ⟨v0, β0, y, hy, h1, h2, h3, h4, h5⟩
      exact ⟨((α, v0, β0), y), ⟨⟨⟨h1, h2⟩, hy⟩, h3⟩, Prod.ext rfl (Prod.ext h4.symm h5.symm)⟩
    · rintro ⟨⟨⟨α', v0, β0⟩, y⟩, ⟨⟨⟨h1, h2⟩, hy⟩, h3⟩, h4⟩
      have e1 : α' = α := congrArg Prod.fst h4
      have e2 : v0 + y.1 = v := congrArg (fun t : ((N → ℕ) × X × (N → ℕ)) => t.2.1) h4
      have e3 : zr A (β0 + y.2.1) = β := congrArg (fun t : ((N → ℕ) × X × (N → ℕ)) => t.2.2) h4
      subst e1
      exact ⟨v0, β0, y, hy, h1, h2, h3, e2.symm, e3.symm⟩

end parikh

/-! ### Typed binary systems and spines -/

section trees

variable {N X : Type} [DecidableEq N] [AddCommMonoid X]

inductive CDn (R : N → Set (X × (N → ℕ))) (Q : Finset N) : ℕ → (N → ℕ) → X → (N → ℕ) → Prop
  | done (β : N → ℕ) (h : ∀ B ∈ Q, β B = 0) : CDn R Q 0 β 0 β
  | step (n : ℕ) (B : N) (hB : B ∈ Q) (α : N → ℕ) (c : X) (m : N → ℕ) (v : X) (β : N → ℕ)
      (hr : (c, m) ∈ R B) (h : CDn R Q n (α + m) v β) :
      CDn R Q (n+1) (α + Pi.single B 1) (c + v) β

variable {R : N → Set (X × (N → ℕ))} {Q : Finset N}

lemma CD.sized {α v β} (h : CD R Q α v β) : ∃ n, CDn R Q n α v β := by
  induction h with
  | done β h => exact ⟨0, .done β h⟩
  | step B hB α c m v β hr _ ih =>
    obtain ⟨n, h⟩ := ih
    exact ⟨n+1, .step n B hB α c m v β hr h⟩

lemma CDn.split {n α v β} (h : CDn R Q n α v β) : ∀ α1 α2, α = α1 + α2 →
    ∃ n1 n2 v1 v2 β1 β2, CDn R Q n1 α1 v1 β1 ∧ CDn R Q n2 α2 v2 β2 ∧ v = v1 + v2 ∧ β = β1 + β2 ∧
      n = n1 + n2 := by
  induction h with
  | done β h =>
    rintro α1 α2 rfl
    refine ⟨0, 0, 0, 0, α1, α2, .done _ fun B hB => ?_, .done _ fun B hB => ?_, by simp, rfl, rfl⟩ <;>
    · have := h B hB
      simp only [Pi.add_apply] at this
      omega
  | step n B hB α c m v β hr _ ih =>
    intro α1 α2 h
    have h1 := congrFun h B
    simp only [Pi.add_apply, Pi.single_eq_same] at h1
    by_cases h2 : 1 ≤ α1 B
    · obtain ⟨α1', rfl⟩ := take_one h2
      have h3 : α = α1' + α2 := by
        apply add_right_cancel (b := Pi.single B 1)
        rw [h]; abel
      obtain ⟨n1, n2, v1, v2, β1, β2, a, b, rfl, rfl, rfl⟩ := ih (α1' + m) α2 (by rw [h3]; abel)
      exact ⟨n1+1, n2, c + v1, v2, β1, β2, .step n1 B hB _ c m _ _ hr a, b, by abel, rfl, by omega⟩
    · obtain ⟨α2', rfl⟩ := take_one (show 1 ≤ α2 B by omega)
      have h3 : α = α1 + α2' := by
        apply add_right_cancel (b := Pi.single B 1)
        rw [h]; abel
      obtain ⟨n1, n2, v1, v2, β1, β2, a, b, rfl, rfl, rfl⟩ := ih α1 (α2' + m) (by rw [h3]; abel)
      exact ⟨n1, n2+1, v1, c + v2, β1, β2, a, .step n2 B hB _ c m _ _ hr b, by abel, rfl, by omega⟩

lemma single_inv {α : N → ℕ} {A B : N} (h : α + Pi.single B 1 = Pi.single A 1) : B = A ∧ α = 0 := by
  have hBA : B = A := by
    by_contra hne
    have := congrFun h B
    simp [hne] at this
  subst hBA
  exact ⟨rfl, by simpa using h⟩

lemma CDn.inv {n A v β} (hA : A ∈ Q) (h : CDn R Q n (Pi.single A 1) v β) :
    ∃ n' c m v', n = n' + 1 ∧ (c, m) ∈ R A ∧ CDn R Q n' m v' β ∧ v = c + v' := by
  generalize hα : (Pi.single A 1 : N → ℕ) = α at h
  cases h with
  | done β h =>
    have := h A hA
    rw [← hα] at this
    simp at this
  | step n B hB α c m v β hr h =>
    obtain ⟨rfl, rfl⟩ := single_inv hα.symm
    rw [zero_add] at h
    exact ⟨n, c, m, v, rfl, hr, h, rfl⟩

lemma CDn.inert {n A v β} (hA : A ∉ Q) (h : CDn R Q n (Pi.single A 1) v β) :
    v = 0 ∧ β = Pi.single A 1 := by
  generalize hα : (Pi.single A 1 : N → ℕ) = α at h
  cases h with
  | done β h => exact ⟨rfl, rfl⟩
  | step n B hB α c m v β hr h =>
    obtain ⟨rfl, rfl⟩ := single_inv hα.symm
    exact (hA hB).elim

lemma CDn.inert0 {n v β} (h : CDn R Q n 0 v β) : v = 0 ∧ β = 0 := by
  generalize hα : (0 : N → ℕ) = α at h
  cases h with
  | done β h => exact ⟨rfl, rfl⟩
  | step n B hB α c m v β hr h =>
    have := congrFun hα B
    simp at this

end trees

structure Sys (N : Type) (d : ℕ) where
  leafR : N → (Fin d → ℕ) → Prop
  unR : N → N → Prop
  binR : N → N → N → Prop
  lo : N → ℕ
  hi : N → ℕ
  leafFin : ∀ A, {c | leafR A c}.Finite
  leafLe : ∀ A c, leafR A c → lo A ≤ hi A
  leafSup : ∀ A c, leafR A c → ∀ a : Fin d, c a ≠ 0 → lo A ≤ a ∧ (a : ℕ) ≤ hi A
  unT : ∀ A B, unR A B → lo B = lo A ∧ hi B = hi A
  binT : ∀ A B C, binR A B C → lo B = lo A ∧ hi B = lo C ∧ hi C = hi A ∧
    lo B ≤ hi B ∧ lo C ≤ hi C

inductive Tr (N : Type) (d : ℕ) : Type
  | leaf (A : N) (c : Fin d → ℕ) : Tr N d
  | un (A : N) (t : Tr N d) : Tr N d
  | bin (A : N) (l r : Tr N d) : Tr N d

namespace Tr
variable {N : Type} {d : ℕ}

def root : Tr N d → N
  | leaf A _ => A
  | un A _ => A
  | bin A _ _ => A

lemma root_un (A : N) (t : Tr N d) : (Tr.un A t).root = A := rfl
lemma root_bin (A : N) (l r : Tr N d) : (Tr.bin A l r).root = A := rfl

def yv : Tr N d → (Fin d → ℕ)
  | leaf _ c => c
  | un _ t => yv t
  | bin _ l r => yv l + yv r

variable (S : Sys N d)

def wf : Tr N d → Prop
  | leaf A c => S.leafR A c
  | un A t => S.unR A t.root ∧ wf t
  | bin A l r => S.binR A l.root r.root ∧ wf l ∧ wf r

def endT : Tr N d → Tr N d
  | leaf A c => leaf A c
  | un _ t => endT t
  | bin A l r => if S.hi l.root = S.hi A then endT l else
      if S.lo r.root = S.lo A then endT r else bin A l r

def mT : Tr N d → (Fin d → ℕ)
  | leaf _ _ => 0
  | un _ t => mT t
  | bin A l r => if S.hi l.root = S.hi A then mT l + yv r else
      if S.lo r.root = S.lo A then yv l + mT r else 0

def IsEnd : Tr N d → Prop
  | leaf _ _ => True
  | un _ _ => False
  | bin A l r => ¬ S.hi l.root = S.hi A ∧ ¬ S.lo r.root = S.lo A

variable {S}

lemma yv_eq (t : Tr N d) : yv t = mT S t + yv (endT S t) := by
  induction t with
  | leaf A c => simp [mT, endT]
  | un A t ih => simpa [mT, endT, yv] using ih
  | bin A l r hl hr =>
    simp only [mT, endT]
    split
    · rw [yv, hl]; abel
    · split
      · rw [yv, hr]; abel
      · simp

lemma wf_le {t : Tr N d} (h : wf S t) : S.lo t.root ≤ S.hi t.root := by
  induction t with
  | leaf A c => exact S.leafLe A c h
  | un A t ih =>
    have := S.unT _ _ h.1
    have := ih h.2
    simp only [root_un, root_bin] at *
    omega
  | bin A l r hl hr =>
    have := S.binT _ _ _ h.1
    have := hl h.2.1
    have := hr h.2.2
    simp only [root_un, root_bin] at *
    omega

lemma yv_sup {t : Tr N d} (h : wf S t) : ∀ a : Fin d, yv t a ≠ 0 →
    S.lo t.root ≤ a ∧ (a : ℕ) ≤ S.hi t.root := by
  induction t with
  | leaf A c => exact S.leafSup A c h
  | un A t ih =>
    intro a ha
    have := S.unT _ _ h.1
    have := ih h.2 a ha
    simp only [root_un, root_bin] at *
    omega
  | bin A l r hl hr =>
    intro a ha
    have h1 := S.binT _ _ _ h.1
    have h2 := wf_le h.2.1
    have h3 := wf_le h.2.2
    simp only [yv, Pi.add_apply] at ha
    simp only [root_un, root_bin] at *
    rcases Nat.eq_zero_or_pos (yv l a) with h4 | h4
    · have := hr h.2.2 a (by omega)
      omega
    · have := hl h.2.1 a (by omega)
      omega

lemma end_spec {t : Tr N d} (h : wf S t) : wf S (endT S t) ∧ IsEnd S (endT S t) ∧
    S.lo (endT S t).root = S.lo t.root ∧ S.hi (endT S t).root = S.hi t.root := by
  induction t with
  | leaf A c => exact ⟨h, trivial, rfl, rfl⟩
  | un A t ih =>
    have h1 := S.unT _ _ h.1
    have h2 := ih h.2
    refine ⟨h2.1, h2.2.1, ?_, ?_⟩
    · exact h2.2.2.1.trans h1.1
    · exact h2.2.2.2.trans h1.2
  | bin A l r hl hr =>
    have h1 := S.binT _ _ _ h.1
    have h2 := hl h.2.1
    have h3 := hr h.2.2
    simp only [endT]
    split
    · rename_i h4
      exact ⟨h2.1, h2.2.1, h2.2.2.1.trans h1.1, h2.2.2.2.trans h4⟩
    · split
      · rename_i h4
        exact ⟨h3.1, h3.2.1, h3.2.2.1.trans h4, h3.2.2.2.trans h1.2.2.1⟩
      · rename_i h4 h5
        exact ⟨h, ⟨h4, h5⟩, rfl, rfl⟩

lemma end_self {t : Tr N d} (h : IsEnd S t) : endT S t = t ∧ mT S t = 0 := by
  cases t with
  | leaf A c => exact ⟨rfl, rfl⟩
  | un A t => exact h.elim
  | bin A l r => simp [endT, mT, h.1, h.2]

lemma mT_sup {t : Tr N d} (h : wf S t) : ∀ a : Fin d, mT S t a ≠ 0 →
    (a : ℕ) = S.lo t.root ∨ (a : ℕ) = S.hi t.root := by
  induction t with
  | leaf A c => intro a ha; simp [mT] at ha
  | un A t ih =>
    intro a ha
    have := S.unT _ _ h.1
    have := ih h.2 a ha
    simp only [root_un, root_bin] at *
    omega
  | bin A l r hl hr =>
    intro a ha
    have h1 := S.binT _ _ _ h.1
    simp only [mT] at ha
    simp only [root_un, root_bin] at *
    split at ha
    · rename_i h4
      simp only [Pi.add_apply] at ha
      rcases Nat.eq_zero_or_pos (mT S l a) with h5 | h5
      · have := yv_sup h.2.2 a (by omega)
        omega
      · have := hl h.2.1 a (by omega)
        omega
    · split at ha
      · rename_i h4 h6
        simp only [Pi.add_apply] at ha
        rcases Nat.eq_zero_or_pos (mT S r a) with h5 | h5
        · have := yv_sup h.2.1 a (by omega)
          omega
        · have := hr h.2.2 a (by omega)
          omega
      · simp at ha

end Tr

section sys
open Tr
open OMA.R_bounded_cfl_inherent_ambiguity_decidable_R1 (refinePieces)
variable {N : Type} {d : ℕ} [Finite N] (S : Sys N d)

abbrev Lf : Type := {p : N × (Fin d → ℕ) // S.leafR p.1 p.2}
abbrev Tok : Type := Lf S ⊕ (N × N × N)

instance : Finite (Lf S) := by
  have h : {p : N × (Fin d → ℕ) | S.leafR p.1 p.2}.Finite := by
    refine (Set.finite_iUnion (fun A => (S.leafFin A).image (fun c => (A, c)))).subset ?_
    rintro ⟨A, c⟩ h
    exact Set.mem_iUnion.2 ⟨A, c, h, rfl⟩
  exact h

/-- the token of an end tree -/
def IsTok : Tr N d → Tok S → Prop
  | .leaf A c, .inl p => p.1 = (A, c)
  | .bin A l r, .inr p => p = (A, l.root, r.root)
  | _, _ => False

open Classical in
def RR : N ⊕ Tok S → Set ((Fin d → ℕ) × (N ⊕ Tok S → ℕ))
  | .inr _ => ∅
  | .inl A =>
      {x | S.lo A = S.hi A ∧ S.leafR A x.1 ∧ x.2 = 0} ∪
      ({x | ∃ p : Lf S, S.lo A ≠ S.hi A ∧ p.1.1 = A ∧ x = (0, Pi.single (.inr (.inl p)) 1)} ∪
      ({x | ∃ B, S.unR A B ∧ x = (0, Pi.single (.inl B) 1)} ∪
      ({x | ∃ B C, S.binR A B C ∧ (S.lo A = S.hi A ∨ S.hi B = S.hi A ∨ S.lo C = S.lo A) ∧
          x = (0, Pi.single (.inl B) 1 + Pi.single (.inl C) 1)} ∪
      {x | ∃ B C, S.binR A B C ∧ ¬ (S.lo A = S.hi A ∨ S.hi B = S.hi A ∨ S.lo C = S.lo A) ∧
          x = (0, Pi.single (.inr (.inr (A, B, C))) 1)})))

open Classical in
lemma RR_semi (B : N ⊕ Tok S) : IsSemilinearSet (RR S B) := by
  apply IsSemilinearSet.of_finite
  rcases B with A | t
  · refine Set.Finite.union ?_ (Set.Finite.union ?_ (Set.Finite.union ?_ (Set.Finite.union ?_ ?_)))
    · refine ((S.leafFin A).image (fun c => (c, 0))).subset ?_
      rintro ⟨c, m⟩ ⟨_, h1, h2⟩
      exact ⟨c, h1, Prod.ext rfl h2.symm⟩
    · refine (Set.finite_range (fun p : Lf S =>
        ((0 : Fin d → ℕ), (Pi.single (.inr (.inl p)) 1 : N ⊕ Tok S → ℕ)))).subset ?_
      rintro _ ⟨p, _, _, rfl⟩; exact ⟨p, rfl⟩
    · refine (Set.finite_range (fun B : N =>
        ((0 : Fin d → ℕ), (Pi.single (.inl B) 1 : N ⊕ Tok S → ℕ)))).subset ?_
      rintro _ ⟨p, _, rfl⟩; exact ⟨p, rfl⟩
    · refine (Set.finite_range (fun B : N × N =>
        ((0 : Fin d → ℕ), (Pi.single (.inl B.1) 1 + Pi.single (.inl B.2) 1 : N ⊕ Tok S → ℕ)))).subset ?_
      rintro _ ⟨B, C, _, _, rfl⟩; exact ⟨(B, C), rfl⟩
    · refine (Set.finite_range (fun B : N × N =>
        ((0 : Fin d → ℕ), (Pi.single (.inr (.inr (A, B.1, B.2))) 1 : N ⊕ Tok S → ℕ)))).subset ?_
      rintro _ ⟨B, C, _, _, rfl⟩; exact ⟨(B, C), rfl⟩
  · exact Set.finite_empty

open Classical in
noncomputable def QQ : Finset (N ⊕ Tok S) :=
  haveI := Fintype.ofFinite (N ⊕ Tok S)
  Finset.univ.filter (fun x => x.isLeft = true)

lemma mem_QQ (x : N ⊕ Tok S) : x ∈ QQ S ↔ x.isLeft = true := by
  classical
  simp [QQ]

open Classical in
lemma one_semi (A : N ⊕ Tok S) (β : N ⊕ Tok S → ℕ) :
    IsSemilinearSet {v | CD (RR S) (QQ S) (Pi.single A 1) v β} := by
  haveI : AddMonoid.FG (Fin d → ℕ) := inferInstance
  have h := parikh (RR_semi S) (QQ S)
  have h2 := h.inter (semi_prod (IsSemilinearSet.singleton (Pi.single A 1 : N ⊕ Tok S → ℕ))
    (semi_prod (IsSemilinearSet.univ (M := Fin d → ℕ)) (IsSemilinearSet.singleton β)))
  have h3 := h2.image ((AddMonoidHom.fst (Fin d → ℕ) (N ⊕ Tok S → ℕ)).comp
    (AddMonoidHom.snd (N ⊕ Tok S → ℕ) _))
  convert h3 using 1
  ext v
  constructor
  · intro h
    exact ⟨(Pi.single A 1, v, β), ⟨h, rfl, trivial, rfl⟩, rfl⟩
  · rintro ⟨⟨a, v', b⟩, ⟨h, h4, _, h5⟩, h6⟩
    have e1 : a = Pi.single A 1 := h4
    have e2 : b = β := h5
    have e3 : v' = v := h6
    subst e1; subst e2; subst e3
    exact h

variable {S}

open Classical in
lemma cd_nt {A : N} {c m v β} (hr : (c, m) ∈ RR S (.inl A)) (h : CD (RR S) (QQ S) m v β) :
    CD (RR S) (QQ S) (Pi.single (.inl A) 1) (c + v) β := by
  have := CD.step (R := RR S) (Q := QQ S) (.inl A) ((mem_QQ S _).2 rfl) 0 c m v β hr (by rwa [zero_add])
  rwa [zero_add] at this

open Classical in
lemma cd_inert (t : Tok S) : CD (RR S) (QQ S) (Pi.single (.inr t) 1) 0 (Pi.single (.inr t) 1) := by
  refine .done _ fun B hB => ?_
  rw [mem_QQ] at hB
  rcases B with B | B
  · simp
  · simp at hB

open Classical in
lemma link {t : Tr N d} (h : wf S t) :
    (S.lo t.root = S.hi t.root → CD (RR S) (QQ S) (Pi.single (.inl t.root) 1) (yv t) 0) ∧
    (S.lo t.root ≠ S.hi t.root → ∃ τ, IsTok S (endT S t) τ ∧
      CD (RR S) (QQ S) (Pi.single (.inl t.root) 1) (mT S t) (Pi.single (.inr τ) 1)) := by
  induction t with
  | leaf A c =>
    constructor
    · intro e
      have := cd_nt (S := S) (A := A) (c := c) (m := 0) (v := 0) (β := 0)
        (Or.inl ⟨e, h, rfl⟩) (.done _ fun _ _ => rfl)
      rwa [add_zero] at this
    · intro e
      refine ⟨.inl ⟨(A, c), h⟩, rfl, ?_⟩
      have := cd_nt (S := S) (A := A) (Or.inr (Or.inl ⟨⟨(A, c), h⟩, e, rfl, rfl⟩)) (cd_inert _)
      rwa [add_zero] at this
  | un A t ih =>
    have h1 := S.unT _ _ h.1
    have h2 := ih h.2
    simp only [root_un, root_bin] at *
    constructor
    · intro e
      have := cd_nt (S := S) (A := A) (Or.inr (Or.inr (Or.inl ⟨_, h.1, rfl⟩))) (h2.1 (by omega))
      rwa [zero_add] at this
    · intro e
      obtain ⟨τ, h3, h4⟩ := h2.2 (by omega)
      have := cd_nt (S := S) (A := A) (Or.inr (Or.inr (Or.inl ⟨_, h.1, rfl⟩))) h4
      rw [zero_add] at this
      exact ⟨τ, h3, this⟩
  | bin A l r hl hr =>
    have h1 := S.binT _ _ _ h.1
    have h2 := hl h.2.1
    have h3 := hr h.2.2
    have h4 := wf_le h.2.1
    have h5 := wf_le h.2.2
    simp only [root_un, root_bin] at *
    constructor
    · intro e
      have := cd_nt (S := S) (A := A) (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, h.1, Or.inl e, rfl⟩))))
        ((h2.1 (by omega)).join (h3.1 (by omega)))
      rwa [zero_add, add_zero] at this
    · intro e
      simp only [endT, mT]
      split
      · rename_i h6
        obtain ⟨τ, h7, h8⟩ := h2.2 (by omega)
        have := cd_nt (S := S) (A := A)
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, h.1, Or.inr (Or.inl h6), rfl⟩))))
          (h8.join (h3.1 (by omega)))
        rw [zero_add, add_zero] at this
        exact ⟨τ, h7, this⟩
      · split
        · rename_i h6 h9
          obtain ⟨τ, h7, h8⟩ := h3.2 (by omega)
          have := cd_nt (S := S) (A := A)
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, h.1, Or.inr (Or.inr h9), rfl⟩))))
            ((h2.1 (by omega)).join h8)
          rw [zero_add, zero_add] at this
          exact ⟨τ, h7, this⟩
        · rename_i h6 h9
          refine ⟨.inr (A, l.root, r.root), rfl, ?_⟩
          have := cd_nt (S := S) (A := A)
            (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, h.1, by tauto, rfl⟩)))) (cd_inert _)
          rwa [add_zero] at this

open Classical in
lemma single_inj {K : Type} {a b : K} (h : (Pi.single a 1 : K → ℕ) = Pi.single b 1) : a = b :=
  (single_inv (α := 0) (by rw [zero_add]; exact h)).1

open Classical in
lemma back0 : ∀ n (A : N) v β, S.lo A = S.hi A →
    CDn (RR S) (QQ S) n (Pi.single (.inl A) 1) v β →
    β = 0 ∧ ∃ t, wf S t ∧ t.root = A ∧ yv t = v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A v β e h
  obtain ⟨n', c, m, v', rfl, hr, h, rfl⟩ := h.inv ((mem_QQ S _).2 rfl)
  rcases hr with ⟨_, h1, h2⟩ | ⟨p, h1, _⟩ | ⟨B, h1, h2⟩ | ⟨B, C, h1, _, h2⟩ | ⟨B, C, _, h1, _⟩
  · simp only at h1 h2
    subst h2
    obtain ⟨rfl, rfl⟩ := h.inert0
    exact ⟨rfl, .leaf A c, h1, rfl, by simp [yv]⟩
  · exact (h1 e).elim
  · cases h2
    have h3 := S.unT _ _ h1
    obtain ⟨rfl, t, h4, rfl, rfl⟩ := ih n' (by omega) B v' β (by omega) h
    exact ⟨rfl, .un A t, ⟨h1, h4⟩, rfl, by simp [yv]⟩
  · cases h2
    have h3 := S.binT _ _ _ h1
    obtain ⟨n1, n2, v1, v2, β1, β2, a, b, rfl, rfl, rfl⟩ := h.split _ _ rfl
    obtain ⟨rfl, t, h4, rfl, rfl⟩ := ih n1 (by omega) B v1 β1 (by omega) a
    obtain ⟨rfl, t', h5, rfl, rfl⟩ := ih n2 (by omega) C v2 β2 (by omega) b
    exact ⟨by simp, .bin A t t', ⟨h1, h4, h5⟩, rfl, by simp [yv]⟩
  · exact (h1 (Or.inl e)).elim

open Classical in
lemma back1 : ∀ n (A : N) v (τ : Tok S) (E : Tr N d), S.lo A ≠ S.hi A →
    CDn (RR S) (QQ S) n (Pi.single (.inl A) 1) v (Pi.single (.inr τ) 1) →
    wf S E → IsEnd S E → IsTok S E τ →
    ∃ t, wf S t ∧ t.root = A ∧ mT S t = v ∧ endT S t = E := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A v τ E e h wE eE tE
  have ninl : ∀ τ : Tok S, (Sum.inr τ : N ⊕ Tok S) ∉ QQ S := by
    intro τ; rw [mem_QQ]; simp
  obtain ⟨n', c, m, v', rfl, hr, h, rfl⟩ := h.inv ((mem_QQ S _).2 rfl)
  rcases hr with ⟨h1, _⟩ | ⟨p, _, h1, h2⟩ | ⟨B, h1, h2⟩ | ⟨B, C, h1, h0, h2⟩ | ⟨B, C, h1, _, h2⟩
  · exact (e h1).elim
  · cases h2
    obtain ⟨rfl, h3⟩ := h.inert (ninl _)
    have h4 := Sum.inr.inj (single_inj h3)
    subst h4
    obtain ⟨h5, h6⟩ := end_self eE
    refine ⟨E, wE, ?_, by rw [h6]; simp, h5⟩
    cases E with
    | leaf A' c' =>
      have : p.1 = (A', c') := tE
      rw [this] at h1; exact h1
    | un => exact eE.elim
    | bin => exact tE.elim
  · cases h2
    have h3 := S.unT _ _ h1
    obtain ⟨t, h4, rfl, rfl, h5⟩ := ih n' (by omega) B v' τ E (by omega) h wE eE tE
    exact ⟨.un A t, ⟨h1, h4⟩, rfl, by simp [mT], h5⟩
  · cases h2
    have h3 := S.binT _ _ _ h1
    obtain ⟨n1, n2, v1, v2, β1, β2, a, b, rfl, h6, rfl⟩ := h.split _ _ rfl
    by_cases h7 : S.hi B = S.hi A
    · obtain ⟨rfl, t', h5, rfl, rfl⟩ := back0 n2 C v2 β2 (by omega) b
      rw [add_zero] at h6
      subst h6
      obtain ⟨t, h4, rfl, rfl, h8⟩ := ih n1 (by omega) B v1 τ E (by omega) a wE eE tE
      exact ⟨.bin A t t', ⟨h1, h4, h5⟩, rfl, by simp [mT, h7], by simp [endT, h7, h8]⟩
    · have h9 : S.lo C = S.lo A := by tauto
      obtain ⟨rfl, t, h5, rfl, rfl⟩ := back0 n1 B v1 β1 (by omega) a
      rw [zero_add] at h6
      subst h6
      obtain ⟨t', h4, rfl, rfl, h8⟩ := ih n2 (by omega) C v2 τ E (by omega) b wE eE tE
      exact ⟨.bin A t t', ⟨h1, h5, h4⟩, rfl, by simp [mT, h7, h9], by simp [endT, h7, h9, h8]⟩
  · cases h2
    obtain ⟨rfl, h3⟩ := h.inert (ninl _)
    have h4 := Sum.inr.inj (single_inj h3)
    subst h4
    obtain ⟨h5, h6⟩ := end_self eE
    refine ⟨E, wE, ?_, by rw [h6]; simp, h5⟩
    cases E with
    | leaf => exact tE.elim
    | un => exact eE.elim
    | bin A' l r =>
      have : (A, B, C) = (A', l.root, r.root) := tE
      exact (congrArg Prod.fst this).symm

variable (S)

def VV (A : N) : Set (Fin d → ℕ) := {v | ∃ t, wf S t ∧ t.root = A ∧ yv t = v}
def VE (τ : Tok S) : Set (Fin d → ℕ) :=
  {v | ∃ t, wf S t ∧ IsEnd S t ∧ IsTok S t τ ∧ yv t = v}
open Classical in
def MM (A : N) (τ : Tok S) : Set (Fin d → ℕ) :=
  {v | CD (RR S) (QQ S) (Pi.single (.inl A) 1) v (Pi.single (.inr τ) 1)}
def TInj (A : N) : Prop := ∀ t t', wf S t → wf S t' → t.root = A → t'.root = A → yv t = yv t' → t = t'

omit [Finite N] in
lemma part_empty {S : Set (Fin d → ℕ)} {L} (h : ∀ x, x ∉ S) : PartP S L :=
  ⟨∅, Set.finite_empty, fun x => ⟨fun hx => (h x hx).elim, fun ⟨_, hU, _⟩ => hU.elim⟩,
    fun _ h => h.elim, fun _ h => h.elim⟩

omit [Finite N] in
lemma part_mono {S : Set (Fin d → ℕ)} {L L' : Set (Fin d → ℕ) → Prop} (h : PartP S L)
    (hL : ∀ U, U ⊆ S → L U → L' U) : PartP S L' := by
  obtain ⟨A, fA, sA, dA, lA⟩ := h
  exact ⟨A, fA, sA, dA, fun U hU => hL U (fun x hx => (sA x).2 ⟨U, hU, hx⟩) (lA U hU)⟩

theorem main_sys : ∀ n (A : N), S.hi A - S.lo A = n → TInj S A →
    PartP (VV S A) (StrP (S.lo A) (S.hi A)) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hn inj
  by_cases ne : ∃ t, wf S t ∧ t.root = A
  swap
  · exact part_empty (fun x ⟨t, h1, h2, _⟩ => ne ⟨t, h1, h2⟩)
  obtain ⟨t0, wt0, rt0⟩ := ne
  have le : S.lo A ≤ S.hi A := by have := wf_le wt0; rwa [rt0] at this
  by_cases e : S.lo A = S.hi A
  · have hV : VV S A = {v | CD (RR S) (QQ S) (Pi.single (.inl A) 1) v 0} := by
      ext v
      constructor
      · rintro ⟨t, h1, rfl, rfl⟩
        exact (link h1).1 e
      · intro h
        obtain ⟨n, h⟩ := CD.sized h
        exact (back0 n A v 0 e h).2
    have h1 := semilinear_part (one_semi S (.inl A) 0)
    rw [← hV] at h1
    refine part_mono h1 ?_
    rintro U hU ⟨k, P, b, iP, rfl⟩
    have sP : ∀ i a, P (Pi.single i 1) a ≠ 0 → S.lo A ≤ (a : ℕ) ∧ (a : ℕ) ≤ S.hi A := by
      intro i a h
      obtain ⟨t, h1, h2, h3⟩ := hU ⟨Pi.single i 1, rfl⟩
      have := yv_sup h1 a (by rw [h3, Pi.add_apply]; omega)
      rwa [h2] at this
    refine ⟨k, P, b, ⟨iP, ?_, ?_⟩, sP, rfl⟩
    · intro i a b c hab hbc
      by_contra hcon
      push Not at hcon
      have := sP i a hcon.1
      have := sP i b hcon.2.1
      have : (a : ℕ) < b := hab
      omega
    · intro i j a b c e hab hbc hce
      by_contra hcon
      push Not at hcon
      have := sP i a hcon.1
      have := sP j b hcon.2.1
      have : (a : ℕ) < b := hab
      omega
  · have glue : ∀ τ, ∀ v ∈ MM S A τ, ∀ E, wf S E → IsEnd S E → IsTok S E τ →
        ∃ t, wf S t ∧ t.root = A ∧ mT S t = v ∧ endT S t = E := by
      intro τ v hv E h1 h2 h3
      obtain ⟨n, h⟩ := CD.sized hv
      exact back1 n A v τ E e h h1 h2 h3
    have tok_uniq : ∀ E τ τ', IsTok S E τ → IsTok S E τ' → τ = τ' := by
      intro E τ τ' h h'
      cases E with
      | leaf A c =>
        rcases τ with p | p <;> rcases τ' with p' | p'
        · exact congrArg Sum.inl (Subtype.ext (Eq.trans h (Eq.symm h')))
        · exact h'.elim
        · exact h.elim
        · exact h.elim
      | un => cases τ <;> exact h.elim
      | bin A l r =>
        rcases τ with p | p <;> rcases τ' with p' | p'
        · exact h.elim
        · exact h.elim
        · exact h'.elim
        · exact congrArg Sum.inr (Eq.trans h (Eq.symm h'))
    refine refinePieces _ (A := Set.range (fun τ => Sm (MM S A τ) (VE S τ))) (Set.finite_range _)
      ?_ ?_ ?_
    · intro z
      constructor
      · rintro ⟨t, h1, rfl, rfl⟩
        obtain ⟨τ, h2, h3⟩ := (link h1).2 e
        obtain ⟨h4, h5, _⟩ := end_spec h1
        exact ⟨_, ⟨τ, rfl⟩, mT S t, h3, yv (endT S t), ⟨_, h4, h5, h2, rfl⟩, yv_eq t⟩
      · rintro ⟨_, ⟨τ, rfl⟩, x, hx, y, ⟨E, h1, h2, h3, rfl⟩, rfl⟩
        obtain ⟨t, h4, h5, h6, h7⟩ := glue τ x hx E h1 h2 h3
        exact ⟨t, h4, h5, by rw [yv_eq (S := S) t, h6, h7]⟩
    · rintro _ ⟨τ, rfl⟩ _ ⟨τ', rfl⟩ z ⟨x, hx, y, ⟨E, h1, h2, h3, rfl⟩, rfl⟩
        ⟨x', hx', y', ⟨E', h1', h2', h3', rfl⟩, hz⟩
      obtain ⟨t, h4, h5, h6, h7⟩ := glue τ x hx E h1 h2 h3
      obtain ⟨t', h4', h5', h6', h7'⟩ := glue τ' x' hx' E' h1' h2' h3'
      have : t = t' := inj t t' h4 h4' h5 h5' (by
        rw [yv_eq (S := S) t, yv_eq (S := S) t', h6, h7, h6', h7', hz])
      subst this
      rw [h7] at h7'
      subst h7'
      rw [tok_uniq E τ τ' h3 h3']
    · rintro _ ⟨τ, rfl⟩
      by_cases hM : ∃ m, m ∈ MM S A τ
      swap
      · exact part_empty (fun z ⟨x, hx, _⟩ => hM ⟨x, hx⟩)
      by_cases hE : ∃ E, wf S E ∧ IsEnd S E ∧ IsTok S E τ
      swap
      · exact part_empty (fun z ⟨_, _, _, ⟨E, h1, h2, h3, _⟩, _⟩ => hE ⟨E, h1, h2, h3⟩)
      obtain ⟨m0, hm0⟩ := hM
      obtain ⟨E0, w0, i0, k0⟩ := hE
      have si : SumInj (MM S A τ) (VE S τ) := by
        rintro x hx _ ⟨E, h1, h2, h3, rfl⟩ x' hx' _ ⟨E', h1', h2', h3', rfl⟩ hz
        obtain ⟨t, h4, h5, h6, h7⟩ := glue τ x hx E h1 h2 h3
        obtain ⟨t', h4', h5', h6', h7'⟩ := glue τ x' hx' E' h1' h2' h3'
        have : t = t' := inj t t' h4 h4' h5 h5' (by
          rw [yv_eq (S := S) t, yv_eq (S := S) t', h6, h7, h6', h7', hz])
        subst this
        exact ⟨h6.symm.trans h6', by rw [← h7, ← h7']⟩
      refine part_sum (L2 := StrP (S.lo A) (S.hi A)) (semilinear_part (one_semi S (.inl A) _)) ?_ si ?_
      · obtain ⟨t0, a1, a2, a3, a4⟩ := glue τ m0 hm0 E0 w0 i0 k0
        obtain ⟨_, _, a5, a6⟩ := end_spec a1
        rw [a4, a2] at a5 a6
        cases E0 with
        | un => exact i0.elim
        | leaf A' c =>
          rcases τ with p | p
          swap
          · exact k0.elim
          have hp : p.1 = (A', c) := k0
          have hV : VE S (.inl p) = {c} := by
            ext v
            constructor
            · rintro ⟨E, h1, h2, h3, rfl⟩
              cases E with
              | leaf A'' c' =>
                have h4 : p.1 = (A'', c') := h3
                rw [hp] at h4
                exact (congrArg Prod.snd h4).symm
              | un => exact h2.elim
              | bin => exact h3.elim
            · rintro rfl
              exact ⟨.leaf A' v, w0, trivial, k0, rfl⟩
          rw [hV]
          refine ⟨{{c}}, Set.finite_singleton _, fun x => by simp, ?_, ?_⟩
          · rintro U hU V hV _ _ _
            rw [Set.mem_singleton_iff.1 hU, Set.mem_singleton_iff.1 hV]
          · rintro U hU
            rw [Set.mem_singleton_iff.1 hU]
            refine ⟨0, 0, c, ⟨fun _ _ _ => Subsingleton.elim _ _, fun i => i.elim0,
              fun i => i.elim0⟩, fun i => i.elim0, ?_⟩
            ext x; simp
        | bin A' l0 r0 =>
          rcases τ with p | p
          · exact k0.elim
          have hp : p = (A', l0.root, r0.root) := k0
          subst hp
          have hb := S.binT _ _ _ w0.1
          have hi1 := i0.1
          have hi2 := i0.2
          simp only [root_un, root_bin] at a5 a6
          have mk : ∀ l r, wf S l → wf S r → l.root = l0.root → r.root = r0.root →
              wf S (.bin A' l r) ∧ IsEnd S (.bin A' l r) ∧
                IsTok S (.bin A' l r) (.inr (A', l0.root, r0.root)) := by
            intro l r h1 h2 h3 h4
            refine ⟨⟨by rw [h3, h4]; exact w0.1, h1, h2⟩, ⟨by rw [h3]; exact hi1, by rw [h4]; exact hi2⟩, ?_⟩
            change _ = _
            rw [h3, h4]
          have eqs : ∀ l r l' r', wf S l → wf S r → l.root = l0.root → r.root = r0.root →
              wf S l' → wf S r' → l'.root = l0.root → r'.root = r0.root →
              yv l + yv r = yv l' + yv r' → l = l' ∧ r = r' := by
            intro l r l' r' h1 h2 h3 h4 h1' h2' h3' h4' hz
            obtain ⟨b1, b2, b3⟩ := mk l r h1 h2 h3 h4
            obtain ⟨b1', b2', b3'⟩ := mk l' r' h1' h2' h3' h4'
            obtain ⟨t, c1, c2, c3, c4⟩ := glue _ m0 hm0 _ b1 b2 b3
            obtain ⟨t', c1', c2', c3', c4'⟩ := glue _ m0 hm0 _ b1' b2' b3'
            have : t = t' := inj t t' c1 c1' c2 c2' (by
              rw [yv_eq (S := S) t, yv_eq (S := S) t', c3, c4, c3', c4']
              simp only [yv]; rw [hz])
            subst this
            rw [c4] at c4'
            injection c4' with _ d1 d2
            exact ⟨d1, d2⟩
          have hV : VE S (.inr (A', l0.root, r0.root)) = Sm (VV S l0.root) (VV S r0.root) := by
            ext v
            constructor
            · rintro ⟨E, h1, h2, h3, rfl⟩
              cases E with
              | leaf => exact h3.elim
              | un => exact h2.elim
              | bin A'' l r =>
                have h4 : (A', l0.root, r0.root) = (A'', l.root, r.root) := h3
                simp only [Prod.mk.injEq] at h4
                exact ⟨yv l, ⟨l, h1.2.1, h4.2.1.symm, rfl⟩, yv r, ⟨r, h1.2.2, h4.2.2.symm, rfl⟩, rfl⟩
            · rintro ⟨_, ⟨l, h1, h2, rfl⟩, _, ⟨r, h3, h4, rfl⟩, rfl⟩
              obtain ⟨b1, b2, b3⟩ := mk l r h1 h3 h2 h4
              exact ⟨_, b1, b2, b3, rfl⟩
          rw [hV]
          have p1 := ih (S.hi l0.root - S.lo l0.root) (by omega) l0.root rfl (by
            intro l l' h1 h1' h2 h2' h3
            exact (eqs l r0 l' r0 h1 w0.2.2 h2 rfl h1' w0.2.2 h2' rfl (by rw [h3])).1)
          have p2 := ih (S.hi r0.root - S.lo r0.root) (by omega) r0.root rfl (by
            intro l l' h1 h1' h2 h2' h3
            exact (eqs l0 l l0 l' w0.2.1 h1 rfl h2 w0.2.1 h1' rfl h2' (by rw [h3])).2)
          have sj : SumInj (VV S l0.root) (VV S r0.root) := by
            rintro _ ⟨l, h1, h2, rfl⟩ _ ⟨r, h3, h4, rfl⟩ _ ⟨l', h1', h2', rfl⟩ _ ⟨r', h3', h4', rfl⟩ hz
            obtain ⟨rfl, rfl⟩ := eqs l r l' r' h1 h3 h2 h4 h1' h3' h2' h4' hz
            exact ⟨rfl, rfl⟩
          refine part_sum p1 p2 sj ?_
          intro U V hU hV sU sV
          have hUV : SumInj U V := fun x hx y hy x' hx' y' hy' =>
            sj x (hU hx) y (hV hy) x' (hU hx') y' (hV hy')
          have q1 : S.lo l0.root = S.lo A := by omega
          have q2 : S.hi r0.root = S.hi A := by omega
          rw [q1] at sU
          rw [q2, ← hb.2.1] at sV
          exact str_split (by omega) (by omega) hUV sU sV
      · intro U V hU hV fU sV
        refine str_outer le (fun x hx y hy x' hx' y' hy' =>
          si x (hU hx) y (hV hy) x' (hU hx') y' (hV hy')) fU ?_ sV
        intro x hx a ha
        obtain ⟨t, h4, h5, h6, h7⟩ := glue τ x (hU hx) E0 w0 i0 k0
        have := mT_sup h4 a (by rw [h6]; exact ha)
        rwa [h5] at this

end sys

/-! ### From an unambiguous grammar to the typed tree system -/

section cfg
open Tr

abbrev St : Type := ℕ × ℕ

variable (w : ℕ → List ℕ) (d : ℕ)

def stp (p : St) (a : ℕ) (q : St) (c : Fin d → ℕ) : Prop :=
  (p.2 < (w p.1).length ∧ (w p.1)[p.2]? = some a ∧ q = (p.1, p.2+1) ∧ c = 0) ∨
  (p.2 = (w p.1).length ∧ p.1 ≤ q.1 ∧ q.2 = 1 ∧ (w q.1)[0]? = some a ∧
    ∃ h : q.1 < d, c = Pi.single ⟨q.1, h⟩ 1)

inductive Pth : St → List (ℕ × St) → St → (Fin d → ℕ) → Prop
  | nil (p : St) : Pth p [] p 0
  | cons (p : St) (a : ℕ) (r : St) (c : Fin d → ℕ) (π : List (ℕ × St)) (q : St) (c' : Fin d → ℕ)
      (h : stp w d p a r c) (h' : Pth r π q c') : Pth p ((a, r) :: π) q (c + c')

variable {w d}

lemma stp_mono {p a q c} (h : stp w d p a q c) : p.1 ≤ q.1 ∧ ∀ i : Fin d, c i ≠ 0 →
    (i : ℕ) = q.1 ∧ w i ≠ [] := by
  rcases h with ⟨_, _, rfl, rfl⟩ | ⟨_, h1, _, h2, h, rfl⟩
  · exact ⟨le_rfl, fun i hi => by simp at hi⟩
  · refine ⟨h1, fun i hi => ?_⟩
    have : i = ⟨q.1, h⟩ := by
      by_contra hne
      simp [hne] at hi
    subst this
    refine ⟨rfl, fun h3 => ?_⟩
    simp only at h3
    rw [h3] at h2
    simp at h2

lemma Pth.mono {p π q c} (h : Pth w d p π q c) : p.1 ≤ q.1 := by
  induction h with
  | nil => exact le_rfl
  | cons p a r c π q c' h _ ih => exact (stp_mono h).1.trans ih

lemma Pth.sup {p π q c} (h : Pth w d p π q c) : ∀ i : Fin d, c i ≠ 0 → p.1 ≤ i ∧ w i ≠ [] := by
  induction h with
  | nil => intro i hi; simp at hi
  | cons p a r c π q c' h _ ih =>
    intro i hi
    have h1 := stp_mono h
    simp only [Pi.add_apply] at hi
    by_cases h2 : c i = 0
    · have := ih i (by omega)
      exact ⟨h1.1.trans this.1, this.2⟩
    · have := h1.2 i h2
      exact ⟨by rw [this.1]; exact h1.1, this.2⟩

lemma Pth.app {p π r c} (h : Pth w d p π r c) {π' q c'} (h' : Pth w d r π' q c') :
    Pth w d p (π ++ π') q (c + c') := by
  induction h with
  | nil => simpa using h'
  | cons p a r c π q c1 h _ ih =>
    rw [add_assoc]
    exact .cons _ _ _ _ _ _ _ h (ih h')

lemma Pth.split {π1 π2 : List (ℕ × St)} : ∀ {p q c}, Pth w d p (π1 ++ π2) q c →
    ∃ r c1 c2, Pth w d p π1 r c1 ∧ Pth w d r π2 q c2 ∧ c = c1 + c2 := by
  induction π1 with
  | nil => intro p q c h; exact ⟨p, 0, c, .nil p, h, by simp⟩
  | cons x π1 ih =>
    intro p q c h
    rw [List.cons_append] at h
    cases h with
    | cons _ a r c π _ c' h h' =>
      obtain ⟨r', c1, c2, h1, h2, rfl⟩ := ih h'
      exact ⟨r', c + c1, c2, .cons _ _ _ _ _ _ _ h h1, h2, by rw [add_assoc]⟩

lemma Pth.nil_inv {p q c} (h : Pth w d p [] q c) : q = p ∧ c = 0 := by
  cases h; exact ⟨rfl, rfl⟩

def Fnl (w : ℕ → List ℕ) (q : St) : Prop := q.2 = (w q.1).length

lemma final_step {p a r c c'} (hp : Fnl w p) (h : stp w d p a r c) : c + c' ≠ 0 := by
  rcases h with ⟨h1, _⟩ | ⟨_, _, _, _, h, rfl⟩
  · unfold Fnl at hp; omega
  · intro h0
    have := congrFun h0 ⟨r.1, h⟩
    simp at this

lemma Pth.det {p π q c} (h : Pth w d p π q c) : ∀ {π' q'}, Pth w d p π' q' c → Fnl w q →
    Fnl w q' → π = π' ∧ q = q' := by
  induction h with
  | nil p =>
    intro π' q' h' f f'
    generalize hc : (0 : Fin d → ℕ) = c0 at h'
    cases h' with
    | nil => exact ⟨rfl, rfl⟩
    | cons _ a r c π _ c' h1 h2 => exact (final_step f h1 hc.symm).elim
  | cons p a r c π q c' h h2 ih =>
    intro π' q' h' f f'
    generalize hc : c + c' = c0 at h'
    cases h' with
    | nil => exact (final_step f' h hc).elim
    | cons _ a1 r1 c1 π1 _ c1' h1 h2' =>
      have key : a = a1 ∧ r = r1 ∧ c = c1 := by
        rcases h with ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4, g5, g6⟩ <;>
        rcases h1 with ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4, k5, k6⟩
        · rw [g2] at k2
          exact ⟨Option.some.inj k2, g3.trans k3.symm, g4.trans k4.symm⟩
        · omega
        · omega
        · have hr : r.1 = r1.1 := by
            have e1 := congrFun hc ⟨r.1, g5⟩
            have e2 := congrFun hc ⟨r1.1, k5⟩
            simp only [g6, k6, Pi.add_apply, Pi.single_apply, Fin.mk.injEq, if_true] at e1 e2
            by_contra hne
            rw [if_neg hne] at e1
            rw [if_neg (Ne.symm hne)] at e2
            have s1 := (h2'.sup ⟨r.1, g5⟩ (by omega)).1
            have s2 := (h2.sup ⟨r1.1, k5⟩ (by omega)).1
            simp only at s1 s2
            omega
          have hr' : r = r1 := Prod.ext hr (g3.trans k3.symm)
          subst hr'
          rw [g4] at k4
          exact ⟨Option.some.inj k4, rfl, g6.trans k6.symm⟩
      obtain ⟨rfl, rfl, rfl⟩ := key
      have hc' : c' = c1' := add_left_cancel hc
      subst hc'
      obtain ⟨rfl, rfl⟩ := ih h2' f f'
      exact ⟨rfl, rfl⟩

lemma seg_zero {x : ℕ → ℕ} {l n : ℕ} (h : ∀ j, l ≤ j → j < l + n → x j = 0) : seg w x l n = [] := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    simp only [seg]
    rw [h l le_rfl (by omega), ih (fun j h1 h2 => h j (by omega) (by omega))]
    rfl

lemma seg_skip {x y : ℕ → ℕ} {l n : ℕ} (h : ∀ j, w j = [] ∨ x j = y j) : seg w x l n = seg w y l n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    simp only [seg]
    rw [ih]
    rcases h l with h | h
    · rw [h, pow_nil, pow_nil]
    · rw [h]

lemma seg_first (j : Fin d) (c : Fin d → ℕ) (hc : ∀ i, c i ≠ 0 → (j : ℕ) ≤ i) :
    seg w (ext0 (Pi.single j 1 + c)) 0 (d+1) = w j ++ seg w (ext0 c) 0 (d+1) := by
  have hj := j.2
  have hd : d + 1 = j + (d - j + 1) := by omega
  have z : ∀ i, i < (j : ℕ) → ext0 c i = 0 := by
    intro i hi
    by_contra h
    have hid : i < d := by omega
    simp only [ext0, hid, dif_pos] at h
    have := hc _ h
    simp only at this
    omega
  have e : ∀ i, i ≠ (j : ℕ) → ext0 (Pi.single j 1 + c) i = ext0 c i := by
    intro i hi
    by_cases hid : i < d
    · simp [ext0, hid, Pi.single_apply, Fin.ext_iff, hi]
    · simp [ext0, hid]
  have ej : ext0 (Pi.single j 1 + c) j = 1 + ext0 c j := by simp [ext0]
  rw [hd, seg_add, seg_add w (ext0 c)]
  rw [seg_zero (fun i _ h => by rw [e i (by omega)]; exact z i (by omega)),
    seg_zero (x := ext0 c) (fun i _ h => z i (by omega))]
  simp only [List.nil_append, zero_add, seg, ej, pow_add', pow_one', List.append_assoc]
  rw [seg_congr w (fun i h1 _ => e i (by omega))]

lemma Pth.letters {p π q c} (h : Pth w d p π q c) : Fnl w q →
    π.map Prod.fst = (w p.1).drop p.2 ++ seg w (ext0 c) 0 (d+1) := by
  induction h with
  | nil p =>
    intro f
    rw [seg_zero (fun j _ _ => by simp [ext0]), f]
    simp
  | cons p a r c π q c' h h' ih =>
    intro f
    have ih := ih f
    rcases h with ⟨g1, g2, rfl, rfl⟩ | ⟨g1, g2, g3, g4, g5, rfl⟩
    · rw [List.map_cons, ih, zero_add]
      simp only
      rw [List.drop_eq_getElem_cons g1]
      rw [List.getElem?_eq_getElem g1] at g2
      rw [Option.some.inj g2]
      rfl
    · rw [List.map_cons, ih, seg_first ⟨r.1, g5⟩ c' (fun i hi => (h'.sup i hi).1), g1, g3]
      simp only [List.drop_length, List.nil_append]
      cases hw : w r.1 with
      | nil => rw [hw] at g4; simp at g4
      | cons b l => rw [hw] at g4; simp at g4; simp [g4]

lemma block (a : ℕ) : ∀ m o, o + m = (w a).length → ∃ π, Pth w d (a, o) π (a, (w a).length) 0 := by
  intro m
  induction m with
  | zero => intro o h; rw [add_zero] at h; subst h; exact ⟨[], .nil _⟩
  | succ m ih =>
    intro o h
    obtain ⟨π, hπ⟩ := ih (o+1) (by omega)
    have hlt : o < (w a).length := by omega
    have := Pth.cons (a, o) (w a)[o] (a, o+1) 0 π _ 0
      (Or.inl ⟨hlt, List.getElem?_eq_getElem hlt, rfl, rfl⟩) hπ
    rw [add_zero] at this
    exact ⟨_, this⟩

lemma Pth.exist : ∀ n (x : Fin d → ℕ), ∑ i, x i = n → ∀ i : ℕ, (∀ a, x a ≠ 0 → i ≤ a ∧ w a ≠ []) →
    ∃ π q, Fnl w q ∧ Pth w d (i, (w i).length) π q x := by
  intro n
  induction n with
  | zero =>
    intro x hx i _
    have : x = 0 := funext fun a => (Finset.sum_eq_zero_iff.1 hx) a (Finset.mem_univ a)
    subst this
    exact ⟨[], (i, (w i).length), rfl, .nil _⟩
  | succ n ih =>
    intro x hx i h
    have ne : ∃ a, x a ≠ 0 := by
      by_contra hc
      push Not at hc
      simp [hc] at hx
    obtain ⟨a, ha, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin d)) {a | x a ≠ 0} ne
    obtain ⟨x', rfl⟩ := take_one (Nat.one_le_iff_ne_zero.2 ha)
    have hs : ∑ i, x' i = n := by
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
        if_true] at hx
      omega
    obtain ⟨π, q, fq, hπ⟩ := ih x' hs a (by
      intro b hb
      have hb' : (x' + Pi.single a 1 : Fin d → ℕ) b ≠ 0 := by
        simp only [Pi.add_apply]; omega
      refine ⟨?_, (h b hb').2⟩
      have := hmin b hb'
      exact not_lt.1 this)
    have hw := (h a ha).2
    have hpos : 0 < (w a).length := List.length_pos_iff.2 hw
    obtain ⟨π0, h0⟩ := block (w := w) (d := d) a ((w a).length - 1) 1 (by omega)
    have h1 : stp w d (i, (w i).length) (w a)[0] (a, 1) (Pi.single a 1) :=
      Or.inr ⟨rfl, (h a ha).1, rfl, List.getElem?_eq_getElem hpos, a.2, rfl⟩
    have h2 := Pth.cons _ _ _ _ _ _ _ h1 (h0.app hπ)
    rw [zero_add, add_comm] at h2
    exact ⟨_, q, fq, h2⟩

def Bd (d M : ℕ) (q : St) : Prop := q.1 ≤ d ∧ q.2 ≤ M

lemma Pth.bd {M : ℕ} (hM : ∀ i ≤ d, (w i).length ≤ M) {p π q c} (h : Pth w d p π q c) :
    Bd d M p → Bd d M q := by
  induction h with
  | nil => exact id
  | cons p a r c π q c' h _ ih =>
    intro hp
    apply ih
    rcases h with ⟨g1, _, rfl, _⟩ | ⟨_, _, g3, g4, g5, _⟩
    · have := hM p.1 hp.1
      exact ⟨hp.1, by simp only; omega⟩
    · have h1 := hM r.1 g5.le
      have : 0 < (w r.1).length := by
        by_contra h0
        have : w r.1 = [] := List.length_eq_zero_iff.1 (by omega)
        rw [this] at g4; simp at g4
      exact ⟨g5.le, by omega⟩

/-! the grammar side -/

lemma D_app {rl : List EncRule} {ds1 α u1 ds2 β u2} (h : D rl ds1 α u1) (h' : D rl ds2 β u2) :
    D rl (ds1 ++ ds2) (α ++ β) (u1 ++ u2) := by
  induction h with
  | nil => exact h'
  | tm t ds α w _ ih => exact .tm t _ _ _ ih
  | nt r hr ds α w _ ih =>
    have h1 := ih
    rw [List.append_assoc] at h1
    exact .nt r hr _ _ _ h1

lemma D_split {rl : List EncRule} {ds γ u} (h : D rl ds γ u) : ∀ α β, γ = α ++ β →
    ∃ ds1 ds2 u1 u2, D rl ds1 α u1 ∧ D rl ds2 β u2 ∧ ds = ds1 ++ ds2 ∧ u = u1 ++ u2 := by
  induction h with
  | nil =>
    intro α β h
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h.symm
    exact ⟨[], [], [], [], .nil, .nil, rfl, rfl⟩
  | tm t ds α' w h' ih =>
    intro α β h
    cases α with
    | nil => exact ⟨[], ds, [], _, .nil, by rw [← show _ = β from h]; exact .tm t _ _ _ h', rfl, rfl⟩
    | cons s α =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨ds1, ds2, u1, u2, a, b, rfl, rfl⟩ := ih α β h
      exact ⟨ds1, ds2, t :: u1, u2, .tm t _ _ _ a, b, rfl, rfl⟩
  | nt r hr ds α' w h' ih =>
    intro α β h
    cases α with
    | nil => exact ⟨[], r :: ds, [], _, .nil, by rw [← show _ = β from h]; exact .nt r hr _ _ _ h', rfl, rfl⟩
    | cons s α =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨ds1, ds2, u1, u2, a, b, rfl, rfl⟩ := ih ((rl[r]).2 ++ α) β (by rw [h, List.append_assoc])
      exact ⟨r :: ds1, ds2, u1, u2, .nt r hr _ _ _ a, b, rfl, rfl⟩

def sf (rl : List EncRule) (start : ℕ) : Set (List EncSym) :=
  {α | ∃ β ∈ ([Sum.inr start] :: rl.map Prod.snd), α.Sublist β}

lemma sf_fin (rl : List EncRule) (start : ℕ) : (sf rl start).Finite := by
  refine ((List.finite_toSet (([Sum.inr start] :: rl.map Prod.snd).flatMap List.sublists))).subset ?_
  rintro α ⟨β, hβ, h⟩
  exact List.mem_flatMap.2 ⟨β, hβ, List.mem_sublists.2 h⟩

lemma sf_sub {rl : List EncRule} {start : ℕ} {α β} (h : α ∈ sf rl start) (h' : β.Sublist α) :
    β ∈ sf rl start := by
  obtain ⟨γ, h1, h2⟩ := h
  exact ⟨γ, h1, h'.trans h2⟩

abbrev NT (d M : ℕ) (rl : List EncRule) (start : ℕ) : Type :=
  {x : St × List EncSym × St // Bd d M x.1 ∧ x.2.1 ∈ sf rl start ∧ Bd d M x.2.2}

instance (d M : ℕ) (rl : List EncRule) (start : ℕ) : Finite (NT d M rl start) := by
  have hB : {q : St | Bd d M q}.Finite := by
    refine ((Set.finite_Iic d).prod (Set.finite_Iic M)).subset ?_
    rintro ⟨a, b⟩ h; exact h
  have := hB.prod ((sf_fin rl start).prod hB)
  exact this.subset (fun x h => h)

def sys (w : ℕ → List ℕ) (d M : ℕ) (rl : List EncRule) (start : ℕ) : Sys (NT d M rl start) d where
  leafR A c := (A.1.2.1 = [] ∧ A.1.2.2 = A.1.1 ∧ c = 0) ∨
    ∃ a, A.1.2.1 = [Sum.inl a] ∧ stp w d A.1.1 a A.1.2.2 c
  unR A B := B.1.1 = A.1.1 ∧ B.1.2.2 = A.1.2.2 ∧ ∃ X, A.1.2.1 = [Sum.inr X] ∧ (X, B.1.2.1) ∈ rl
  binR A B C := ∃ s β, β ≠ [] ∧ A.1.2.1 = s :: β ∧ B.1.2.1 = [s] ∧ C.1.2.1 = β ∧
    B.1.1 = A.1.1 ∧ C.1.2.2 = A.1.2.2 ∧ B.1.2.2 = C.1.1 ∧ B.1.1.1 ≤ B.1.2.2.1 ∧ C.1.1.1 ≤ C.1.2.2.1
  lo A := A.1.1.1
  hi A := A.1.2.2.1
  leafFin A := by
    refine ((Set.finite_singleton (0 : Fin d → ℕ)).union
      (Set.finite_range (fun i : Fin d => (Pi.single i 1 : Fin d → ℕ)))).subset ?_
    rintro c (⟨_, _, h⟩ | ⟨a, _, ⟨_, _, _, h⟩ | ⟨_, _, _, _, h, h'⟩⟩)
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr ⟨_, h'.symm⟩
  leafLe A c h := by
    rcases h with ⟨_, h, _⟩ | ⟨a, _, h⟩
    · rw [h]
    · exact (stp_mono h).1
  leafSup A c h i hi := by
    rcases h with ⟨_, _, h⟩ | ⟨a, _, h⟩
    · rw [h] at hi; simp at hi
    · have h1 := stp_mono h
      have h2 := (h1.2 i hi).1
      have h3 := h1.1
      omega
  unT A B h := ⟨by rw [h.1], by rw [h.2.1]⟩
  binT A B C h := by
    obtain ⟨_, _, _, _, _, _, h1, h2, h3, h4, h5⟩ := h
    exact ⟨by rw [h1], by rw [h3], by rw [h2], h4, h5⟩

variable {M : ℕ} {rl : List EncRule} {start : ℕ}

def hdN : List EncSym → ℕ
  | Sum.inr X :: _ => X
  | _ => 0

def leafPi (α : List EncSym) (q : St) : List (ℕ × St) :=
  match α with
  | Sum.inl a :: _ => [(a, q)]
  | _ => []

def dsT : Tr (NT d M rl start) d → List ℕ
  | .leaf _ _ => []
  | .un A t => rl.idxOf (hdN A.1.2.1, t.root.1.2.1) :: dsT t
  | .bin _ l r => dsT l ++ dsT r

def piT : Tr (NT d M rl start) d → List (ℕ × St)
  | .leaf A _ => leafPi A.1.2.1 A.1.2.2
  | .un _ t => piT t
  | .bin _ l r => piT l ++ piT r

lemma tree_run {t : Tr (NT d M rl start) d} (h : wf (sys w d M rl start) t) :
    D rl (dsT t) t.root.1.2.1 ((piT t).map Prod.fst) ∧
      Pth w d t.root.1.1 (piT t) t.root.1.2.2 (yv t) := by
  induction t with
  | leaf A c =>
    simp only [Tr.root, dsT, piT, yv]
    rcases h with ⟨h1, h2, h3⟩ | ⟨a, h1, h2⟩
    · rw [h1, h2, h3]; exact ⟨.nil, .nil _⟩
    · rw [h1]
      refine ⟨.tm a _ _ _ .nil, ?_⟩
      have := Pth.cons _ _ _ _ _ _ _ h2 (.nil _)
      rwa [add_zero] at this
  | un A t ih =>
    obtain ⟨⟨h1, h2, X, h3, h4⟩, h5⟩ := h
    obtain ⟨g1, g2⟩ := ih h5
    simp only [root_un, dsT, piT, yv]
    rw [h1, h2] at g2
    refine ⟨?_, g2⟩
    rw [h3]
    have hl : rl.idxOf (X, t.root.1.2.1) < rl.length := List.idxOf_lt_length_of_mem h4
    have he : rl[rl.idxOf (X, t.root.1.2.1)] = (X, t.root.1.2.1) := List.getElem_idxOf hl
    have := D.nt (rules := rl) _ hl (dsT t) [] ((piT t).map Prod.fst) (by
      rw [he, List.append_nil]; exact g1)
    rw [he] at this
    exact this
  | bin A l r hl hr =>
    obtain ⟨⟨s, β, _, h1, h2, h3, h4, h5, h6, _, _⟩, h7, h8⟩ := h
    obtain ⟨a1, a2⟩ := hl h7
    obtain ⟨b1, b2⟩ := hr h8
    simp only [root_bin, dsT, piT, yv]
    rw [h2] at a1
    rw [h3] at b1
    rw [h4, h6] at a2
    rw [h5] at b2
    refine ⟨?_, a2.app b2⟩
    rw [h1, List.map_append]
    exact D_app a1 b1

lemma nt_ext {A B : NT d M rl start} (h1 : A.1.1 = B.1.1) (h2 : A.1.2.1 = B.1.2.1)
    (h3 : A.1.2.2 = B.1.2.2) : A = B := Subtype.ext (Prod.ext h1 (Prod.ext h2 h3))

lemma tree_uniq {t : Tr (NT d M rl start) d} : ∀ {t' : Tr (NT d M rl start) d},
    wf (sys w d M rl start) t → wf (sys w d M rl start) t' →
    t.root.1.1 = t'.root.1.1 → t.root.1.2.1 = t'.root.1.2.1 → ∀ {r r' s s'},
    dsT t ++ r = dsT t' ++ r' → piT t ++ s = piT t' ++ s' → t = t' ∧ r = r' ∧ s = s' := by
  induction t with
  | leaf A c =>
    intro t' h h' e1 e2 r r' s s' h1 h2
    cases t' with
    | leaf A' c' =>
      simp only [Tr.root] at e1 e2
      simp only [dsT, piT, List.nil_append] at h1 h2
      rcases h with ⟨g1, g2, g3⟩ | ⟨a, g1, g2⟩ <;> rcases h' with ⟨k1, k2, k3⟩ | ⟨a', k1, k2⟩
      · rw [g1, k1] at h2
        have : A = A' := nt_ext e1 e2 (by rw [g2, k2, e1])
        subst this
        rw [g3, k3]
        exact ⟨rfl, h1, h2⟩
      · rw [g1, k1] at e2; simp at e2
      · rw [g1, k1] at e2; simp at e2
      · rw [g1, k1] at e2 h2
        simp only [leafPi, List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq] at h2
        obtain ⟨⟨rfl, h3⟩, h4⟩ := h2
        have : A = A' := nt_ext e1 (by rw [g1, k1]) h3
        subst this
        have hc : c = c' := by
          rcases g2 with ⟨m1, _, _, m2⟩ | ⟨m1, _, _, _, _, m2⟩ <;>
          rcases k2 with ⟨n1, _, _, n2⟩ | ⟨n1, _, _, _, _, n2⟩
          · rw [m2, n2]
          · omega
          · omega
          · rw [m2, n2]
        rw [hc]
        exact ⟨rfl, h1, h4⟩
    | un A' t' =>
      obtain ⟨⟨_, _, X, k1, _⟩, _⟩ := h'
      simp only [Tr.root] at e2
      rcases h with ⟨g1, _⟩ | ⟨a, g1, _⟩ <;> (rw [g1, k1] at e2; simp at e2)
    | bin A' l' r' =>
      obtain ⟨⟨s, β, k0, k1, _⟩, _⟩ := h'
      simp only [Tr.root] at e2
      rcases h with ⟨g1, _⟩ | ⟨a, g1, _⟩
      · rw [g1, k1] at e2; simp at e2
      · rw [g1, k1] at e2
        simp only [List.cons.injEq] at e2
        exact (k0 e2.2.symm).elim
  | un A t ih =>
    intro t' h h' e1 e2 r r' s s' h1 h2
    obtain ⟨⟨g1, g2, X, g3, g4⟩, g5⟩ := h
    cases t' with
    | leaf A' c' =>
      simp only [Tr.root] at e2
      rcases h' with ⟨k1, _⟩ | ⟨a, k1, _⟩ <;> (rw [g3, k1] at e2; simp at e2)
    | un A' t' =>
      obtain ⟨⟨k1, k2, X', k3, k4⟩, k5⟩ := h'
      simp only [root_un] at e1 e2
      simp only [dsT, piT, List.cons_append, List.cons.injEq] at h1 h2
      rw [g3, k3] at e2
      simp only [List.cons.injEq, Sum.inr.injEq, and_true] at e2
      subst e2
      rw [g3, k3] at h1
      have h3 : ((X, t.root.1.2.1) : EncRule) = (X, t'.root.1.2.1) := (List.idxOf_inj g4).1 h1.1
      obtain ⟨rfl, h5, h6⟩ := ih g5 k5 (by rw [g1, k1, e1]) (congrArg Prod.snd h3) h1.2 h2
      have : A = A' := nt_ext e1 (by rw [g3, k3]) (by rw [← g2, ← k2])
      subst this
      exact ⟨rfl, h5, h6⟩
    | bin A' l' r' =>
      obtain ⟨⟨s, β, k0, k1, _⟩, _⟩ := h'
      simp only [Tr.root] at e2
      rw [g3, k1] at e2
      simp only [List.cons.injEq] at e2
      exact (k0 e2.2.symm).elim
  | bin A l r0 hl hr =>
    intro t' h h' e1 e2 r r' s s' h1 h2
    obtain ⟨⟨x, β, g0, g1, g2, g3, g4, g5, g6, _⟩, g7, g8⟩ := h
    cases t' with
    | leaf A' c' =>
      simp only [Tr.root] at e2
      rcases h' with ⟨k1, _⟩ | ⟨a, k1, _⟩
      · rw [g1, k1] at e2; simp at e2
      · rw [g1, k1] at e2
        simp only [List.cons.injEq] at e2
        exact (g0 e2.2).elim
    | un A' t' =>
      obtain ⟨⟨_, _, X', k3, _⟩, _⟩ := h'
      simp only [Tr.root] at e2
      rw [g1, k3] at e2
      simp only [List.cons.injEq] at e2
      exact (g0 e2.2).elim
    | bin A' l' r1 =>
      obtain ⟨⟨x', β', k0, k1, k2, k3, k4, k5, k6, _⟩, k7, k8⟩ := h'
      simp only [root_bin] at e1 e2
      have e2' := e2
      rw [g1, k1] at e2'
      simp only [List.cons.injEq] at e2'
      obtain ⟨rfl, rfl⟩ := e2'
      simp only [dsT, piT, List.append_assoc] at h1 h2
      obtain ⟨rfl, h3, h4⟩ := hl g7 k7 (by rw [g4, k4, e1]) (by rw [g2, k2]) h1 h2
      obtain ⟨rfl, h5, h6⟩ := hr g8 k8 (by rw [← g6, ← k6]) (by rw [g3, k3]) h3 h4
      have : A = A' := nt_ext e1 e2 (by rw [← g5, ← k5])
      subst this
      exact ⟨rfl, h5, h6⟩

lemma tree_ex (hM : ∀ i ≤ d, (w i).length ≤ M) {K : ℕ} (hK : ∀ x ∈ rl, x.2.length ≤ K) :
    ∀ n ds α u, ds.length * K + α.length < n → D rl ds α u → ∀ p q π c, Pth w d p π q c →
      π.map Prod.fst = u → Bd d M p → Bd d M q → α ∈ sf rl start →
      ∃ t : Tr (NT d M rl start) d, wf (sys w d M rl start) t ∧ t.root.1 = (p, α, q) ∧ yv t = c := by
  intro n
  induction n with
  | zero => intro ds α u h; omega
  | succ n ih =>
    intro ds α u hn hD p q π c hP hu hp hq hα
    rcases α with _ | ⟨s, β⟩
    · cases hD
      have : π = [] := by simpa using hu
      subst this
      obtain ⟨rfl, rfl⟩ := hP.nil_inv
      exact ⟨.leaf ⟨(q, [], q), hp, hα, hq⟩ 0, Or.inl ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
    · by_cases hβ : β = []
      · subst hβ
        rcases s with a | X
        · cases hD with
          | tm _ _ _ u' h' =>
            cases h'
            cases hP with
            | nil => simp at hu
            | cons _ a' r c1 π' _ c2 h1 h2 =>
              simp only [List.map_cons, List.cons.injEq] at hu
              obtain ⟨rfl, hu⟩ := hu
              have : π' = [] := by simpa using hu
              subst this
              obtain ⟨rfl, rfl⟩ := h2.nil_inv
              exact ⟨.leaf ⟨(p, [Sum.inl a'], q), hp, hα, hq⟩ (c1 + 0),
                Or.inr ⟨a', rfl, by rw [add_zero]; exact h1⟩, rfl, rfl⟩
        · generalize hγ : ([Sum.inr X] : List EncSym) = γ at hD
          cases hD with
          | nil => simp at hγ
          | tm => simp at hγ
          | nt r hr ds' α' _ h' =>
            simp only [List.cons.injEq, Sum.inr.injEq] at hγ
            obtain ⟨h1, rfl⟩ := hγ
            rw [List.append_nil] at h'
            have hmem : rl[r] ∈ rl := List.getElem_mem hr
            have h2 := hK _ hmem
            obtain ⟨t, h3, h4, h5⟩ := ih ds' (rl[r]).2 u (by
              simp only [List.length_cons, Nat.succ_mul, List.length_nil] at hn
              omega) h' p q π c hP hu hp hq
              ⟨(rl[r]).2, List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, hmem, rfl⟩), List.Sublist.refl _⟩
            have hα' : ([Sum.inr (rl[r]).1] : List EncSym) ∈ sf rl start := by
              first
              | exact hα
              | (rw [← h1]; exact hα)
            refine ⟨.un ⟨(p, [Sum.inr (rl[r]).1], q), hp, hα', hq⟩ t,
              ⟨⟨?_, ?_, (rl[r]).1, rfl, ?_⟩, h3⟩, ?_, h5⟩
            rotate_left 3
            · first
              | rfl
              | (rw [← h1]; rfl)
              | (rw [h1]; rfl)
            · rw [h4]
            · rw [h4]
            · rw [h4]; exact hmem
      · obtain ⟨ds1, ds2, u1, u2, a, b, rfl, rfl⟩ := D_split hD [s] β rfl
        obtain ⟨π1, π2, rfl, h1, h2⟩ := List.map_eq_append_iff.1 hu
        obtain ⟨r, c1, c2, h3, h4, rfl⟩ := hP.split
        have hr : Bd d M r := h3.bd hM hp
        have hβl : 0 < β.length := List.length_pos_iff.2 hβ
        have hn' : (ds1.length + ds2.length) * K + (β.length + 1) < n + 1 := by
          simpa using hn
        rw [add_mul] at hn'
        have hs : ([s] : List EncSym) ∈ sf rl start := sf_sub hα (by simp)
        have hb : β ∈ sf rl start := sf_sub hα (List.sublist_cons_self _ _)
        obtain ⟨t1, k1, k2, k3⟩ := ih ds1 [s] u1 (by simp only [List.length_singleton]; omega)
          a p r π1 c1 h3 h1 hp hr hs
        obtain ⟨t2, m1, m2, m3⟩ := ih ds2 β u2 (by omega) b r q π2 c2 h4 h2 hr hq hb
        refine ⟨.bin ⟨(p, s :: β, q), hp, hα, hq⟩ t1 t2, ⟨⟨s, β, hβ, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
          k1, m1⟩, rfl, by simp only [yv, k3, m3]⟩
        · rw [k2]
        · rw [m2]
        · rw [k2]
        · rw [m2]
        · rw [k2, m2]
        · rw [k2]; exact h3.mono
        · rw [m2]; exact h4.mono

end cfg

open Tr OMA.R_bounded_cfl_inherent_ambiguity_decidable_R1 in
theorem forward {d : ℕ} (L : Set (List ℕ)) (ws : List (List ℕ)) (hd : ws.length = d)
    (hH : ∃ H, ValidCFG H ∧ IsUnambiguous H ∧ language H = L) :
    PartP {x : Fin d → ℕ | pw ws (List.ofFn x) ∈ L} LinP := by
  classical
  obtain ⟨H, _, hU, rfl⟩ := hH
  let w : ℕ → List ℕ := fun j => ws.getD j []
  let rl := H.rules
  let st := H.start
  have hw : ∀ x : Fin d → ℕ, pw ws (List.ofFn x) = seg w (ext0 x) 0 (d+1) := words_seg ws hd
  obtain ⟨M, hM⟩ : ∃ M, ∀ i ≤ d, (w i).length ≤ M :=
    ⟨∑ i ∈ Finset.range (d+1), (w i).length, fun i hi =>
      Finset.single_le_sum (f := fun i => (w i).length) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (by omega))⟩
  obtain ⟨K, hK⟩ : ∃ K, ∀ x ∈ rl, x.2.length ≤ K :=
    ⟨(rl.map (fun x => x.2.length)).sum, fun x hx =>
      List.le_sum_of_mem (List.mem_map.2 ⟨x, hx, rfl⟩)⟩
  let s0 : St := (0, (w 0).length)
  have b0 : Bd d M s0 := ⟨Nat.zero_le _, hM 0 (Nat.zero_le _)⟩
  let SS := sys w d M rl st
  let S' : Set (Fin d → ℕ) := {x | (∀ a : Fin d, w a = [] → x a = 0) ∧ pw ws (List.ofFn x) ∈ language H}
  let Rt : Set (NT d M rl st) := {A | A.1.1 = s0 ∧ A.1.2.1 = [Sum.inr st] ∧ Fnl w A.1.2.2}
  have run : ∀ A ∈ Rt, ∀ t, wf SS t → t.root = A →
      Pth w d s0 (piT t) A.1.2.2 (yv t) ∧ (piT t).map Prod.fst = pw ws (List.ofFn (yv t)) ∧
      dsT t ∈ leftmostDerivs H (pw ws (List.ofFn (yv t))) := by
    rintro A ⟨h1, h2, h3⟩ t h4 rfl
    obtain ⟨g1, g2⟩ := tree_run h4
    rw [h1] at g2
    have h5 := g2.letters h3
    simp only [s0, List.drop_length, List.nil_append] at h5
    rw [← hw] at h5
    rw [h2, h5] at g1
    exact ⟨g2, h5, mem_derivs.2 g1⟩
  have p1 : PartP S' (StrP 0 d) := by
    refine refinePieces _ (A := VV SS '' Rt) ((Set.toFinite _).image _) ?_ ?_ ?_
    · intro x
      constructor
      · rintro ⟨h1, ds, h2⟩
        obtain ⟨π, q, fq, hπ⟩ := Pth.exist (w := w) _ x rfl 0 (fun a ha =>
          ⟨Nat.zero_le _, fun h => ha (h1 a h)⟩)
        have h3 := hπ.letters fq
        simp only [List.drop_length, List.nil_append] at h3
        rw [← hw] at h3
        have hq := hπ.bd hM b0
        have hs : ([Sum.inr st] : List EncSym) ∈ sf rl st :=
          ⟨_, List.mem_cons_self, List.Sublist.refl _⟩
        obtain ⟨t, h4, h5, h6⟩ := tree_ex hM hK _ ds _ _ (Nat.lt_succ_self _) (mem_derivs.1 h2)
          s0 q π x hπ h3 b0 hq hs
        exact ⟨_, ⟨⟨(s0, [Sum.inr st], q), b0, hs, hq⟩, ⟨rfl, rfl, fq⟩, rfl⟩,
          t, h4, Subtype.ext h5, h6⟩
      · rintro ⟨_, ⟨A, hA, rfl⟩, t, h1, h2, rfl⟩
        obtain ⟨g1, _, g3⟩ := run A hA t h1 h2
        refine ⟨fun a ha => ?_, _, g3⟩
        by_contra hc
        exact (g1.sup a hc).2 ha
    · rintro _ ⟨A, hA, rfl⟩ _ ⟨A', hA', rfl⟩ x ⟨t, h1, h2, h3⟩ ⟨t', h1', h2', h3'⟩
      have g := (run A hA t h1 h2).1
      have g' := (run A' hA' t' h1' h2').1
      rw [h3] at g
      rw [h3'] at g'
      have := (g.det g' hA.2.2 hA'.2.2).2
      rw [nt_ext (hA.1.trans hA'.1.symm) (hA.2.1.trans hA'.2.1.symm) this]
    · rintro _ ⟨A, hA, rfl⟩
      have h := main_sys SS _ A rfl (by
        intro t t' h1 h1' h2 h2' h3
        have g := run A hA t h1 h2
        have g' := run A hA t' h1' h2'
        rw [← h3] at g'
        have e1 := (g.1.det g'.1 hA.2.2 hA.2.2).1
        have e2 : dsT t = dsT t' :=
          (Set.ncard_le_one (hU _).1).1 (hU _).2 _ g.2.2 _ g'.2.2
        exact (tree_uniq h1 h1' (by rw [h2, h2']) (by rw [h2, h2']) (r := []) (r' := [])
          (s := []) (s' := []) (by rw [e2]) (by rw [e1])).1)
      refine part_mono h ?_
      rintro U _ ⟨k, P, b, h1, h2, h3⟩
      refine ⟨k, P, b, h1, fun i a ha => ⟨Nat.zero_le _, a.2.le⟩, h3⟩
  -- free coordinates of the empty blocks
  obtain ⟨l, E, iE, sE, oE⟩ := extE {a : Fin d | w a = []}
  let E0 : Set (Fin d → ℕ) := {x | ∃ u, x = 0 + E u}
  have mE : ∀ x, x ∈ E0 ↔ ∀ a : Fin d, w a ≠ [] → x a = 0 := by
    intro x
    constructor
    · rintro ⟨u, rfl⟩ a ha
      rw [zero_add]
      exact (sE (E u)).1 ⟨u, rfl⟩ a ha
    · intro h
      obtain ⟨u, hu⟩ := (sE x).2 (fun a ha => h a ha)
      exact ⟨u, by rw [zero_add]; exact hu.symm⟩
  have p2 : PartP E0 (fun U => U = E0) := by
    refine ⟨{E0}, Set.finite_singleton _, fun x => by simp, ?_, fun U h => h⟩
    intro U hU V hV _ _ _
    rw [Set.mem_singleton_iff.1 hU, Set.mem_singleton_iff.1 hV]
  have si : SumInj S' E0 := by
    intro x hx y hy x' hx' y' hy' h
    rw [mE] at hy hy'
    have : ∀ a, x a = x' a ∧ y a = y' a := by
      intro a
      have h1 := congrFun h a
      simp only [Pi.add_apply] at h1
      by_cases ha : w a = []
      · have := hx.1 a ha
        have := hx'.1 a ha
        omega
      · have := hy a ha
        have := hy' a ha
        omega
    exact ⟨funext fun a => (this a).1, funext fun a => (this a).2⟩
  have eS : {x : Fin d → ℕ | pw ws (List.ofFn x) ∈ language H} = Sm S' E0 := by
    have skip : ∀ x y : Fin d → ℕ, (∀ a : Fin d, w a = [] ∨ x a = y a) →
        pw ws (List.ofFn x) = pw ws (List.ofFn y) := by
      intro x y h
      rw [hw, hw]
      apply seg_skip
      intro j
      by_cases hj : j < d
      · simpa [ext0, hj] using h ⟨j, hj⟩
      · simp [ext0, hj]
    ext x
    constructor
    · intro hx
      refine ⟨fun a => if w a = [] then 0 else x a, ⟨fun a ha => by simp [ha], ?_⟩,
        fun a => if w a = [] then x a else 0, (mE _).2 fun a ha => by simp [ha], ?_⟩
      · rw [skip _ x (fun a => by by_cases ha : w a = [] <;> simp [ha])]
        exact hx
      · funext a
        by_cases ha : w a = [] <;> simp [ha]
    · rintro ⟨y, hy, z, hz, rfl⟩
      change pw ws _ ∈ language H
      rw [skip _ y (fun a => by
        by_cases ha : w a = []
        · exact Or.inl ha
        · right; simp [(mE z).1 hz a ha])]
      exact hy.2
  rw [eS]
  refine part_sum p1 p2 si ?_
  intro U V hU' hV sU hVE
  subst hVE
  obtain ⟨k, P, b, ⟨iP, tP, nP⟩, sP, rfl⟩ := sU
  have one : ∀ i a a', E (Pi.single i 1) a ≠ 0 → E (Pi.single i 1) a' ≠ 0 → a = a' := by
    intro i a a' h h'
    obtain ⟨j, hj⟩ := oE i
    rw [hj] at h h'
    have h1 : a = j := by by_contra hc; simp [hc] at h
    have h2 : a' = j := by by_contra hc; simp [hc] at h'
    rw [h1, h2]
  have q := good_sum (P := P) (Q := E) (b := b) (c := 0) (lo := 0) (hi := d) tP
    (by
      intro i a b c hab hbc
      by_contra hcon
      push Not at hcon
      exact hab.ne (one i a b hcon.1 hcon.2.1)) nP
    (by
      intro i j a b c e hab hbc hce
      by_contra hcon
      push Not at hcon
      exact (hab.trans hbc).ne (one i a c hcon.1 hcon.2.2.1))
    (by
      intro i j a b c e hab hbc hce
      by_contra hcon
      push Not at hcon
      exact (hbc.trans hce).ne (one j b e hcon.2.1 hcon.2.2.2))
    (by
      intro i j a b c e hab hbc hce
      by_contra hcon
      push Not at hcon
      exact (hab.trans hbc).ne (one i a c hcon.1 hcon.2.2.1))
    iP iE (fun x hx y hy x' hx' y' hy' => si x (hU' hx) y hy x' (hU' hx') y' hy') sP
    (fun i a _ => ⟨Nat.zero_le _, a.2.le⟩)
  obtain ⟨k', P', b', h1, _, h3⟩ := q
  exact ⟨k', P', b', h1, h3⟩

end OMA.P_bounded_cfl_inherent_ambiguity_decidable_R1_H1

open OMA.P_bounded_cfl_inherent_ambiguity_decidable_R1_H1 in
theorem OMA.solution : OMA.R_bounded_cfl_inherent_ambiguity_decidable_R1.H1 := by
  intro G d ws hG hd X words S Good Part cover
  constructor
  · intro h
    exact forward _ ws hd h
  · intro h
    exact backward _ ws hd cover h
