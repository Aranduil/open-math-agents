import OMAStatements.S_mo_272271
import Mathlib

/-! As in the previous proof, a region is `{p | n·p ∈ I ∧ m·p ∈ J}` for two unit normals, and its corners are the pairs of endpoints of `I` and `J`.
New: `F` packs the inverse of `p ↦ (n·p, m·p)`, checked once for the hexagonal normals. An interval has only three types (`T`: segment, ray, line),
with a sign for the direction, so choosing the sign `s = -2 g` or `s = -2 g t` puts the 60° corners first without a second case. Boundedness is by
compactness, and `cl` treats the nine pairs of types once, using the swap of `n` and `m`. -/

open OMA.S_mo_272271 renaming hexNormal → ν, hexDir → μ
open OMA.S_mo_272271 Set Filter Topology

noncomputable def P (n m : Pt) (g x y : ℝ) : Pt := (4 / 3 * ((x - g * y) * n.1 + (y - g * x) * m.1), 4 / 3 * ((x - g * y) * n.2 + (y - g * x) * m.2))

structure F (n m : Pt) (g : ℝ) : Prop where
  p x y : dot n (P n m g x y) = x
  q x y : dot m (P n m g x y) = y
  e p : p = P n m g (dot n p) (dot m p)
  a : dot n n = 1
  b : dot m m = 1
  c : g = 1 / 2 ∨ g = -1 / 2

def E (I : Set ℝ) (s a : ℝ) := (s = 1 ∨ s = -1) ∧ (∀ x ∈ I, s * a ≤ s * x) ∧ ∃ δ > 0, ∀ r, 0 ≤ r → r ≤ δ → a + s * r ∈ I

def H (s a : ℝ) := {x | s * a ≤ s * x}

def T (I : Set ℝ) := (∃ a b, a < b ∧ I = Icc a b) ∨ (∃ s a : ℝ, (s = 1 ∨ s = -1) ∧ I = (H s a)) ∨ I = univ

def M (I : Set ℝ) (x : ℝ) := x ∈ I ∧ ∀ δ, x - δ ∈ I → x + δ ∈ I → δ = 0

def Q (L U : Set ℝ) := {z : ℝ | (∀ a ∈ L, a ≤ z) ∧ ∀ b ∈ U, z ≤ b}

def R (n m : Pt) (I J : Set ℝ) := {p | dot n p ∈ I ∧ dot m p ∈ J}

variable {n m : Pt} {g : ℝ} {I J : Set ℝ}

theorem Pd (h : F n m g) x y z w : dot (P n m g x y) (P n m g z w) = 4 / 3 * (x * z + y * w - g * (x * w + y * z)) := by
  have := h.p z w
  have := h.q z w
  simp only [dot] at *
  grind [P]

theorem Da (n p v : Pt) (r : ℝ) : dot n (p.1 + r * v.1, p.2 + r * v.2) = dot n p + r * dot n v := by
  simp [dot]
  ring

theorem fr {n q : Pt} {s : ℝ} {K : Set Pt} (a : dot n n = 1) (b : s = 1 ∨ s = -1) (h : q ∈ K) (i : ∀ p ∈ K, s * dot n q ≤ s * dot n p) : q ∈ frontier K := by
  refine ⟨subset_closure h, fun j ↦ ?_⟩
  have c : Continuous fun r : ℝ ↦ ((q.1 + r * n.1, q.2 + r * n.2) : Pt) := by fun_prop
  have c := (c.tendsto' 0 q (by simp)).eventually (mem_interior_iff_mem_nhds.1 j)
  have ⟨r, _, l⟩ := c.exists_gt
  have ⟨r', _, l'⟩ := c.exists_lt
  have := i _ l
  have := i _ l'
  rw [Da, a] at *
  obtain rfl | rfl := b <;> linarith

theorem co (h : F n m g) {s t a b : ℝ} (u : E I s a) (v : E J t b) : ∀ {q}, q = -(s * t * g) → IsCornerWith (R n m I J) (P n m g a b) q := by
  rintro _ rfl
  obtain ⟨S, u, δ, δ0, i⟩ := u
  obtain ⟨T, v, ε, ε0, j⟩ := v
  obtain ⟨k, k0, k1, k2⟩ : ∃ k : ℝ, 0 < k ∧ k ≤ 1 ∧ k ^ 2 = 3 / 4 := ⟨√(3 / 4), by positivity, Real.sqrt_le_one.2 (by norm_num), Real.sq_sqrt (by norm_num)⟩
  have G := h.c
  have x : a ∈ I := by simpa using i 0 le_rfl δ0.le
  have y : b ∈ J := by simpa using j 0 le_rfl ε0.le
  have X y (z : y ∈ J) := fr h.a S (K := R n m I J) (q := P n m g a y) ⟨by rwa [h.p], by rwa [h.q]⟩ fun p z ↦ by rw [h.p]; exact u _ z.1
  have Y x (z : x ∈ I) := fr h.b T (K := R n m I J) (q := P n m g x b) ⟨by rwa [h.p], by rwa [h.q]⟩ fun p z ↦ by rw [h.q]; exact v _ z.2
  refine ⟨⟨by rwa [h.p], by rwa [h.q]⟩, fun w x y ↦ ?_, P n m g 0 (t * k), P n m g (s * k) 0,
    by rw [Pd h]; grind, by rw [Pd h]; grind, fun q ↦ ?_, fun q ↦ ?_, by rw [Pd h]; grind, min δ ε, lt_min δ0 ε0, fun r r0 r1 ↦ ⟨?_, ?_⟩⟩
  · have : dot n w = 0 := by obtain rfl | rfl := S <;> grind [u _ x.1, u _ y.1, h.p a b, dot]
    have : dot m w = 0 := by obtain rfl | rfl := T <;> grind [v _ x.2, v _ y.2, h.q a b, dot]
    rw [h.e w]
    simp [P, *]
  · grind [h.p 0 (t * k), h.p (s * k) 0, dot]
  · grind [h.p 0 (t * k), h.p (s * k) 0, dot]
  · convert X _ (j (k * r) (by positivity) (by have := min_le_right δ ε; nlinarith)) using 1
    ext <;> simp [P] <;> ring
  · convert Y _ (i (k * r) (by positivity) (by have := min_le_left δ ε; nlinarith)) using 1
    ext <;> simp [P] <;> ring

theorem nc (h : F n m g) {p} (u : IsCorner (R n m I J) p) : M I (dot n p) ∧ M J (dot m p) := by
  obtain ⟨_, u, v, _⟩ := u
  have A (w x y : Pt) : dot w (x.1 + y.1, x.2 + y.2) = dot w x + dot w y := by simp [dot]; ring
  have B (w x y : Pt) : dot w (x.1 - y.1, x.2 - y.2) = dot w x - dot w y := by simp [dot]; ring
  have W x y (a : dot n p + x ∈ I ∧ dot m p + y ∈ J) (b : dot n p - x ∈ I ∧ dot m p - y ∈ J) : x = 0 ∧ y = 0 := by
    have := v (P n m g x y) (by simpa [R, A, h.p, h.q]) (by simpa [R, B, h.p, h.q])
    exact ⟨by simpa [this, dot] using (h.p x y).symm, by simpa [this, dot] using (h.q x y).symm⟩
  exact ⟨⟨u.1, fun δ i j ↦ (W δ 0 ⟨j, by simpa using u.2⟩ ⟨i, by simpa using u.2⟩).1⟩, u.2, fun δ i j ↦ (W 0 δ ⟨by simpa using u.1, j⟩ ⟨by simpa using u.1, i⟩).2⟩

theorem Hm {t c r : ℝ} (T : t = 1 ∨ t = -1) (i : 0 ≤ r) : c + t * r ∈ H t c := by
  show t * c ≤ t * (c + t * r)
  obtain rfl | rfl := T <;> linarith

theorem un (h : F n m g) {x c t : ℝ} (i : x ∈ I) (T : t = 1 ∨ t = -1) (j : H t c ⊆ J) : ¬IsBoundedPt (R n m I J) := by
  rintro ⟨M, k⟩
  have ⟨B, u⟩ := ((isCompact_Icc (a := (-M, -M)) (b := (M, M))).image (show Continuous (dot m) by unfold dot; fun_prop)).isBounded.exists_norm_le
  have a := k (P n m g x (c + t * (|c| + |B| + 1))) ⟨by simpa [h.p], by simpa [h.q] using j (Hm T (by positivity))⟩
  have := u _ ⟨_, ⟨⟨(abs_le.1 a.1).1, (abs_le.1 a.2).1⟩, (abs_le.1 a.1).2, (abs_le.1 a.2).2⟩, h.q ..⟩
  rw [Real.norm_eq_abs, abs_le] at this
  obtain rfl | rfl := T <;> linarith [neg_abs_le c, le_abs_self c, le_abs_self B]

theorem bd (h : F n m g) (i : IsCompact I) (j : IsCompact J) : IsBoundedPt (R n m I J) := by
  have ⟨M, k⟩ := ((i.prod j).image (f := fun q ↦ P n m g q.1 q.2) (by unfold P; fun_prop)).isBounded.exists_norm_le
  exact ⟨M, fun p q ↦ have := k p ⟨(_, _), ⟨q.1, q.2⟩, (h.e p).symm⟩; ⟨(norm_fst_le p).trans this, (norm_snd_le p).trans this⟩⟩

theorem ty (L U : Set ℝ) {x y : ℝ} (l : x < y) (i : x ∈ Q L U) (j : y ∈ Q L U) :
    T (Q L U) := by
  have A h z := (csSup_le_iff (a := z) ⟨x, i.1⟩ h).symm
  have B h z := (le_csInf_iff (a := z) ⟨y, j.2⟩ h).symm
  obtain rfl | a := L.eq_empty_or_nonempty <;> obtain rfl | b := U.eq_empty_or_nonempty
  · simp [T, Q]
  · exact .inr (.inl ⟨-1, sInf U, by simp, by ext; simp [Q, H, B b]⟩)
  · exact .inr (.inl ⟨1, sSup L, by simp, by ext; simp [Q, H, A a]⟩)
  · exact .inl ⟨sSup L, sInf U, ((A a x).1 i.1).trans_lt (l.trans_le ((B b y).1 j.2)), by ext; simp [Q, A a, B b]⟩

theorem ic {a b s : ℝ} (l : a < b) (S : s = 1 ∨ s = -1) : ∃ c d, c ≠ d ∧ E (Icc a b) s c ∧ E (Icc a b) (-s) d ∧ ∀ x, M (Icc a b) x → x = c ∨ x = d := by
  have A : E (Icc a b) 1 a := ⟨by simp, by simp +contextual, b - a, by simpa, by grind⟩
  have B : E (Icc a b) (-1) b := ⟨by simp, by simp +contextual, b - a, by simpa, by grind⟩
  have C x (h : M (Icc a b) x) : x = a ∨ x = b := by
    have := h.2 (min (x - a) (b - x))
    grind [h.1]
  obtain rfl | rfl := S
  · exact ⟨a, b, l.ne, A, B, C⟩
  · exact ⟨b, a, l.ne', B, by simpa, fun x h ↦ (C x h).symm⟩

theorem ha {s a : ℝ} (S : s = 1 ∨ s = -1) : E (H s a) s a ∧ ∀ x, M (H s a) x → x = a := by
  refine ⟨⟨S, fun _ h ↦ h, 1, one_pos, fun r i _ ↦ Hm S i⟩, fun x h ↦ sub_eq_zero.1 (h.2 _ (by simp [H]) ?_)⟩
  have := h.1
  simp only [H, mem_setOf_eq] at *
  linarith

theorem Pi (h : F n m g) x y z w : P n m g x y = P n m g z w ↔ x = z ∧ y = w :=
  ⟨fun q ↦ ⟨by rw [← h.p x y, q, h.p], by rw [← h.q x y, q, h.q]⟩, by rintro ⟨rfl, rfl⟩; rfl⟩

theorem hs (h : F n m g) {a b t u : ℝ} (i : a < b) (T : t = 1 ∨ t = -1) : IsHalfStrip (R n m (Icc a b) (H t u)) := by
  have w := h.c
  have ⟨c, d, e, A, B, C⟩ := ic i (s := -2 * g * t) (by grind)
  have ⟨A', C'⟩ := ha (a := u) T
  refine ⟨un h (left_mem_Icc.2 i.le) T subset_rfl, _, _, by grind [Pi], fun p ↦ ⟨fun q ↦ ?_, ?_⟩, co h A A' (by grind), co h B A' (by grind)⟩
  · obtain ⟨i, j⟩ := nc h q
    grind [h.e p, C _ i, C' _ j]
  · rintro (rfl | rfl)
    exacts [⟨_, co h A A' rfl⟩, ⟨_, co h B A' rfl⟩]

theorem fl (h : F n m g) {c j} (e : n = ν j) (a : j ≠ c) (i : T I) : IsStrip c (R n m I univ) ∨ IsHalfPlane c (R n m I univ) ∨ R n m I univ = univ := by
  have N p : ¬IsCorner (R n m I univ) p := fun q ↦ one_ne_zero ((nc h q).2.2 1 trivial trivial)
  have U x (i : x ∈ I) : ¬IsBoundedPt (R n m I univ) := un h (c := 0) i (.inl rfl) (subset_univ _)
  subst e
  obtain ⟨u, v, l, rfl⟩ | ⟨s, u, S, rfl⟩ | rfl := i
  · exact .inl ⟨N, U u (by grind), j, a, u, v, l, by ext; simp [R]⟩
  · exact .inr (.inl ⟨N, U u (le_refl (s * u)), j, a, u, by obtain rfl | rfl := S <;> simp [R, H]⟩)
  · simp [R]

theorem N {j k} (d : j ≠ k) : F (ν j) (ν k) (dot (ν j) (ν k)) := by
  have w := Real.sq_sqrt (x := 3) (by simp)
  constructor <;> intros <;> (try ext) <;> fin_cases j <;> fin_cases k <;> simp [dot, P, ν, μ] at d ⊢ <;> grind

theorem cl {g' c j k} (h : F n m g) (h' : F m n g') (e : n = ν j) (f : m = ν k) (a : j ≠ c) (b : k ≠ c) (x : T I) (y : T J) :
    let K := R n m I J
    IsParallelogram K ∨ IsHalfStrip K ∨ IsSector60 K ∨ IsSector120 K ∨ IsStrip c K ∨ IsHalfPlane c K ∨ K = univ := by
  have W I J : R n m I J = R m n J I := by ext; exact and_comm
  have A := fl h e a x
  have B := fl h' f b y
  rw [← W] at B
  have w := h.c
  intro K
  obtain ⟨_, _, l, rfl⟩ | ⟨s, u, S, rfl⟩ | rfl := x <;> obtain ⟨_, _, l', rfl⟩ | ⟨s', u', S', rfl⟩ | rfl := y
  · have ⟨c, d, e, A, B, C⟩ := ic l (s := -2 * g) (by grind)
    have ⟨c', d', e', A', B', C'⟩ := ic l' (.inl rfl)
    refine .inl ⟨bd h isCompact_Icc isCompact_Icc, _, _, _, _, by grind [Pi], by grind [Pi], by grind [Pi], by grind [Pi], by grind [Pi], by grind [Pi], fun p ↦ ⟨fun q ↦ ?_, ?_⟩,
      co h A A' (by grind), co h B B' (by grind), co h A B' (by grind), co h B A' (by grind)⟩
    · obtain ⟨i, j⟩ := nc h q
      grind [h.e p, C _ i, C' _ j]
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨_, co h A A' rfl⟩, ⟨_, co h B B' rfl⟩, ⟨_, co h A B' rfl⟩, ⟨_, co h B A' rfl⟩]
  · exact .inr (.inl (hs h l S'))
  · grind
  · have := hs (u := u) h' l' S
    rw [← W] at this
    grind
  · have ⟨A, C⟩ := ha (a := u) S
    have ⟨A', C'⟩ := ha (a := u') S'
    have y := un h (I := H s u) (le_refl (s * u)) S' (c := u') subset_rfl
    have z p : IsCorner K p ↔ p = P n m g u u' := ⟨fun q ↦ by
      obtain ⟨i, j⟩ := nc h q
      rw [h.e p, C _ i, C' _ j], by
      rintro rfl
      exact ⟨_, co h A A' rfl⟩⟩
    obtain q | q : 1 / 2 = -(s * s' * g) ∨ -1 / 2 = -(s * s' * g) := by grind
    · exact .inr (.inr (.inl ⟨y, _, z, co h A A' q⟩))
    · exact .inr (.inr (.inr (.inl ⟨y, _, z, co h A A' q⟩)))
  all_goals grind

theorem OMA.solution : type_of% @OMA.S_mo_272271.main := by
  have w := Real.sq_sqrt (x := 3) (by simp)
  constructor
  · intro u v i j h k a b
    have P {u i} c (h : u = μ i ∨ u = (-(μ i).1, -(μ i).2)) : IsParallelDir u c ↔ c = i := by
      constructor
      · rintro ⟨r, rfl⟩
        fin_cases i <;> fin_cases c <;> simp [μ] at h ⊢ <;> grind
      · rintro rfl
        obtain rfl | rfl := h
        exacts [⟨1, by simp⟩, ⟨-1, by simp⟩]
    have e : i ≠ j := by grind
    constructor
    · obtain rfl | rfl := h <;> obtain rfl | rfl := k <;> fin_cases i <;> fin_cases j <;> simp [μ, dot] at * <;> grind
    · simp only [P _ h, P _ k]
      clear * - e
      revert i j
      unfold ExistsUnique
      decide
  · rintro c K ⟨L, U, o⟩ ⟨p, ε, e, q⟩
    rw [o] at q
    obtain ⟨j, k, a, b, d, f⟩ := (by decide : ∀ c : Fin 3, ∃ j k, j ≠ c ∧ k ≠ c ∧ j ≠ k ∧ ∀ i, i ≠ c → i = j ∨ i = k) c
    have t {i} (z : i ≠ c) (n : dot (ν i) (ν i) = 1) : T (Q (L i) (U i)) := by
      have v (x y r : ℝ) (h : x * x + y * y = 1) : |r + ε / 2 * x - r| < ε := by
        have : -1 ≤ x := by nlinarith
        have : x ≤ 1 := by nlinarith
        rw [add_sub_cancel_left, abs_lt]
        constructor <;> nlinarith
      have := q (p.1 + ε / 2 * (ν i).1, p.2 + ε / 2 * (ν i).2) (v _ _ _ n) (v _ _ _ (by rwa [add_comm])) i z
      exact ty _ _ (x := dot (ν i) p) (y := dot (ν i) p + ε / 2) (by linarith) (q p (by simpa) (by simpa) i z) (by simpa [Da, n, Q] using this)
    obtain rfl : K = R (ν j) (ν k) (Q (L j) (U j)) (Q (L k) (U k)) := o ▸ Set.ext fun p ↦ ⟨fun h ↦ ⟨h j a, h k b⟩, fun h i z ↦ (f i z).elim (· ▸ h.1) (· ▸ h.2)⟩
    exact cl (N d) (N d.symm) rfl rfl a b (t a (N d).a) (t b (N d).b)
