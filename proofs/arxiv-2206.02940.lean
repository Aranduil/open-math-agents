import OMAStatements.S_arxiv_2206_02940
import Mathlib

open Finset OMA.S_arxiv_2206_02940
namespace Slow

abbrev V (m : ℕ) := Fin (3*(2*m+1))
def tri {n : ℕ} (a b c : Fin n) : Finset (Fin n) := {a,b,c}
def tet {n : ℕ} (a b c d : Fin n) : Finset (Fin n) := {a,b,c,d}
def face {n : ℕ} (a b c d : Fin n) (i : Fin 4) : Finset (Fin n) :=
    ![tri a b c, tri a b d, tri a c d, tri b c d] i

lemma tri_card {n : ℕ} {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    (tri a b c).card = 3 := by simp [tri, hab.ne, hbc.ne, (hab.trans hbc).ne]

lemma tet_card {n : ℕ} {a b c d : Fin n} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    (tet a b c d).card = 4 := by
  simp [tet, hab.ne, hbc.ne, hcd.ne, (hab.trans hbc).ne, (hbc.trans hcd).ne,
    (hab.trans (hbc.trans hcd)).ne]

lemma tet_repr {n : ℕ} (s : Finset (Fin n)) (hs : s.card = 4) :
    ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ s = tet a b c d := by
  let f := s.orderEmbOfFin hs
  refine ⟨f 0,f 1,f 2,f 3, f.strictMono (by decide), f.strictMono (by decide),
    f.strictMono (by decide), ?_⟩
  ext x
  change x ∈ (↑s : Set (Fin n)) ↔ _
  rw [← range_orderEmbOfFin s hs]
  change (∃ i, f i = x) ↔ _
  simp [Fin.exists_fin_succ, tet, eq_comm]

lemma tet_faces {n : ℕ} {a b c d : Fin n} (hab : a < b) (hbc : b < c) (hcd : c < d)
    {e : Finset (Fin n)} (he : e ⊆ tet a b c d) (hc : e.card = 3) :
    ∃ i, e = face a b c d i := by
  have ht := tet_card hab hbc hcd
  have hss : e ⊂ tet a b c d := Finset.ssubset_iff_subset_ne.mpr ⟨he, by intro h; rw [h, ht] at hc; omega⟩
  obtain ⟨x,hx,hxe⟩ := Finset.exists_of_ssubset hss
  have heq : e = (tet a b c d).erase x := by
    apply eq_of_subset_of_card_le
    · intro y hy
      exact mem_erase.mpr ⟨fun h => hxe (h ▸ hy), he hy⟩
    · rw [card_erase_of_mem hx, ht, hc]
  simp only [tet, mem_insert, mem_singleton] at hx
  simp only [Fin.lt_def] at hab hbc hcd
  rw [heq]
  rcases hx with rfl|rfl|rfl|rfl <;>
    first
    | refine ⟨3,?_⟩; ext y; simp [face, tri, tet, Fin.ext_iff]; omega
    | refine ⟨2,?_⟩; ext y; simp [face, tri, tet, Fin.ext_iff]; omega
    | refine ⟨1,?_⟩; ext y; simp [face, tri, tet, Fin.ext_iff]; omega
    | refine ⟨0,?_⟩; ext y; simp [face, tri, tet, Fin.ext_iff]; omega

lemma tri_unique {n : ℕ} {a b c x y z : Fin n} (hab : a < b) (hbc : b < c)
    (hxy : x < y) (hyz : y < z) (h : tri a b c = tri x y z) : a = x ∧ b = y ∧ c = z := by
  have hmem (u : Fin n) : u = a ∨ u = b ∨ u = c ↔ u = x ∨ u = y ∨ u = z := by
    simpa [tri] using (show u ∈ tri a b c ↔ u ∈ tri x y z by rw [h])
  have ha := (hmem a).mp (Or.inl rfl)
  have hb := (hmem b).mp (Or.inr (Or.inl rfl))
  have hc := (hmem c).mp (Or.inr (Or.inr rfl))
  simp only [Fin.lt_def] at hab hbc hxy hyz
  simp only [Fin.ext_iff] at ha hb hc ⊢
  omega

lemma face_card {n : ℕ} {a b c d : Fin n} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (i : Fin 4) : (face a b c d i).card = 3 := by
  fin_cases i <;> exact tri_card (by order) (by order)

lemma face_subset {n : ℕ} (a b c d : Fin n) (i : Fin 4) : face a b c d i ⊆ tet a b c d := by
  fin_cases i <;> simp [face, tri, tet, insert_subset_iff]

lemma face_inj {n : ℕ} {a b c d : Fin n} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    Function.Injective (face a b c d) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals have h' := tri_unique (by order) (by order) (by order) (by order) h
  all_goals simp only [Fin.ext_iff, Fin.lt_def] at *; omega

lemma mem_step {n : ℕ} (H : Finset (Finset (Fin n))) (e : Finset (Fin n)) :
    e ∈ step H ↔ e ∈ H ∨ e.card = 3 ∧ ∃ S, S.card = 4 ∧ e ⊆ S ∧
      ∀ f ⊆ S, f.card = 3 → f ≠ e → f ∈ H := by
  classical
  simp [step]

def next4 (A B C D A' B' C' D' : Prop) : Prop :=
  (B → C → D → A') ∧ (A → C → D → B') ∧ (A → B → D → C') ∧ (A → B → C → D')

lemma use_four {p q : Fin 4 → Prop} (h : next4 (p 0) (p 1) (p 2) (p 3) (q 0) (q 1) (q 2) (q 3))
    (i : Fin 4) (hi : ∀ j, j ≠ i → p j) : q i := by
  fin_cases i
  · exact h.1 (hi 1 (by decide)) (hi 2 (by decide)) (hi 3 (by decide))
  · exact h.2.1 (hi 0 (by decide)) (hi 2 (by decide)) (hi 3 (by decide))
  · exact h.2.2.1 (hi 0 (by decide)) (hi 1 (by decide)) (hi 3 (by decide))
  · exact h.2.2.2 (hi 0 (by decide)) (hi 1 (by decide)) (hi 2 (by decide))

lemma fixed_four {n : ℕ} {H : Finset (Finset (Fin n))} (hf : step H = H)
    {a b c d : Fin n} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    next4 (tri a b c ∈ H) (tri a b d ∈ H) (tri a c d ∈ H) (tri b c d ∈ H)
      (tri a b c ∈ H) (tri a b d ∈ H) (tri a c d ∈ H) (tri b c d ∈ H) := by
  have fill (i : Fin 4) (hi : ∀ j, j ≠ i → face a b c d j ∈ H) : face a b c d i ∈ H := by
    rw [← hf]
    apply (mem_step _ _).2
    right
    refine ⟨face_card hab hbc hcd i,tet a b c d,tet_card hab hbc hcd,face_subset a b c d i,?_⟩
    intro e he hc hne
    obtain ⟨j,rfl⟩ := tet_faces hab hbc hcd he hc
    exact hi j (fun h => hne (congrArg _ h))
  refine ⟨?_,?_,?_,?_⟩
  · intro h₁ h₂ h₃; apply fill 0
    intro j hj; fin_cases j <;> first | contradiction | exact h₁ | exact h₂ | exact h₃
  · intro h₁ h₂ h₃; apply fill 1
    intro j hj; fin_cases j <;> first | contradiction | exact h₁ | exact h₂ | exact h₃
  · intro h₁ h₂ h₃; apply fill 2
    intro j hj; fin_cases j <;> first | contradiction | exact h₁ | exact h₂ | exact h₃
  · intro h₁ h₂ h₃; apply fill 3
    intro j hj; fin_cases j <;> first | contradiction | exact h₁ | exact h₂ | exact h₃

lemma stat_exists {n : ℕ} (H : Finset (Finset (Fin n))) :
    ∃ t : ℕ, step^[t+1] H = step^[t] H := by
  by_contra! hn
  have h (t : ℕ) : t ≤ (step^[t] H).card := by
    induction t with
    | zero => omega
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      have hs : step^[t] H ⊆ step (step^[t] H) := fun e he => (mem_step _ _).2 (Or.inl he)
      have hne : step (step^[t] H) ≠ step^[t] H := by simpa [Function.iterate_succ_apply'] using hn t
      have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs, Ne.symm hne⟩)
      omega
  have hh := h (Fintype.card (Finset (Fin n)) + 1)
  have := Finset.card_le_univ (step^[Fintype.card (Finset (Fin n)) + 1] H)
  omega

lemma stat_at {n : ℕ} (H : Finset (Finset (Fin n))) :
    step (step^[runTime H] H) = step^[runTime H] H := by
  have h := Nat.sInf_mem (s := {t | step^[t+1] H = step^[t] H}) (stat_exists H)
  change step^[runTime H + 1] H = step^[runTime H] H at h
  simpa [Function.iterate_succ_apply'] using h

-- Even rows traverse the entire inner path. An odd row consists of one turning point.
def bend (l i : ℕ) : ℕ := if (i/2)%2 = 0 then l else 0
def snake (l i j : ℕ) : ℕ := i/2*(l+2) + if i%2 = 1 then l+1 else if (i/2)%2=0 then j else l-j
def len (m : ℕ) : ℕ := m*(m+2)+m
def rk (m a b c : ℕ) : ℕ := snake (len m) c (snake m a b)
def ok (m a b c : ℕ) : Prop := b ≤ m ∧
  if c%2=0 then a%2=0 ∨ b = bend m a else a = 2 * bend m c ∧ b = bend m c

def live (m t a b c : ℕ) : Prop := ok m a b c ∧ rk m a b c ≤ t

def aab (m a a' b : ℕ) : Prop := a'=a+1 ∧ b=bend m a
def aac (a a' c : ℕ) : Prop := a'=a+1 ∧ c%2=0
def abb (m a b b' : ℕ) : Prop := b'=b+1 ∧ b' ≤ m ∧ a%2=0
def bbc (m b b' c : ℕ) : Prop := b'=b+1 ∧ b' ≤ m ∧ c%2=0
def acc (m a c c' : ℕ) : Prop := c'=c+1 ∧ a=2*bend m c
def bcc (m b c c' : ℕ) : Prop := c'=c+1 ∧ b=bend m c

lemma snake_even {l i j j' : ℕ} (hi : i%2=0) (hj : j ≤ j'+1) (hj' : j' ≤ j+1) :
    snake l i j ≤ snake l i j'+1 ∧ snake l i j' ≤ snake l i j+1 := by
  unfold snake
  simp only [hi, Nat.zero_ne_one, if_false]
  split <;> omega

lemma snake_adj (l i : ℕ) :
    snake l (i+1) (bend l i) = snake l i (bend l i)+1 := by
  by_cases hi : i%2 = 0
  · have h : (i+1)/2 = i/2 := by omega
    have h' : (i+1)%2 = 1 := by omega
    simp [snake, bend, hi, h, h']
    split <;> omega
  · have h : (i+1)/2 = i/2+1 := by omega
    have h' : (i+1)%2 = 0 := by omega
    have h'' : i%2 = 1 := by omega
    simp [snake, bend, h, h', h'', Nat.add_mul]
    split <;> rename_i hs <;> have hs' : (i/2)%2 = 0 ∨ (i/2)%2 = 1 := by omega
    all_goals split <;> omega

lemma snake_end (m : ℕ) (hm : m%2=0) : snake m (2*m) m = len m := by
  have h : 2*m/2=m := by omega
  have h' : (2*m)%2=0 := by omega
  simp [snake, len, h, h', hm]

lemma rank_a {m a b c : ℕ} (hb : b = bend m a) (hc : c%2=0) :
    rk m (a+1) b c ≤ rk m a b c+1 ∧ rk m a b c ≤ rk m (a+1) b c+1 := by
  subst b
  have h := snake_adj m a
  unfold rk
  exact snake_even hc (by omega) (by omega)

lemma rank_b {m a b c : ℕ} (ha : a%2=0) (hc : c%2=0) :
    rk m a (b+1) c ≤ rk m a b c+1 ∧ rk m a b c ≤ rk m a (b+1) c+1 := by
  have h := @snake_even m a (b+1) b ha (by omega) (by omega)
  exact snake_even hc h.1 h.2

lemma rank_c {m c : ℕ} (hm : m%2=0) :
    rk m (2*bend m c) (bend m c) (c+1) = rk m (2*bend m c) (bend m c) c+1 := by
  have h : snake m (2*bend m c) (bend m c) = bend (len m) c := by
    unfold bend
    split
    · exact snake_end m hm
    · simp [snake]
  simp only [rk, h]
  exact snake_adj _ _

lemma ok_a {m a b c : ℕ} (hc : c%2=0) (hb : b = bend m a) :
    ok m a b c ∧ ok m (a+1) b c := by
  have h : b ≤ m := by subst b; unfold bend; split <;> omega
  simp [ok, hc, h]
  by_cases ha : (a+1)%2=0
  · simp [ha, hb]
  · have hi : (a+1)/2=a/2 := by omega
    simp [ha, hb, bend, hi]

lemma ok_b {m a b c : ℕ} (ha : a%2=0) (hc : c%2=0) (hb : b+1 ≤ m) :
    ok m a b c ∧ ok m a (b+1) c := by
  have hb' : b ≤ m := by omega
  simp [ok, ha, hc, hb, hb']

lemma ok_c {m c : ℕ} : ok m (2*bend m c) (bend m c) c ∧
    ok m (2*bend m c) (bend m c) (c+1) := by
  have hb : bend m c ≤ m := by unfold bend; split <;> omega
  have ha : (2*bend m c)%2=0 := by omega
  simp [ok, ha, hb]
  by_cases hc : (c+1)%2=0
  · simp [hc]
  · have hi : (c+1)/2=c/2 := by omega
    simp [bend, hi]

lemma local_a {m t a a' b c : ℕ} : next4
    (aab m a a' b) (aac a a' c) (live m t a b c) (live m t a' b c)
    (aab m a a' b) (aac a a' c) (live m (t+1) a b c) (live m (t+1) a' b c) := by
  unfold next4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨rfl,hc⟩ ⟨⟨_,h₀⟩,_⟩ ⟨⟨_,h₁⟩,_⟩
    simp only [hc, if_true] at h₀ h₁
    refine ⟨rfl, ?_⟩
    by_cases ha : a%2=0
    · have hi : (a+1)/2 = a/2 := by omega
      have hh : b = bend m (a+1) := h₁.resolve_left (by omega)
      simpa [bend,hi] using hh
    · exact h₀.resolve_left ha
  · rintro ⟨rfl,_⟩ ⟨⟨_,h₀⟩,_⟩ ⟨⟨_,h₁⟩,_⟩
    refine ⟨rfl, ?_⟩
    by_contra h
    simp [h] at h₀ h₁
    omega
  · rintro ⟨rfl,hb⟩ ⟨_,hc⟩ ⟨_,h⟩
    exact ⟨(ok_a hc hb).1, by have := (rank_a hb hc).2; omega⟩
  · rintro ⟨rfl,hb⟩ ⟨_,hc⟩ ⟨_,h⟩
    exact ⟨(ok_a hc hb).2, by have := (rank_a hb hc).1; omega⟩

lemma local_b {m t a b b' c : ℕ} : next4
    (abb m a b b') (live m t a b c) (live m t a b' c) (bbc m b b' c)
    (abb m a b b') (live m (t+1) a b c) (live m (t+1) a b' c) (bbc m b b' c) := by
  unfold next4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨_,h₀⟩,_⟩ ⟨⟨_,h₁⟩,_⟩ ⟨rfl,hb,hc⟩
    refine ⟨rfl,hb,?_⟩
    by_contra ha
    simp [hc,ha] at h₀ h₁
    omega
  · rintro ⟨rfl,hb,ha⟩ ⟨_,h⟩ ⟨_,_,hc⟩
    exact ⟨(ok_b ha hc hb).1, by have := (rank_b (m:=m) (b:=b) ha hc).2; omega⟩
  · rintro ⟨rfl,hb,ha⟩ ⟨_,h⟩ ⟨_,_,hc⟩
    exact ⟨(ok_b ha hc hb).2, by have := (rank_b (m:=m) (b:=b) ha hc).1; omega⟩
  · rintro ⟨rfl,hb,ha⟩ ⟨⟨_,h₀⟩,_⟩ ⟨⟨_,h₁⟩,_⟩
    refine ⟨rfl,hb,?_⟩
    by_contra hc
    simp [hc] at h₀ h₁
    omega

lemma local_c {m t a b c c' : ℕ} (hm : m%2=0) : next4
    (live m t a b c) (live m t a b c') (acc m a c c') (bcc m b c c')
    (live m (t+1) a b c) (live m (t+1) a b c') (acc m a c c') (bcc m b c c') := by
  have odd_ok : ok m a b c → ok m a b (c+1) → a=2*bend m c ∧ b=bend m c := by
    rintro ⟨_,h₀⟩ ⟨_,h₁⟩
    by_cases hc : c%2=0
    · have hc' : (c+1)%2 ≠ 0 := by omega
      have hi : (c+1)/2 = c/2 := by omega
      simpa [hc', bend, hi] using h₁
    · simpa [hc] using h₀
  unfold next4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨_,h⟩ ⟨rfl,rfl⟩ ⟨_,rfl⟩
    exact ⟨ok_c.1, by have := rank_c (c:=c) hm; omega⟩
  · rintro ⟨_,h⟩ ⟨rfl,rfl⟩ ⟨_,rfl⟩
    exact ⟨ok_c.2, by have := rank_c (c:=c) hm; omega⟩
  · rintro ⟨h₀,_⟩ ⟨h₁,_⟩ ⟨rfl,_⟩
    exact ⟨rfl,(odd_ok h₀ h₁).1⟩
  · rintro ⟨h₀,_⟩ ⟨h₁,_⟩ ⟨rfl,_⟩
    exact ⟨rfl,(odd_ok h₀ h₁).2⟩

def col {m : ℕ} (x : V m) : ℕ := if x.val < 2*m+1 then 0 else if x.val < 2*(2*m+1) then 1 else 2
def ix {m : ℕ} (x : V m) : ℕ := x.val - col x * (2*m+1)

lemma col_bound {m : ℕ} (x : V m) : col x ≤ 2 := by unfold col; split_ifs <;> omega
lemma col_mono {m : ℕ} {x y : V m} (h : x < y) : col x ≤ col y := by
  unfold col
  change x.val < y.val at h
  split_ifs <;> omega
lemma ix_lt {m : ℕ} {x y : V m} (h : x < y) (hc : col x = col y) : ix x < ix y := by
  have h' := x.isLt
  have h'' := y.isLt
  change x.val < y.val at h
  unfold ix
  unfold col at *
  split_ifs at * <;> simp_all (config := {failIfUnchanged := false}) <;> omega

def pred (m t : ℕ) (x y z : V m) : Prop :=
  let a := ix x; let b := ix y; let c := ix z
  match col x, col y, col z with
  | 0,0,1 => aab m a b c
  | 0,0,2 => aac a b c
  | 0,1,1 => abb m a b c
  | 0,1,2 => live m t a b c
  | 0,2,2 => acc m a b c
  | 1,1,2 => bbc m a b c
  | 1,2,2 => bcc m a b c
  | _,_,_ => False

set_option maxHeartbeats 1000000 in
lemma local_all {m t : ℕ} (hm : m%2=0) {x y z w : V m}
    (hxy : x < y) (hyz : y < z) (hzw : z < w) : next4
    (pred m t x y z) (pred m t x y w) (pred m t x z w) (pred m t y z w)
    (pred m (t+1) x y z) (pred m (t+1) x y w) (pred m (t+1) x z w) (pred m (t+1) y z w) := by
  have h₀ := col_bound x
  have h₁ := col_bound y
  have h₂ := col_bound z
  have h₃ := col_bound w
  have h₄ := col_mono hxy
  have h₅ := col_mono hyz
  have h₆ := col_mono hzw
  have hx := ix_lt hxy
  have hy := ix_lt hyz
  have hz := ix_lt hzw
  unfold pred
  generalize col x = X, col y = Y, col z = Z, col w = W at *
  interval_cases X <;> interval_cases Y <;> interval_cases Z <;> interval_cases W
  all_goals simp at hx hy hz
  all_goals first | exact local_a | exact local_b | exact local_c hm | skip
  all_goals simp only [next4, aab, aac, abb, acc, bbc, bcc]
  all_goals refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h₇ h₈ h₉ <;> (try tauto) <;> omega

noncomputable def stage (m t : ℕ) : Finset (Finset (V m)) := by
  classical
  exact univ.filter (fun e => ∃ x y z, x < y ∧ y < z ∧ e = tri x y z ∧ pred m t x y z)

lemma stage_mem {m t : ℕ} {e : Finset (V m)} : e ∈ stage m t ↔
    ∃ x y z, x < y ∧ y < z ∧ e = tri x y z ∧ pred m t x y z := by
  classical
  simp [stage]

lemma stage_tri {m t : ℕ} {x y z : V m} (hxy : x < y) (hyz : y < z) :
    tri x y z ∈ stage m t ↔ pred m t x y z := by
  rw [stage_mem]
  constructor
  · rintro ⟨a,b,c,ha,hb,he,hp⟩
    obtain ⟨rfl,rfl,rfl⟩ := tri_unique hxy hyz ha hb he
    exact hp
  · exact fun hp => ⟨x,y,z,hxy,hyz,rfl,hp⟩

lemma pred_mono {m t : ℕ} {x y z : V m} (h : pred m t x y z) : pred m (t+1) x y z := by
  have hx := col_bound x
  have hy := col_bound y
  have hz := col_bound z
  unfold pred at *
  generalize col x = X, col y = Y, col z = Z at *
  interval_cases X <;> interval_cases Y <;> interval_cases Z <;>
    first | exact h | exact ⟨h.1, Nat.le_succ_of_le h.2⟩

lemma step_bound {m t : ℕ} (hm : m%2=0) {H : Finset (Finset (V m))} (hH : H ⊆ stage m t) :
    step H ⊆ stage m (t+1) := by
  intro e he
  rcases (mem_step _ _).1 he with he|⟨hc,S,hS,he,hrest⟩
  · obtain ⟨a,b,c,ha,hb,rfl,hp⟩ := stage_mem.mp (hH he)
    exact (stage_tri ha hb).2 (pred_mono hp)
  · obtain ⟨a,b,c,d,ha,hb,hd,rfl⟩ := tet_repr S hS
    obtain ⟨i,rfl⟩ := tet_faces ha hb hd he hc
    have h := @local_all m t hm a b c d ha hb hd
    have hf : next4 (tri a b c ∈ stage m t) (tri a b d ∈ stage m t)
        (tri a c d ∈ stage m t) (tri b c d ∈ stage m t) (tri a b c ∈ stage m (t+1))
        (tri a b d ∈ stage m (t+1)) (tri a c d ∈ stage m (t+1)) (tri b c d ∈ stage m (t+1)) := by
      simpa only [stage_tri ha hb, stage_tri ha (hb.trans hd), stage_tri (ha.trans hb) hd,
        stage_tri hb hd] using h
    refine use_four (p := fun j => face a b c d j ∈ stage m t)
      (q := fun j => face a b c d j ∈ stage m (t+1)) hf i ?_
    intro j hj
    exact hH (hrest _ (face_subset a b c d j) (face_card ha hb hd j) (fun h => hj (face_inj ha hb hd h)))

lemma time_bound {m : ℕ} (hm : m%2=0) (t : ℕ) :
    step^[t] (stage m 0) ⊆ stage m t := by
  induction t with
  | zero => exact Finset.Subset.refl _
  | succ t ih => rw [Function.iterate_succ_apply']; exact step_bound hm ih

lemma base_subset (m t : ℕ) : stage m 0 ⊆ step^[t] (stage m 0) := by
  induction t with
  | zero => exact Finset.Subset.refl _
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact fun _ he => (mem_step _ _).2 (Or.inl (ih he))

def v (m k i : ℕ) : V m := ⟨min (k*(2*m+1)+i) (3*(2*m+1)-1), by omega⟩

lemma v_val {m k i : ℕ} (hk : k ≤ 2) (hi : i ≤ 2*m) : (v m k i).val = k*(2*m+1)+i := by
  change min _ _ = _
  apply min_eq_left
  interval_cases k <;> omega

lemma v_col {m k i : ℕ} (hk : k ≤ 2) (hi : i ≤ 2*m) : col (v m k i) = k := by
  unfold col
  rw [v_val hk hi]
  interval_cases k <;> simp (config := {failIfUnchanged := false}) <;> (try split_ifs) <;> omega

lemma v_ix {m k i : ℕ} (hk : k ≤ 2) (hi : i ≤ 2*m) : ix (v m k i) = i := by
  unfold ix
  rw [v_col hk hi, v_val hk hi]
  omega

lemma v_lt {m k l i j : ℕ} (hk : k ≤ 2) (hl : l ≤ 2) (hi : i ≤ 2*m) (hj : j ≤ 2*m)
    (h : k < l ∨ k = l ∧ i < j) : v m k i < v m l j := by
  change (v m k i).val < (v m l j).val
  rw [v_val hk hi, v_val hl hj]
  interval_cases k <;> interval_cases l <;> simp at * <;> omega

def cell (m a b c : ℕ) : Finset (V m) := tri (v m 0 a) (v m 1 b) (v m 2 c)

lemma cell_stage {m t a b c : ℕ} (ha : a ≤ 2*m) (hb : b ≤ 2*m) (hc : c ≤ 2*m) :
    cell m a b c ∈ stage m t ↔ live m t a b c := by
  rw [cell, stage_tri (v_lt (by decide) (by decide) ha hb (by omega))
    (v_lt (by decide) (by decide) hb hc (by omega))]
  simp [pred, v_col (by decide : 0 ≤ 2) ha, v_col (by decide : 1 ≤ 2) hb,
    v_col (by decide : 2 ≤ 2) hc, v_ix (by decide : 0 ≤ 2) ha, v_ix (by decide : 1 ≤ 2) hb,
    v_ix (by decide : 2 ≤ 2) hc]

lemma bend_le (m i : ℕ) : bend m i ≤ m := by unfold bend; split <;> omega
lemma bend_next (m i : ℕ) : bend m (2*i+1) = bend m (2*i) := by
  have h : (2*i+1)/2 = (2*i)/2 := by omega
  simp [bend, h]

lemma move_a {m a c : ℕ} {H : Finset (Finset (V m))} (hf : step H = H) (hbase : stage m 0 ⊆ H)
    (ha : a+1 ≤ 2*m) (hc : c ≤ 2*m) (hc' : c%2=0) :
    cell m a (bend m a) c ∈ H ↔ cell m (a+1) (bend m a) c ∈ H := by
  have ha₀ : a ≤ 2*m := by omega
  have hb : bend m a ≤ 2*m := by have := bend_le m a; omega
  have hxy : v m 0 a < v m 0 (a+1) := v_lt (by decide) (by decide) ha₀ ha (by omega)
  have hyz : v m 0 (a+1) < v m 1 (bend m a) := v_lt (by decide) (by decide) ha hb (by omega)
  have hzw : v m 1 (bend m a) < v m 2 c := v_lt (by decide) (by decide) hb hc (by omega)
  have h := fixed_four hf hxy hyz hzw
  have h₀ : tri (v m 0 a) (v m 0 (a+1)) (v m 1 (bend m a)) ∈ H := by
    apply hbase
    rw [stage_tri hxy hyz]
    simp [pred, v_col (by decide : 0 ≤ 2) ha₀, v_col (by decide : 0 ≤ 2) ha,
      v_col (by decide : 1 ≤ 2) hb, v_ix (by decide : 0 ≤ 2) ha₀, v_ix (by decide : 0 ≤ 2) ha,
      v_ix (by decide : 1 ≤ 2) hb, aab]
  have h₁ : tri (v m 0 a) (v m 0 (a+1)) (v m 2 c) ∈ H := by
    apply hbase
    rw [stage_tri hxy (hyz.trans hzw)]
    simp [pred, v_col (by decide : 0 ≤ 2) ha₀, v_col (by decide : 0 ≤ 2) ha,
      v_col (by decide : 2 ≤ 2) hc, v_ix (by decide : 0 ≤ 2) ha₀, v_ix (by decide : 0 ≤ 2) ha,
      v_ix (by decide : 2 ≤ 2) hc, aac, hc']
  exact ⟨h.2.2.2 h₀ h₁, h.2.2.1 h₀ h₁⟩

lemma move_b {m a b c : ℕ} {H : Finset (Finset (V m))} (hf : step H = H) (hbase : stage m 0 ⊆ H)
    (ha : a ≤ 2*m) (hb : b+1 ≤ m) (hc : c ≤ 2*m) (ha' : a%2=0) (hc' : c%2=0) :
    cell m a b c ∈ H ↔ cell m a (b+1) c ∈ H := by
  have hb₀ : b ≤ 2*m := by omega
  have hb₁ : b+1 ≤ 2*m := by omega
  have hxy : v m 0 a < v m 1 b := v_lt (by decide) (by decide) ha hb₀ (by omega)
  have hyz : v m 1 b < v m 1 (b+1) := v_lt (by decide) (by decide) hb₀ hb₁ (by omega)
  have hzw : v m 1 (b+1) < v m 2 c := v_lt (by decide) (by decide) hb₁ hc (by omega)
  have h := fixed_four hf hxy hyz hzw
  have h₀ : tri (v m 0 a) (v m 1 b) (v m 1 (b+1)) ∈ H := by
    apply hbase
    rw [stage_tri hxy hyz]
    simp [pred, v_col (by decide : 0 ≤ 2) ha, v_col (by decide : 1 ≤ 2) hb₀,
      v_col (by decide : 1 ≤ 2) hb₁, v_ix (by decide : 0 ≤ 2) ha, v_ix (by decide : 1 ≤ 2) hb₀,
      v_ix (by decide : 1 ≤ 2) hb₁, abb, ha', hb]
  have h₁ : tri (v m 1 b) (v m 1 (b+1)) (v m 2 c) ∈ H := by
    apply hbase
    rw [stage_tri hyz hzw]
    simp [pred, v_col (by decide : 1 ≤ 2) hb₀, v_col (by decide : 1 ≤ 2) hb₁,
      v_col (by decide : 2 ≤ 2) hc, v_ix (by decide : 1 ≤ 2) hb₀, v_ix (by decide : 1 ≤ 2) hb₁,
      v_ix (by decide : 2 ≤ 2) hc, bbc, hc', hb]
  exact ⟨fun h₂ => h.2.2.1 h₀ h₂ h₁, fun h₂ => h.2.1 h₀ h₂ h₁⟩

lemma move_c {m c : ℕ} {H : Finset (Finset (V m))} (hf : step H = H) (hbase : stage m 0 ⊆ H)
    (hc : c+1 ≤ 2*m) :
    cell m (2*bend m c) (bend m c) c ∈ H ↔ cell m (2*bend m c) (bend m c) (c+1) ∈ H := by
  have hc₀ : c ≤ 2*m := by omega
  have hb : bend m c ≤ 2*m := by have := bend_le m c; omega
  have ha : 2*bend m c ≤ 2*m := by have := bend_le m c; omega
  have hxy : v m 0 (2*bend m c) < v m 1 (bend m c) := v_lt (by decide) (by decide) ha hb (by omega)
  have hyz : v m 1 (bend m c) < v m 2 c := v_lt (by decide) (by decide) hb hc₀ (by omega)
  have hzw : v m 2 c < v m 2 (c+1) := v_lt (by decide) (by decide) hc₀ hc (by omega)
  have h := fixed_four hf hxy hyz hzw
  have h₀ : tri (v m 0 (2*bend m c)) (v m 2 c) (v m 2 (c+1)) ∈ H := by
    apply hbase
    rw [stage_tri (hxy.trans hyz) hzw]
    simp [pred, v_col (by decide : 0 ≤ 2) ha, v_col (by decide : 2 ≤ 2) hc₀,
      v_col (by decide : 2 ≤ 2) hc, v_ix (by decide : 0 ≤ 2) ha, v_ix (by decide : 2 ≤ 2) hc₀,
      v_ix (by decide : 2 ≤ 2) hc, acc]
  have h₁ : tri (v m 1 (bend m c)) (v m 2 c) (v m 2 (c+1)) ∈ H := by
    apply hbase
    rw [stage_tri hyz hzw]
    simp [pred, v_col (by decide : 1 ≤ 2) hb, v_col (by decide : 2 ≤ 2) hc₀,
      v_col (by decide : 2 ≤ 2) hc, v_ix (by decide : 1 ≤ 2) hb, v_ix (by decide : 2 ≤ 2) hc₀,
      v_ix (by decide : 2 ≤ 2) hc, bcc]
  exact ⟨fun h₂ => h.2.1 h₂ h₀ h₁, fun h₂ => h.1 h₂ h₀ h₁⟩

lemma line {P : ℕ → Prop} {N : ℕ} (h : ∀ i < N, P i ↔ P (i+1)) {j : ℕ} (hj : j ≤ N)
    (base : P j) : ∀ i ≤ N, P i := by
  have all (i : ℕ) (hi : i ≤ N) : P 0 ↔ P i := by
    induction i with
    | zero => rfl
    | succ i ih => exact (ih (by omega)).trans (h i (by omega))
  exact fun i hi => (all i hi).mp ((all j hj).mpr base)

lemma main_layer {m c j d : ℕ} {H : Finset (Finset (V m))} (hf : step H = H) (hbase : stage m 0 ⊆ H)
    (hc : c ≤ 2*m) (hc' : c%2=0) (hj : j ≤ m) (hd : d ≤ m) (hs : cell m (2*j) d c ∈ H) :
    ∀ i ≤ m, ∀ b ≤ m, cell m (2*i) b c ∈ H := by
  have row {i b : ℕ} (hi : i ≤ m) (hb : b ≤ m) (hp : cell m (2*i) b c ∈ H) :
      ∀ y ≤ m, cell m (2*i) y c ∈ H := by
    exact line (fun y hy => move_b hf hbase (by omega) (by omega) hc (by omega) hc') hb hp
  refine line (P := fun i => ∀ b ≤ m, cell m (2*i) b c ∈ H) (fun i hi => ?_) hj (row hj hd hs)
  let b := bend m (2*i)
  have hb : b ≤ m := bend_le _ _
  have h₀ := move_a (a:=2*i) hf hbase (by omega) hc hc'
  have h₁ := move_a (a:=2*i+1) hf hbase (by omega) hc hc'
  rw [bend_next] at h₁
  have hh : 2*i+1+1=2*(i+1) := by omega
  rw [hh] at h₁
  have ht := h₀.trans h₁
  exact ⟨fun p => row (by omega) hb (ht.mp (p b hb)), fun p => row (by omega) hb (ht.mpr (p b hb))⟩

lemma finished {m : ℕ} {H : Finset (Finset (V m))} (hf : step H = H) (hbase : stage m 0 ⊆ H) :
    cell m (2*m) m (2*m) ∈ H := by
  have all (k : ℕ) (hk : k ≤ m) : ∀ i ≤ m, ∀ b ≤ m, cell m (2*i) b (2*k) ∈ H := by
    induction k with
    | zero =>
      refine main_layer (j:=0) (d:=0) hf hbase (by omega) (by omega) (by omega) (by omega) (hbase ?_)
      exact (cell_stage (by omega) (by omega) (by omega)).2 (by simp [live, ok, rk, snake])
    | succ k ih =>
      let b := bend m (2*k)
      have hb : b ≤ m := bend_le _ _
      have h₀ := ih (by omega) b hb b hb
      have h₁ := (move_c (c:=2*k) hf hbase (by omega)).mp h₀
      have h₂ := move_c (c:=2*k+1) hf hbase (by omega)
      rw [bend_next] at h₂
      have hh : 2*k+1+1=2*(k+1) := by omega
      rw [hh] at h₂
      exact main_layer hf hbase (by omega) (by omega) hb hb (h₂.mp h₁)
  exact all m le_rfl m le_rfl m le_rfl

lemma lower {m : ℕ} (hm : m%2=0) : m^3 ≤ runTime (stage m 0) := by
  let t := runTime (stage m 0)
  have h := finished (stat_at (stage m 0)) (base_subset m t)
  have hr := ((cell_stage (m:=m) (a:=2*m) (b:=m) (c:=2*m) (t:=t)
    (by omega) (by omega) (by omega)).1 (time_bound hm t h)).2
  have he : rk m (2*m) m (2*m) = m*(len m+2)+len m := by
    unfold rk
    rw [snake_end m hm]
    have h₁ : (2*m)/2=m := by omega
    have h₂ : (2*m)%2=0 := by omega
    simp [snake, h₁, h₂, hm]
  rw [he] at hr
  calc
    m^3 ≤ m*(len m+2)+len m := by unfold len; nlinarith
    _ ≤ t := hr

end Slow

open Slow

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2206_02940.main) := by
  rintro ⟨C,h⟩
  let m := 100*(C+1)
  have hm : m%2=0 := by dsimp [m]; omega
  have hc : 81*C < m := by dsimp [m]; omega
  have hpos : 0 < m := by omega
  have hu := h (3*(2*m+1)) (stage m 0) (by
    intro e he
    obtain ⟨a,b,c,ha,hb,rfl,_⟩ := stage_mem.mp he
    exact tri_card ha hb)
  have hl := lower hm
  have hle : 3*(2*m+1) ≤ 9*m := by omega
  have hle' : (3*(2*m+1))^2 ≤ (9*m)^2 := Nat.pow_le_pow_left hle 2
  have hfinal : C*(3*(2*m+1))^2 < m^3 := calc
    _ ≤ C*(9*m)^2 := Nat.mul_le_mul_left C hle'
    _ = 81*C*m^2 := by ring
    _ < m*m^2 := Nat.mul_lt_mul_of_pos_right hc (by positivity)
    _ = m^3 := by ring
  omega