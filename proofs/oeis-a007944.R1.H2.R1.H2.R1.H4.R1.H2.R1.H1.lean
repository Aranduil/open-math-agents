import OMAReductions.R_oeis_a007944_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib

-- Previous solution by @KoaOkano: https://github.com/lefttosolve2/open-math-agents/pull/353898
-- Credit: @jmillertasirio
-- Extend to midpoints 19500..21000: primes strictly on opposite sides within 345, sharp at 20164.

namespace NearFortyThousand

-- For numbers above b, one gcd excludes every candidate divisor ≤ b.
private def test (b n : ℕ) : Bool :=
  if n ≤ b then decide n.Prime
  else decide (2 ≤ n ∧ n < (b+1)*(b+1) ∧ n.gcd b.factorial = 1)

private theorem sound {b n : ℕ} (h : test b n = true) : n.Prime := by
  unfold test at h
  split at h
  · exact of_decide_eq_true h
  rw [decide_eq_true_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro d hd hs hdv
  have hl := Nat.sqrt_lt.mpr h.2.1
  have hfac : d ∣ b.factorial := Nat.dvd_factorial (by omega) (by omega)
  have hg := Nat.dvd_gcd hdv hfac
  rw [h.2.2] at hg
  have := Nat.eq_one_of_dvd_one hg
  omega

private def valid (n k : ℕ) : Bool :=
  decide (0 < k ∧ k ≤ 345 ∧ k < n) && test 145 (n-k) && test 145 (n+k)

-- The next 9 bits give a candidate, not an assumption.
private def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, i, a => valid i (a &&& 511) && scan k (i+1) (a >>> 9)

private theorem extract {k i a : ℕ} (h : scan k i a = true) :
    ∀ j, i ≤ j → j < i + k → ∃ w, valid j w = true := by
  induction k generalizing i a with
  | zero => intros; omega
  | succ k ih =>
    rw [scan, Bool.and_eq_true] at h
    intro j lo hi
    rcases eq_or_ne i j with rfl | hn
    · exact ⟨_, h.1⟩
    · exact ih h.2 j (by omega) (by omega)

private def data : ℕ :=
  0x110903c1c0f121043c090506c3c190c06c34691200454151009cb4251206c14090602c60c3170b424111e1a404151e0dc6c1b040e40c1f060cc144557044840f020545413150248057180143cbd0e0243c1f1b30c08870c064243f0a0543c0d2103c20093302c18154d084c011390b40403540043057040b40c0506234140939034184b0220508074205428033f064300f381bc780b30174100f3c1dc1857231a4fc2f180b4082d2713cb427140e4cc231245c40212d0c4843f1f0b43019150e428153c0d46c4b110cc9c430f1148c39150ac78ab1309c9c012d30c682d1b0dc603905024b435270fcac6f0904424452317520190c12c10090f0743c211003d5c010909c28156c01c0c2d05024180b0603c1c03480140c150100cd8018400c041b4802c6009040540c110903c1c0f06035f8150a0840c070f45c381b0600448b7110840c051818cc42d2103418691430cd807092f444391b0346c330e06d503d030b42d472d11d8c271303c844d4208444091e134f04b0d06c6c355d1142815180ece43f1f06c6c0b060e4c4632a08c24a5192949c01421a434992401c0c631015c9c233c03c1c93750ec90150412c3017211741c45420458c631c0e40c7f1e0244c5d3c104f003100b4e4311827c4c270c0d454e15818c241f3303c44b10c06484150b17514191e08534990f13c9c271a1440c07240b4144b15005bc0f0200c84434b02410631e014fc0f071755c0b4205428150304424751430c180d3612c44210301c3c5110084cc015706c38871e04df8150b2046c0d0603c1c0f1e0ed802d172649c734e09c040324004842110084f03d2409c4c4b3f0ddb0390a0542411090cc34570c05c6c631d0e4783b1215c44211200454511409c0c05150b4584b271358c510803c24111b18c141506064301b08354841372054044b750940c7502024540715024580312015ec270105454131b0b4340f0c064181b050543c110903c20270905c54150d0843005032f4102124004fc03010e40c050900c10150303418030503c24074503c084b0601c48091f00c78050f264044b1206490210b2f43c530906c580f1503460270a15c242b1b204404569074481b170847805150e474271b094a87b070ccd82f090245c3939034309f1a15cf0132117408212d0f5081b0509ca87103174444b0904c604b0703cc0193914410094b16478571103cb4010f0e488633901c0c3f1709c604d15114200f1b1c4486f1302478190c0fc381b0f074245719054481721174980915074182d070fca8231227c28032d0146c930106c780b180fc10330304425590703c180d1503c581b0301c30090b06cf0010f00c04990f04c9c210502430070606c140f09035080f0a00c24170305410030f014841b010fcf0052d00c106f03044540307144181d1802434210305c3c152306c24191203c2c211e04ccc090e18c3c0d1b06c58331504c6015021d4482b2109c143f061040c21040fc78372405404450c04490750a0543c0b270241c0f06034a8270a08424231200c081b690043c090e0b40c051215c202709034180f0703c54073902414152406430210100c3c010f18c50090c01c0c7505024b4110903c1c03180943081040245405031a4380f4800418211005484070317434271e03418513406c2411030cc2c152402c304b1603cb405090fc7c091208c186902114cc070f12c70031805c30331911424131b15c1c0f1e02c187b135043c3515084346324004604b0d084542b0f1444c270602c480f071ec6c13090e464690c05c30031918ccc073c1a4083f0603478090515d4405030b4585d0c00460152812c30112a08428510602cb40f070fc84410f05428451506430031312c6c3133024402d03034d8570509c54292d054082d0910cc04b0e0cc18193f06c10390f04c90151403c30112115c28152401c90092b06c180d5d1440421150140c03022dc8401060cc14a50f01c0c39082ac780d06054501b090440c2d0b0543c0b2106c340f1201550210a0244823451a4080f330750809050b4c0050303cb8270900520a5070840c054b02410692d1343003281bc90130912c947527034b48105175803b2a21c7c571b1049c39191447835240b4584b180bc9c27190fc48492109c7439150f478a50d0fcfc1d2715c40453f0dc905d2009c9c3d1521c802d241252c45230cc9c651b00cd087030ec780331204b40d4215c14872d01cf063051ecc00d3918c2c033304c0c210b00c3c1f0606c38091217c0c210a024f011090cc1c031805d5c2d040246005030e41c751b004f0391027c0c05510fc34814b05da4510d0e424111b05428330608c6c0f0d0b43c1d15054402d0c08c48031409c3c1f

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem checked : scan 1501 19500 data = true := by decide +kernel

-- At this midpoint, no smaller distance works, even allowing zero.
private abbrev candidate (k : ℕ) : Prop :=
  Nat.Prime (20164-k) ∧ Nat.Prime (20164+k)

-- To exclude smaller witnesses we need only a necessary test, not a primality proof.
private def sieve (z : ℕ) : Bool :=
  if z ≤ 65 then decide z.Prime
  else decide (z.gcd (if z ≤ 143 then 65 else 143).factorial = 1)

private theorem passes {z : ℕ} (hz : z.Prime) : sieve z = true := by
  unfold sieve
  split
  · exact decide_eq_true hz
  · apply decide_eq_true
    exact hz.coprime_factorial_of_lt (by split <;> omega)

private def possible (k : ℕ) : Bool :=
  sieve (20164-k) && sieve (20164+k)

private def exclude : ℕ → Bool
  | 0 => true
  | k+1 => !possible k && exclude k

private theorem ruledOut {k z : ℕ} (h : exclude k = true) (lt : z < k) : possible z ≠ true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [exclude, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases eq_or_ne z k with rfl | hn
    · simp [h.1]
    · exact ih h.2 (by omega)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem sharp (k : ℕ) (lt : k < 345) : ¬candidate k := by
  intro h
  apply ruledOut (k := 345) (by decide +kernel) lt
  obtain ⟨h0, h1⟩ := h
  simp only [possible, Bool.and_eq_true]
  exact ⟨passes h0, passes h1⟩

private theorem nearby (n : ℕ) (lo : 19500 ≤ n) (hi : n ≤ 21000) :
    ∃ k : ℕ, 0 < k ∧ k ≤ 345 ∧ k < n ∧ (n-k).Prime ∧ (n+k).Prime := by
  obtain ⟨k, h⟩ := extract checked n lo (by omega)
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk, hb, lt⟩, p⟩, q⟩ := h
  exact ⟨k, hk, hb, lt, sound p, sound q⟩

end NearFortyThousand

theorem OMA.solution : OMA.R_oeis_a007944_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro n lo hi he
  obtain ⟨u, rfl⟩ := he
  obtain ⟨k, _, _, lt, p, q⟩ := NearFortyThousand.nearby u (by omega) (by omega)
  exact ⟨u-k, u+k, p, q, by omega⟩
