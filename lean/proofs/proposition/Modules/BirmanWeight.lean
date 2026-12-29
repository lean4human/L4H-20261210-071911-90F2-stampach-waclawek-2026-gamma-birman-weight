import Target

open Finset Function

namespace Birman

abbrev D := fwdDiff (1 : ℕ) (G := ℝ)

def NonnegativeDiff (f : ℕ → ℝ) : Prop :=
  ∀ k m : ℕ, 0 ≤ D^[k] f m

structure DiffDegree (f : ℕ → ℝ) (k : ℕ) (c : ℝ) : Prop where
  top : D^[k] f = fun _ => c
  above : D^[k+1] f = 0

theorem iter_shift (f : ℕ → ℝ) (k : ℕ) :
    D^[k] (fun m => f (m+1)) = fun m => D^[k] f (m+1) :=
  funext (fun m => fwdDiff_iter_comp_add 1 f 1 k m)

theorem diff_mul (f g : ℕ → ℝ) :
    D (f * g) = D f * (fun m => g (m+1)) + f * D g := by
  ext m
  simp only [fwdDiff, Pi.mul_apply, Pi.add_apply]
  ring

theorem NonnegativeDiff.diff {f : ℕ → ℝ} (hf : NonnegativeDiff f) : NonnegativeDiff (D f) :=
  fun k m => by simpa only [iterate_succ_apply] using hf (k+1) m

theorem NonnegativeDiff.shift {f : ℕ → ℝ} (hf : NonnegativeDiff f) :
    NonnegativeDiff (fun m => f (m+1)) :=
  fun k m => by rw [iter_shift]; exact hf k (m+1)

theorem NonnegativeDiff.add {f g : ℕ → ℝ} (hf : NonnegativeDiff f) (hg : NonnegativeDiff g) :
    NonnegativeDiff (f + g) :=
  fun k m => by rw [fwdDiff_iter_add]; exact add_nonneg (hf k m) (hg k m)

theorem NonnegativeDiff.zero : NonnegativeDiff (0 : ℕ → ℝ) := by
  intro k m
  induction k with
  | zero => simp
  | succ k ih =>
    have h : D (0 : ℕ → ℝ) = 0 := by ext j; simp [fwdDiff]
    simpa only [iterate_succ_apply, h] using ih

theorem NonnegativeDiff.sum {ι : Type*} (I : Finset ι) (f : ι → ℕ → ℝ)
    (h : ∀ i ∈ I, NonnegativeDiff (f i)) : NonnegativeDiff (∑ i ∈ I, f i) := by
  intro k m
  rw [fwdDiff_iter_finsetSum, Finset.sum_apply]
  exact Finset.sum_nonneg fun i hi => h i hi k m

theorem NonnegativeDiff.smul {c : ℝ} (hc : 0 ≤ c) {f : ℕ → ℝ} (hf : NonnegativeDiff f) :
    NonnegativeDiff (c • f) := by
  intro k m
  rw [fwdDiff_iter_const_smul]
  exact mul_nonneg hc (hf k m)

theorem NonnegativeDiff.mul {f g : ℕ → ℝ} (hf : NonnegativeDiff f) (hg : NonnegativeDiff g) :
    NonnegativeDiff (f * g) := by
  intro k
  induction k generalizing f g with
  | zero => intro m; exact mul_nonneg (hf 0 m) (hg 0 m)
  | succ k ih =>
    intro m
    rw [iterate_succ_apply, diff_mul, fwdDiff_iter_add]
    exact add_nonneg (ih hf.diff hg.shift m) (ih hf hg.diff m)

theorem DiffDegree.shift {f : ℕ → ℝ} {k : ℕ} {c : ℝ} (hf : DiffDegree f k c) :
    DiffDegree (fun m => f (m+1)) k c := by
  constructor <;> rw [iter_shift]
  · rw [hf.top]
  · rw [hf.above]; rfl

theorem DiffDegree.diff {f : ℕ → ℝ} {k : ℕ} {c : ℝ} (hf : DiffDegree f (k+1) c) :
    DiffDegree (D f) k c := by
  constructor
  · simpa only [iterate_succ_apply] using hf.top
  · simpa only [iterate_succ_apply] using hf.above

theorem DiffDegree.smul {c v : ℝ} {f : ℕ → ℝ} {k : ℕ} (hf : DiffDegree f k c) :
    DiffDegree (v • f) k (v*c) := by
  constructor <;> rw [fwdDiff_iter_const_smul]
  · rw [hf.top]; rfl
  · rw [hf.above, smul_zero]

theorem DiffDegree.add {f g : ℕ → ℝ} {k : ℕ} {c d : ℝ}
    (hf : DiffDegree f k c) (hg : DiffDegree g k d) : DiffDegree (f+g) k (c+d) := by
  constructor <;> rw [fwdDiff_iter_add]
  · rw [hf.top, hg.top]; rfl
  · rw [hf.above, hg.above, add_zero]

theorem DiffDegree.sum {ι : Type*} (I : Finset ι) (f : ι → ℕ → ℝ)
    (c : ι → ℝ) {k : ℕ} (h : ∀ i ∈ I, DiffDegree (f i) k (c i)) :
    DiffDegree (∑ i ∈ I, f i) k (∑ i ∈ I, c i) := by
  constructor <;> rw [fwdDiff_iter_finsetSum] <;> ext m <;> rw [Finset.sum_apply]
  · exact sum_congr rfl fun i hi => congrFun (h i hi).top m
  · simpa only [Pi.zero_apply] using (sum_eq_zero fun i hi =>
      congrFun (h i hi).above m : (∑ i ∈ I, (D^[k+1] (f i)) m) = 0)

private theorem mul_degree_aux (t : ℕ) :
    ∀ {i j : ℕ}, i+j = t → ∀ {f g : ℕ → ℝ} {c d : ℝ},
    DiffDegree f i c → DiffDegree g j d →
    DiffDegree (f*g) (i+j) ((Nat.choose (i+j) i : ℝ)*c*d) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro i j htotal f g c d hf hg
    cases i with
    | zero =>
      have hff : f = fun _ => c := hf.top
      subst f
      simpa [Pi.mul_def, Pi.smul_def, smul_eq_mul] using (hg.smul (v := c))
    | succ i =>
      cases j with
      | zero =>
        have hgg : g = fun _ => d := hg.top
        subst g
        simpa [Pi.mul_def, Pi.smul_def, smul_eq_mul, mul_comm] using (hf.smul (v := d))
      | succ j =>
        have hlt : i+j+1 < t := by omega
        have h₁ : DiffDegree (D f * (fun m => g (m+1))) (i+j+1)
            ((Nat.choose (i+j+1) i : ℝ)*c*d) := by
          exact ih (i+j+1) hlt (by omega : i+j.succ=i+j+1) hf.diff hg.shift
        have h₂ : DiffDegree (f * D g) (i+j+1)
            ((Nat.choose (i+j+1) (i+1) : ℝ)*c*d) := by
          simpa only [Nat.succ_add] using ih (i+j+1) hlt
            (by omega : i.succ+j=i+j+1) hf hg.diff
        have h := h₁.add h₂
        rw [← diff_mul] at h
        have hei : i.succ+j.succ = (i+j+1)+1 := by omega
        rw [hei, Nat.choose_succ_succ, Nat.cast_add]
        constructor
        · rw [iterate_succ_apply, h.top]
          ext
          ring
        · rw [iterate_succ_apply, h.above]

theorem DiffDegree.mul {f g : ℕ → ℝ} {i j : ℕ} {c d : ℝ}
    (hf : DiffDegree f i c) (hg : DiffDegree g j d) :
    DiffDegree (f*g) (i+j) ((Nat.choose (i+j) i : ℝ)*c*d) :=
  mul_degree_aux (i+j) rfl hf hg

end Birman

open Finset Finset.HasAntidiagonal
open scoped BigOperators

namespace Birman

noncomputable def riseCoeff (s : ℝ) (n : ℕ) : ℝ :=
  gammaBirmanRisingFactorial s n / (n.factorial : ℝ)

theorem riseCoeff_pos {s : ℝ} (hs : 0 < s) (n : ℕ) : 0 < riseCoeff s n := by
  apply div_pos
  · exact Finset.prod_pos fun i _ => add_pos_of_pos_of_nonneg hs (by positivity)
  · exact_mod_cast Nat.factorial_pos n

@[simp] theorem riseCoeff_zero (s : ℝ) : riseCoeff s 0 = 1 := by
  simp [riseCoeff, gammaBirmanRisingFactorial]

@[simp] theorem riseCoeff_one (s : ℝ) : riseCoeff s 1 = s := by
  simp [riseCoeff, gammaBirmanRisingFactorial]

theorem riseCoeff_eq_choose (s : ℝ) (n : ℕ) :
    riseCoeff s n = Ring.choose (s+n-1) n := by
  rw [Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    show (s + (n : ℝ) - 1 - (n : ℝ) + 1) = s by ring,
    Polynomial.ascPochhammer_smeval_eq_eval]
  have h (k : ℕ) : (ascPochhammer ℝ k).eval s = gammaBirmanRisingFactorial s k := by
    induction k with
    | zero => simp [gammaBirmanRisingFactorial]
    | succ k ih =>
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, ih]
      simp [gammaBirmanRisingFactorial, Finset.prod_range_succ]
  rw [h]
  simp [riseCoeff, div_eq_mul_inv, mul_comm]

theorem binomial_sum (s : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n => riseCoeff s n * x^n) (1 / (1-x)^s) := by
  have hn : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_eq_enorm_sub, sub_zero, enorm_eq_nnnorm]
    exact ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp (by simpa using hx))
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero s).hasSum hn
  simpa [riseCoeff_eq_choose, FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using h

noncomputable def binomialPS (s c : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (fun n => riseCoeff s n * c^n)

noncomputable def incrementPS (s d : ℝ) (m : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n =>
    match n with
    | 0 => 0
    | t+1 => ∑ j ∈ range (t+1),
        riseCoeff s (j+1) * d^(j+1) * (t.choose j : ℝ) * (m : ℝ)^(t-j)

noncomputable def ratioPS (s d : ℝ) (m : ℕ) : PowerSeries ℝ :=
  ∏ i ∈ range m, (1 + incrementPS s d i)

def Evaluates (P : PowerSeries ℝ) (z x : ℝ) : Prop :=
  HasSum (fun n => PowerSeries.coeff n P * z^n) x

theorem Evaluates.add {P Q : PowerSeries ℝ} {z x y : ℝ}
    (hP : Evaluates P z x) (hQ : Evaluates Q z y) : Evaluates (P+Q) z (x+y) := by
  simpa only [Evaluates, map_add, add_mul] using HasSum.add hP hQ

theorem Evaluates.sub {P Q : PowerSeries ℝ} {z x y : ℝ}
    (hP : Evaluates P z x) (hQ : Evaluates Q z y) : Evaluates (P-Q) z (x-y) := by
  simpa only [Evaluates, map_sub, sub_mul] using HasSum.sub hP hQ

theorem Evaluates.one {z : ℝ} : Evaluates 1 z 1 := by
  have h := hasSum_ite_eq (0 : ℕ) (1 : ℝ)
  refine h.congr_fun ?_
  intro i
  rcases eq_or_ne i 0 with rfl | hi
  · simp
  · simp [PowerSeries.coeff_one, hi]

theorem binomialPS_eval (s c z : ℝ) (hz : |c*z| < 1) :
    Evaluates (binomialPS s c) z (1 / (1-c*z)^s) := by
  simpa [Evaluates, binomialPS, mul_pow, mul_assoc] using binomial_sum s hz

theorem sum_along_diagonals {f : ℕ × ℕ → ℝ} {x : ℝ} (h : HasSum f x) :
    HasSum (fun n => ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, f ij) x := by
  have hh := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr h
  conv in (∑ ij ∈ _, _) => rw [← Finset.sum_finset_coe]
  exact hh.sigma fun n => (hasSum_fintype _)

theorem Evaluates.mul_of_nonneg {P Q : PowerSeries ℝ} {z x y : ℝ}
    (hP : Evaluates P z x) (hQ : Evaluates Q z y)
    (hP0 : ∀ n, 0 ≤ PowerSeries.coeff n P) (hQ0 : ∀ n, 0 ≤ PowerSeries.coeff n Q)
    (hz : 0 ≤ z) : Evaluates (P*Q) z (x*y) := by
  let f : ℕ → ℝ := fun n => PowerSeries.coeff n P * z^n
  let g : ℕ → ℝ := fun n => PowerSeries.coeff n Q * z^n
  have hf : Summable f := hP.summable
  have hg : Summable g := hQ.summable
  have hfg : Summable (fun ij : ℕ × ℕ => f ij.1 * g ij.2) := by
    apply (summable_prod_of_nonneg (fun ij => ?_)).mpr
    · refine ⟨fun i => hg.mul_left (f i), ?_⟩
      simp_rw [tsum_mul_left]
      exact hf.mul_right (∑' j, g j)
    · exact mul_nonneg (mul_nonneg (hP0 _) (pow_nonneg hz _))
        (mul_nonneg (hQ0 _) (pow_nonneg hz _))
  have hsum : HasSum (fun ij : ℕ × ℕ => f ij.1*g ij.2) (x*y) := by
    have he := hf.tsum_mul_tsum hg hfg
    rw [hP.tsum_eq, hQ.tsum_eq] at he
    exact he ▸ hfg.hasSum
  refine (sum_along_diagonals hsum).congr_fun fun n => ?_
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine sum_congr rfl fun ij hij => ?_
  dsimp [f,g]
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hij, pow_add]
  ring

end Birman

open Finset Finset.HasAntidiagonal
open scoped BigOperators

namespace Birman

theorem incrementPS_eval (s d z : ℝ) (m : ℕ) (hs : 0 < s) (hd : 0 < d)
    (hz : 0 ≤ z) (hb : ((m:ℝ)+d)*z < 1) :
    Evaluates (incrementPS s d m) z (1/(1-d*z/(1-(m:ℝ)*z))^s - 1) := by
  let u : ℝ := (m:ℝ)*z
  let v : ℝ := d*z/(1-u)
  have hu0 : 0 ≤ u := mul_nonneg (by positivity) hz
  have hu : u < 1 := by dsimp [u]; linarith [mul_nonneg hd.le hz]
  have huv : 0 < 1-u := sub_pos.mpr hu
  have hv0 : 0 ≤ v := div_nonneg (mul_nonneg hd.le hz) huv.le
  have hv : v < 1 := by
    apply (div_lt_one huv).mpr
    dsimp [u] at *
    linarith
  have hout' : HasSum (fun j => riseCoeff s (j+1)*v^(j+1))
      (1/(1-v)^s - 1) := by
    apply (hasSum_nat_add_iff (f := fun j => riseCoeff s j*v^j) 1).mpr
    simpa [show (1/(1-v)^s - 1) + 1 = 1/(1-v)^s by ring] using
      binomial_sum s (by simpa [abs_of_nonneg hv0] using hv)
  let f : ℕ × ℕ → ℝ := fun ij =>
    riseCoeff s (ij.1+1) * (d*z)^(ij.1+1) * ((ij.1+ij.2).choose ij.2 : ℝ) * u^ij.2
  have hf0 (ij : ℕ × ℕ) : 0 ≤ f ij := by
    dsimp [f]
    have := (riseCoeff_pos hs (ij.1+1)).le
    positivity
  have hrow (j : ℕ) : HasSum (fun k => f (j,k)) (riseCoeff s (j+1)*v^(j+1)) := by
    have h := binomial_sum (j+1 : ℝ) (x := u) (by simpa [abs_of_nonneg hu0] using hu)
    have hbin (k : ℕ) : riseCoeff (j+1 : ℝ) k = ((j+k).choose k : ℝ) := by
      rw [riseCoeff_eq_choose, show (j+1 : ℝ) + (k:ℝ) - 1 = ((j+k:ℕ):ℝ) by push_cast; ring]
      exact Ring.choose_natCast _ _
    simp_rw [hbin] at h
    have hmul := h.mul_left (riseCoeff s (j+1)*(d*z)^(j+1))
    convert hmul using 1
    · ext k
      simp [f, mul_assoc]
    · rw [show (j+1 : ℝ) = ((j+1:ℕ):ℝ) by norm_cast, Real.rpow_natCast]
      dsimp [v]
      rw [div_pow]
      ring
  have hsum : Summable f := (summable_prod_of_nonneg hf0).mpr
    ⟨fun j => (hrow j).summable, by simpa only [funext (fun j => (hrow j).tsum_eq)] using hout'.summable⟩
  have hdiag : HasSum f (1/(1-v)^s-1) := by
    rw [← hout'.tsum_eq]
    have hinner : (fun j => ∑' k, f (j,k)) = fun j => riseCoeff s (j+1)*v^(j+1) :=
      funext fun j => (hrow j).tsum_eq
    rw [← hinner, ← hsum.tsum_prod]
    exact hsum.hasSum
  have h := sum_along_diagonals hdiag
  have htail : HasSum (fun n => PowerSeries.coeff (n+1) (incrementPS s d m)*z^(n+1))
      (1/(1-v)^s-1) := by
    refine h.congr_fun fun n => ?_
    simp only [incrementPS, PowerSeries.coeff_mk]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
    have he : j+(n-j)=n := by omega
    have hp : j+1+(n-j)=n+1 := by omega
    simp only [f, u, he, Nat.choose_symm hj', mul_pow]
    rw [← hp, pow_add]
    ring
  have hfull := (hasSum_nat_add_iff
    (f := fun n => PowerSeries.coeff n (incrementPS s d m)*z^n) 1).mp htail
  simpa [Evaluates, incrementPS, u, v] using hfull

end Birman

open Finset Function
open scoped BigOperators

namespace Birman

private theorem iter_cast (f : ℝ → ℝ) (n : ℕ) :
    D^[n] (fun m => f (m : ℝ)) = fun (m : ℕ) => (fwdDiff (1 : ℝ))^[n] f (m : ℝ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext m
    simp only [iterate_succ_apply', ih, fwdDiff, Nat.cast_add, Nat.cast_one]

private theorem power_degree (j : ℕ) : DiffDegree (fun m => (m : ℝ)^j) j j.factorial := by
  constructor
  · rw [iter_cast (fun x : ℝ => x^j) j, fwdDiff_iter_eq_factorial]
    rfl
  · rw [iter_cast (fun x : ℝ => x^j) (j+1),
      fwdDiff_iter_pow_eq_zero_of_lt (Nat.lt_succ_self j)]
    rfl

private theorem diff_power (j : ℕ) :
    D (fun m => (m : ℝ)^j) = ∑ i ∈ range j,
      (j.choose i : ℝ) • (fun m : ℕ => (m : ℝ)^i) := by
  ext m
  simp [fwdDiff, add_pow, Finset.sum_range_succ, Finset.sum_apply, smul_eq_mul, mul_comm]

private theorem power_nonnegative (j : ℕ) : NonnegativeDiff (fun m => (m : ℝ)^j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro k m
    cases k with
    | zero => exact pow_nonneg (Nat.cast_nonneg m) j
    | succ k =>
      rw [iterate_succ_apply, diff_power]
      exact NonnegativeDiff.sum (range j) _
        (fun i hi => NonnegativeDiff.smul (by positivity) (ih i (mem_range.mp hi))) k m

theorem DiffDegree.zero_of_gt {f : ℕ → ℝ} {k j : ℕ} {c : ℝ}
    (hf : DiffDegree f k c) (hj : k < j) : D^[j] f = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ j from hj)
  rw [Nat.add_comm, iterate_add_apply, hf.above]
  clear hj
  induction d with
  | zero => rfl
  | succ d ih => rw [iterate_succ_apply', ih]; ext; simp [fwdDiff]

private theorem DiffDegree.weaken {f : ℕ → ℝ} {k j : ℕ} {c : ℝ}
    (hf : DiffDegree f k c) (hj : k < j) : DiffDegree f j 0 :=
  ⟨hf.zero_of_gt hj, hf.zero_of_gt (by omega)⟩

def CoeffNonnegative (P : PowerSeries ℝ) : Prop :=
  ∀ n, 0 ≤ PowerSeries.coeff n P

theorem CoeffNonnegative.one : CoeffNonnegative 1 := by
  intro n
  rw [PowerSeries.coeff_one]
  split <;> positivity

theorem CoeffNonnegative.add {P Q : PowerSeries ℝ}
    (hp : CoeffNonnegative P) (hq : CoeffNonnegative Q) : CoeffNonnegative (P+Q) :=
  fun n => by rw [map_add]; exact add_nonneg (hp n) (hq n)

theorem CoeffNonnegative.mul {P Q : PowerSeries ℝ}
    (hp : CoeffNonnegative P) (hq : CoeffNonnegative Q) : CoeffNonnegative (P*Q) :=
  fun n => by rw [PowerSeries.coeff_mul]; exact sum_nonneg fun ij _ => mul_nonneg (hp ij.1) (hq ij.2)

theorem CoeffNonnegative.prod {ι : Type*} {I : Finset ι} {P : ι → PowerSeries ℝ}
    (h : ∀ i ∈ I, CoeffNonnegative (P i)) : CoeffNonnegative (∏ i ∈ I, P i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using CoeffNonnegative.one
  | @insert i I hi ih =>
    rw [prod_insert hi]
    exact (h i (mem_insert_self i I)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem increment_nonneg {s d : ℝ} (hs : 0 < s) (hd : 0 < d) (m : ℕ) :
    CoeffNonnegative (incrementPS s d m) := by
  intro n
  cases n with
  | zero => simp [incrementPS]
  | succ t =>
    simp only [incrementPS, PowerSeries.coeff_mk]
    refine sum_nonneg fun j _ => ?_
    have := (riseCoeff_pos hs (j+1)).le
    positivity

theorem ratio_nonneg {s d : ℝ} (hs : 0 < s) (hd : 0 < d) (m : ℕ) :
    CoeffNonnegative (ratioPS s d m) :=
  CoeffNonnegative.prod (fun i _ => CoeffNonnegative.one.add (increment_nonneg hs hd i))

private noncomputable def Q (s d : ℝ) (t : ℕ) (m : ℕ) : ℝ :=
  PowerSeries.coeff (t+1) (incrementPS s d m)

private theorem q_sum (s d : ℝ) (t : ℕ) :
    Q s d t = ∑ j ∈ range (t+1),
      (riseCoeff s (j+1) * d^(j+1) * (t.choose j : ℝ)) • (fun m : ℕ => (m : ℝ)^(t-j)) := by
  ext m
  rw [Finset.sum_apply]
  simp [Q, incrementPS, smul_eq_mul]

private theorem q_nonnegative {s d : ℝ} (hs : 0 < s) (hd : 0 < d) (t : ℕ) :
    NonnegativeDiff (Q s d t) := by
  rw [q_sum]
  apply NonnegativeDiff.sum
  intro j hj
  have := (riseCoeff_pos hs (j+1)).le
  exact NonnegativeDiff.smul (by positivity) (power_nonnegative (t-j))

private theorem q_degree (s d : ℝ) (t : ℕ) :
    DiffDegree (Q s d t) t (s*d*t.factorial) := by
  rw [q_sum]
  let c : ℕ → ℝ := fun j => if j=0 then s*d*t.factorial else 0
  have hsum : ∑ j ∈ range (t+1), c j = s*d*t.factorial := by simp [c]
  rw [← hsum]
  apply DiffDegree.sum
  intro j hj
  by_cases hz : j=0
  · subst j
    simpa [c] using (power_degree t).smul (v := s*d)
  · have hlt : t-j < t := by have := mem_range.mp hj; omega
    have hz' := ((power_degree (t-j)).weaken hlt).smul
      (v := riseCoeff s (j+1) * d^(j+1) * (t.choose j : ℝ))
    simpa [c, hz] using hz'

noncomputable def H (s d : ℝ) (t m : ℕ) : ℝ :=
  PowerSeries.coeff t (ratioPS s d m)

private theorem H_zero (s d : ℝ) : H s d 0 = fun _ => 1 := by
  ext m
  rw [H, PowerSeries.coeff_zero_eq_constantCoeff_apply, ratioPS, map_prod]
  simp only [map_add, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    incrementPS, PowerSeries.coeff_mk, add_zero, prod_const_one]

private theorem H_diff (s d : ℝ) (t : ℕ) :
    D (H s d (t+1)) = ∑ j ∈ range (t+1), H s d j * Q s d (t-j) := by
  ext m
  rw [Finset.sum_apply]
  simp only [fwdDiff, H, Q, Pi.mul_apply]
  have h : ratioPS s d (m+1) = ratioPS s d m * (1 + incrementPS s d m) :=
    prod_range_succ _ _
  rw [h, mul_add, mul_one, map_add, add_sub_cancel_left, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ]
  have htop : PowerSeries.coeff ((t+1)-(t+1)) (incrementPS s d m) = 0 := by
    simp [incrementPS]
  rw [htop, mul_zero, add_zero]
  refine sum_congr rfl fun j hj => ?_
  congr 1
  have : (t+1)-j = (t-j)+1 := by have := mem_range.mp hj; omega
  rw [this]

private theorem rising_succ (a : ℝ) (k : ℕ) :
    gammaBirmanRisingFactorial a (k+1) = gammaBirmanRisingFactorial a k * (a+k) :=
  prod_range_succ _ _

private theorem leading_sum (a : ℝ) (t : ℕ) :
    ∑ j ∈ range (t+1), (t.choose j : ℝ) * gammaBirmanRisingFactorial a j *
      (a * (t-j).factorial) = gammaBirmanRisingFactorial a (t+1) := by
  have hs : ∑ j ∈ range (t+1), (t.choose j : ℝ) * gammaBirmanRisingFactorial a j *
      (a * (t-j).factorial) =
      a * (t.factorial : ℝ) *
        ∑ j ∈ range (t+1), gammaBirmanRisingFactorial a j / (j.factorial : ℝ) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ t := by have := mem_range.mp hj; omega
    have hchoose : (t.choose j : ℝ)*(j.factorial : ℝ)*((t-j).factorial : ℝ) = t.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj'
    rw [← hchoose]
    field_simp
  have ht (k : ℕ) : a * (k.factorial : ℝ) *
      ∑ j ∈ range (k+1), gammaBirmanRisingFactorial a j / (j.factorial : ℝ) =
        gammaBirmanRisingFactorial a (k+1) := by
    induction k with
    | zero => simp [gammaBirmanRisingFactorial]
    | succ k ih =>
      rw [sum_range_succ, Nat.factorial_succ, Nat.cast_mul, mul_add]
      calc
        _ = ((k+1:ℕ):ℝ) * (a * (k.factorial:ℝ) *
            ∑ j ∈ range (k+1), gammaBirmanRisingFactorial a j / (j.factorial:ℝ)) +
            a * gammaBirmanRisingFactorial a (k+1) := by
              have hk : ((k+1:ℕ):ℝ) ≠ 0 := by positivity
              have hfac : (k.factorial:ℝ) ≠ 0 := by positivity
              field_simp
        _ = _ := by rw [ih, rising_succ a (k+1), Nat.cast_succ]; ring
  rw [hs, ht]

theorem H_nonnegative_and_degree {s d : ℝ} (hs : 0 < s) (hd : 0 < d) (t : ℕ) :
    NonnegativeDiff (H s d t) ∧ DiffDegree (H s d t) t (gammaBirmanRisingFactorial (s*d) t) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    cases t with
    | zero =>
      rw [H_zero]
      constructor
      · intro j m
        cases j with
        | zero => exact zero_le_one
        | succ k =>
          rw [iterate_succ_apply, show D (fun _ => (1 : ℝ)) = 0 by ext; simp]
          exact NonnegativeDiff.zero k m
      · constructor
        · simp [gammaBirmanRisingFactorial]
        · ext; simp
    | succ t =>
      have hb : NonnegativeDiff (D (H s d (t+1))) := by
        rw [H_diff]
        apply NonnegativeDiff.sum
        intro i hi
        exact (ih i (mem_range.mp hi)).1.mul (q_nonnegative hs hd _)
      have ht : DiffDegree (D (H s d (t+1))) t (gammaBirmanRisingFactorial (s*d) (t+1)) := by
        rw [H_diff, ← leading_sum (s*d) t]
        apply DiffDegree.sum
        intro j hj
        have hle : j ≤ t := by have := mem_range.mp hj; omega
        simpa only [Nat.add_sub_of_le hle] using
          (ih j (mem_range.mp hj)).2.mul (q_degree s d (t-j))
      constructor
      · intro k m
        cases k with
        | zero => exact ratio_nonneg hs hd m (t+1)
        | succ k => simpa only [iterate_succ_apply] using hb k m
      · constructor <;> rw [iterate_succ_apply]
        · exact ht.top
        · exact ht.above

end Birman

open Finset Function

namespace Birman

noncomputable def falling (x : ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ range k, (x - (i : ℝ))

theorem falling_succ (x : ℝ) (k : ℕ) : falling x (k+1) = falling x k * (x-k) := by
  exact prod_range_succ _ _

theorem gamma_falling (x : ℝ) (k : ℕ) (h : (k : ℝ) < x + 1) :
    Real.Gamma (x+1) = Real.Gamma (x + 1 - (k : ℝ)) * falling x k := by
  induction k with
  | zero => simp [falling]
  | succ k ih =>
      have hk : (k : ℝ) < x + 1 := by push_cast at h; linarith
      rw [ih hk, falling_succ, Nat.cast_succ]
      have hx : x - (k : ℝ) ≠ 0 := by push_cast at h; linarith
      rw [show x + 1 - (k : ℝ) = (x - (k : ℝ)) + 1 by ring, Real.Gamma_add_one hx]
      rw [show x + 1 - ((k : ℝ) + 1) = x - (k : ℝ) by ring]
      ring

theorem falling_pos (x : ℝ) (k : ℕ) (h : (k : ℝ) < x+1) : 0 < falling x k := by
  apply prod_pos
  intro i hi
  have hil : (i : ℝ) + 1 ≤ (k : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hi)
  linarith

noncomputable def blueFactor (s c z : ℝ) : ℝ := 1 / (1-c*z)^s

noncomputable def baseValue (s z : ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ range k, blueFactor s (i : ℝ) z

noncomputable def ratioValue (s d z : ℝ) (m : ℕ) : ℝ :=
  ∏ i ∈ range m, 1 / (1-d*z/(1-(i : ℝ)*z))^s

theorem falling_inv_rpow (s n : ℝ) (hn : 0 < n) (k : ℕ) (hk : (k : ℝ) < n+1) :
    (1 / falling n k)^s = (1/n)^((k : ℝ)*s) * baseValue s (1/n) k := by
  induction k with
  | zero => simp [falling, baseValue]
  | succ k ih =>
      have hk' : (k : ℝ) < n+1 := by push_cast at hk; linarith
      have hnk : 0 < n - (k : ℝ) := by push_cast at hk; linarith
      rw [falling_succ, ← one_div_mul_one_div, Real.mul_rpow (by
        exact one_div_nonneg.mpr (falling_pos n k hk').le) (one_div_nonneg.mpr hnk.le)]
      rw [ih hk', show baseValue s (1/n) (k+1) =
        baseValue s (1/n) k * blueFactor s (k:ℝ) (1/n) from prod_range_succ _ _,
        Nat.cast_succ, add_mul, one_mul,
        Real.rpow_add (one_div_pos.mpr hn)]
      have hbase : 0 < 1 - (k : ℝ)*(1/n) := by
        have : 1 - (k : ℝ)*(1/n) = (n - (k : ℝ))/n := by field_simp
        rw [this]
        positivity
      have hfactor : 1 / (n - (k : ℝ)) = (1/n) * (1/(1-(k : ℝ)*(1/n))) := by
        field_simp
      rw [hfactor, Real.mul_rpow (one_div_nonneg.mpr hn.le) (one_div_nonneg.mpr hbase.le),
        Real.div_rpow zero_le_one hbase.le, Real.one_rpow]
      unfold blueFactor
      ring

theorem falling_ratio_rpow (s d n : ℝ) (hd : 0 < d) (hn : 0 < n)
    (k : ℕ) (hk : (k : ℝ) < n-d+1) :
    (falling n k / falling (n-d) k)^s = ratioValue s d (1/n) k := by
  induction k with
  | zero => simp [falling, ratioValue]
  | succ k ih =>
      have hk' : (k : ℝ) < n-d+1 := by push_cast at hk; linarith
      have hu : (k : ℝ) < n+1 := by linarith
      have hnum : 0 < n-(k : ℝ) := by push_cast at hk; linarith
      have hden : 0 < n-d-(k : ℝ) := by push_cast at hk; linarith
      have hsplit : falling n (k+1) / falling (n-d) (k+1) =
          (falling n k / falling (n-d) k) * ((n-(k : ℝ))/(n-d-(k : ℝ))) := by
        rw [falling_succ, falling_succ, div_mul_div_comm]
      rw [hsplit, Real.mul_rpow (div_nonneg (falling_pos n k hu).le
        (falling_pos (n-d) k hk').le) (div_nonneg hnum.le hden.le), ih hk',
        show ratioValue s d (1/n) (k+1) = ratioValue s d (1/n) k *
          (1 / (1-d*(1/n)/(1-(k : ℝ)*(1/n)))^s) from prod_range_succ _ _]
      have hb : 1 - d*(1/n)/(1-(k : ℝ)*(1/n)) =
          (n-d-(k : ℝ))/(n-(k : ℝ)) := by
        field_simp
        ring
      rw [hb, Real.div_rpow hnum.le hden.le, Real.div_rpow hden.le hnum.le]
      simp

theorem gamma_fraction (n a : ℝ) (ℓ j : ℕ) (hl : (ℓ:ℝ) ≤ n)
    (ha : 0 < a) (ha1 : a < 1) (hj : j ≤ ℓ) :
    (Real.Gamma (n-ℓ+1) / Real.Gamma (n+a)) *
      (Real.Gamma (n-ℓ+j+a) / Real.Gamma (n-ℓ+j+1)) =
        (1 / falling n ℓ) * (falling n (ℓ-j) / falling (n-(1-a)) (ℓ-j)) := by
  let m := ℓ-j
  have hm' : (m : ℝ) = (ℓ : ℝ)-(j : ℝ) := Nat.cast_sub hj
  have hm : (m : ℝ) ≤ n := by rw [hm']; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hlp : (ℓ : ℝ) < n+1 := by linarith
  have hmp : (m : ℝ) < n+1 := by linarith
  have hmap : (m : ℝ) < n-(1-a)+1 := by linarith
  have ga (u : ℝ) (k : ℕ) (hk : (k : ℝ) < u+1) :
      Real.Gamma (u + 1 - (k : ℝ)) = Real.Gamma (u+1) / falling u k := by
    exact (eq_div_iff (falling_pos u k hk).ne').mpr (gamma_falling u k hk).symm
  have hl' : n-ℓ+1 = n+1-(ℓ:ℝ) := by ring
  have hm1 : n-ℓ+j+1 = n+1-(m:ℝ) := by rw [hm']; ring
  have hm2 : n-ℓ+j+a = (n-(1-a))+1-(m:ℝ) := by rw [hm']; ring
  have ha2 : n-(1-a)+1 = n+a := by ring
  rw [hl', hm1, hm2, ga n ℓ hlp, ga n m hmp, ga (n-(1-a)) m hmap, ha2]
  have hn0 : 0 ≤ n := le_trans (Nat.cast_nonneg ℓ) hl
  have g1 := (Real.Gamma_pos_of_pos (show 0 < n+1 by linarith)).ne'
  have g2 := (Real.Gamma_pos_of_pos (show 0 < n+a by linarith)).ne'
  have f1 := (falling_pos n ℓ hlp).ne'
  have f2 := (falling_pos n m hmp).ne'
  have f3 := (falling_pos (n-(1-a)) m hmap).ne'
  dsimp only [m] at f2 f3 ⊢
  field_simp [f1,f2,f3,g1,g2]

theorem gamma_weight_reduction (n ℓ : ℕ) (p : ℝ) (hl : 1 ≤ ℓ) (hn : ℓ ≤ n)
    (hp : 1 < p) :
    (n : ℝ)^((ℓ:ℝ)*p) * gammaBirmanWeight ℓ p n /
      (gammaBirmanRisingFactorial (1-1/p) ℓ)^p =
    (n : ℝ)^ℓ * ((baseValue (p-1) (1/(n:ℝ)) ℓ *
      (fwdDiff (1:ℕ) (G := ℝ))^[ℓ] (ratioValue (p-1) (1/p) (1/(n:ℝ))) 0) /
        gammaBirmanRisingFactorial (1-1/p) ℓ) := by
  let a : ℝ := 1-1/p
  let s : ℝ := p-1
  let d : ℝ := 1/p
  let C := gammaBirmanRisingFactorial a ℓ
  have hp0 : 0 < p := by linarith
  have hd : 0 < d := one_div_pos.mpr hp0
  have hd1 : d < 1 := (div_lt_one hp0).mpr hp
  have ha : 0 < a := by dsimp [a,d] at *; linarith
  have ha1 : a < 1 := by dsimp [a,d] at *; linarith
  have hda : 1-a=d := by dsimp [a,d]; ring
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0<n by omega)
  have hnl : (ℓ:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hC : 0 < C := prod_pos fun i _ => add_pos_of_pos_of_nonneg ha (by positivity)
  have hc : C^s / C^p = 1/C := by
    rw [show p = s+1 from by dsimp [s]; ring, Real.rpow_add hC, Real.rpow_one]
    have hc0 : C^s ≠ 0 := (Real.rpow_pos_of_pos hC s).ne'
    field_simp

  have hterm (j : ℕ) (hj : j ≤ ℓ) :
      (C * (Real.Gamma ((n:ℝ)-ℓ+1) / Real.Gamma ((n:ℝ)+a)))^s *
        (Real.Gamma ((n:ℝ)-ℓ+j+a) / Real.Gamma ((n:ℝ)-ℓ+j+1))^s =
      C^s * ((1/(n:ℝ))^((ℓ:ℝ)*s) *
        (baseValue s (1/(n:ℝ)) ℓ * ratioValue s d (1/(n:ℝ)) (ℓ-j))) := by
    have g1 : 0 ≤ Real.Gamma ((n:ℝ)-ℓ+1) / Real.Gamma ((n:ℝ)+a) :=
      div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
        (Real.Gamma_pos_of_pos (by linarith)).le
    have g2 : 0 ≤ Real.Gamma ((n:ℝ)-ℓ+j+a) / Real.Gamma ((n:ℝ)-ℓ+j+1) :=
      div_nonneg (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])).le
        (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])).le
    rw [Real.mul_rpow hC.le g1, mul_assoc, ← Real.mul_rpow g1 g2,
      gamma_fraction (n:ℝ) a ℓ j hnl ha ha1 hj, hda]
    have hm : ((ℓ-j:ℕ):ℝ) < (n:ℝ)-d+1 := by
      rw [Nat.cast_sub hj]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [Real.mul_rpow (one_div_nonneg.mpr (falling_pos (n:ℝ) ℓ (by linarith)).le)
        (div_nonneg (falling_pos (n:ℝ) (ℓ-j) (by linarith)).le
          (falling_pos ((n:ℝ)-d) (ℓ-j) hm).le),
      falling_inv_rpow s (n:ℝ) hn0 ℓ (by linarith),
      falling_ratio_rpow s d (n:ℝ) hd hn0 (ℓ-j) hm]
    ring

  have hweight : gammaBirmanWeight ℓ p n =
      C^s * ((1/(n:ℝ))^((ℓ:ℝ)*s) * (baseValue s (1/(n:ℝ)) ℓ *
      ∑ j ∈ range (ℓ+1), (-1:ℝ)^j * (ℓ.choose j : ℝ) *
        ratioValue s d (1/(n:ℝ)) (ℓ-j))) := by
    unfold gammaBirmanWeight
    change (C * (Real.Gamma ((n:ℝ)-ℓ+1) / Real.Gamma ((n:ℝ)+a)))^s *
        (∑ j ∈ range (ℓ+1), (-1:ℝ)^j * (ℓ.choose j : ℝ) *
          (Real.Gamma ((n:ℝ)-ℓ+j+a) / Real.Gamma ((n:ℝ)-ℓ+j+1))^s) = _
    simp_rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [show _ * ((-1:ℝ)^j * (ℓ.choose j:ℝ) * _) =
      ((-1:ℝ)^j * (ℓ.choose j:ℝ)) *
      ((C * (Real.Gamma ((n:ℝ)-ℓ+1) / Real.Gamma ((n:ℝ)+a)))^s *
          (Real.Gamma ((n:ℝ)-ℓ+j+a) / Real.Gamma ((n:ℝ)-ℓ+j+1))^s) by ring,
      hterm j (Nat.le_of_lt_succ (mem_range.mp hj))]
    ring

  have hsum :
      (∑ j ∈ range (ℓ+1), (-1:ℝ)^j * (ℓ.choose j : ℝ) *
        ratioValue s d (1/(n:ℝ)) (ℓ-j)) =
        (fwdDiff (1:ℕ) (G := ℝ))^[ℓ] (ratioValue s d (1/(n:ℝ))) 0 := by
    rw [← sum_range_reflect]
    rw [fwdDiff_iter_eq_sum_shift]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ ℓ := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [show ℓ+1-1-j = ℓ-j by omega, Nat.sub_sub_self hj', Nat.choose_symm hj']
    simp [zsmul_eq_mul]

  rw [hweight, hsum]
  change _ / C^p = _
  have hpow : (n:ℝ)^((ℓ:ℝ)*p) * (1/(n:ℝ))^((ℓ:ℝ)*s) = (n:ℝ)^ℓ := by
    rw [Real.div_rpow zero_le_one hn0.le, Real.one_rpow, one_div,
      ← Real.rpow_neg hn0.le, ← Real.rpow_add hn0,
      show (ℓ:ℝ)*p + -((ℓ:ℝ)*s) = ℓ by dsimp [s]; ring, Real.rpow_natCast]
  calc
    _ = ((n:ℝ)^((ℓ:ℝ)*p) * (1/(n:ℝ))^((ℓ:ℝ)*s)) *
      ((C^s/C^p) * (baseValue s (1/(n:ℝ)) ℓ *
        (fwdDiff (1:ℕ) (G := ℝ))^[ℓ] (ratioValue s d (1/(n:ℝ))) 0)) := by ring
    _ = _ := by
      rw [hpow, hc]
      ring

end Birman

open Finset Function
open scoped BigOperators

namespace Birman

noncomputable def basePS (s : ℝ) (ℓ : ℕ) : PowerSeries ℝ :=
  ∏ j ∈ range ℓ, binomialPS s (j:ℝ)

abbrev SD := fwdDiff (1 : ℕ) (G := PowerSeries ℝ)

noncomputable def diffRatio (s d : ℝ) (ℓ : ℕ) : PowerSeries ℝ :=
  SD^[ℓ] (ratioPS s d) 0

noncomputable def numeratorPS (s d : ℝ) (ℓ : ℕ) : PowerSeries ℝ :=
  basePS s ℓ * diffRatio s d ℓ

theorem coeff_diffRatio_general (s d : ℝ) (t k m : ℕ) :
    PowerSeries.coeff t (SD^[k] (ratioPS s d) m) = D^[k] (H s d t) m := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih => simp only [iterate_succ_apply', fwdDiff, map_sub, ih]

theorem diffRatio_nonneg {s d : ℝ} (hs : 0<s) (hd : 0<d) (ℓ : ℕ) :
    CoeffNonnegative (diffRatio s d ℓ) := fun n => by
  rw [diffRatio, coeff_diffRatio_general]
  exact (H_nonnegative_and_degree hs hd n).1 ℓ 0

theorem diffRatio_coeff_eq_zero {s d : ℝ} (hs : 0<s) (hd : 0<d) {n ℓ : ℕ} (h : n<ℓ) :
    PowerSeries.coeff n (diffRatio s d ℓ) = 0 := by
  rw [diffRatio, coeff_diffRatio_general]
  exact congrFun ((H_nonnegative_and_degree hs hd n).2.zero_of_gt h) 0

theorem diffRatio_coeff_top {s d : ℝ} (hs : 0<s) (hd : 0<d) (ℓ : ℕ) :
    PowerSeries.coeff ℓ (diffRatio s d ℓ) = gammaBirmanRisingFactorial (s*d) ℓ := by
  rw [diffRatio, coeff_diffRatio_general]
  exact congrFun (H_nonnegative_and_degree hs hd ℓ).2.top 0

theorem basePS_nonneg {s : ℝ} (hs : 0<s) (ℓ : ℕ) : CoeffNonnegative (basePS s ℓ) :=
  CoeffNonnegative.prod fun i _ n => by
    have := (riseCoeff_pos hs n).le
    simp only [binomialPS, PowerSeries.coeff_mk]
    positivity

theorem basePS_coeff_zero (s : ℝ) (ℓ : ℕ) : PowerSeries.coeff 0 (basePS s ℓ) = 1 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply, basePS, map_prod, binomialPS,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem basePS_pos {s : ℝ} (hs : 0<s) {ℓ : ℕ} (hℓ : 2≤ℓ) (n : ℕ) :
    0 < PowerSeries.coeff n (basePS s ℓ) := by
  let R : PowerSeries ℝ := ∏ j ∈ (range ℓ).erase 1, binomialPS s (j:ℝ)
  have hR : CoeffNonnegative R := CoeffNonnegative.prod fun i _ t => by
    have := (riseCoeff_pos hs t).le
    simp only [binomialPS, PowerSeries.coeff_mk]
    positivity
  have hR0 : PowerSeries.coeff 0 R = 1 := by
    simp [R, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_prod, binomialPS]
  have hsplit : basePS s ℓ = R * binomialPS s 1 := by
    unfold basePS R
    simpa only [Nat.cast_one] using
      (prod_erase_mul (range ℓ) (fun j : ℕ => binomialPS s (j:ℝ))
        (mem_range.mpr (by omega : 1<ℓ))).symm
  rw [hsplit, PowerSeries.coeff_mul]
  have hle := single_le_sum
    (f := fun ij : ℕ × ℕ => PowerSeries.coeff ij.1 R * PowerSeries.coeff ij.2 (binomialPS s 1))
    (s := Finset.HasAntidiagonal.antidiagonal n)
    (fun ij _ => mul_nonneg (hR _) (by simpa [binomialPS] using (riseCoeff_pos hs ij.2).le))
    (show (0,n) ∈ Finset.HasAntidiagonal.antidiagonal n by simp)
  have hp : 0 < PowerSeries.coeff 0 R * PowerSeries.coeff n (binomialPS s 1) := by
    simpa [hR0, binomialPS] using riseCoeff_pos hs n
  exact lt_of_lt_of_le hp hle

theorem numerator_low {s d : ℝ} (hs : 0<s) (hd : 0<d) {n ℓ : ℕ} (h : n<ℓ) :
    PowerSeries.coeff n (numeratorPS s d ℓ) = 0 := by
  rw [numeratorPS, PowerSeries.coeff_mul]
  exact sum_eq_zero fun ij hij => by
    rw [diffRatio_coeff_eq_zero hs hd (by
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      omega), mul_zero]

theorem numerator_top {s d : ℝ} (hs : 0<s) (hd : 0<d) (ℓ : ℕ) :
    PowerSeries.coeff ℓ (numeratorPS s d ℓ) = gammaBirmanRisingFactorial (s*d) ℓ := by
  rw [numeratorPS, PowerSeries.coeff_mul]
  rw [sum_eq_single (0,ℓ)]
  · rw [basePS_coeff_zero, diffRatio_coeff_top hs hd, one_mul]
  · intro ij hij hne
    rw [diffRatio_coeff_eq_zero hs hd (by
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      have hne' : ij.1 ≠ 0 := by
        intro he
        apply hne
        exact Prod.ext he (by omega)
      omega), mul_zero]
  · simp

theorem numerator_pos {s d : ℝ} (hs : 0<s) (hd : 0<d)
    {ℓ n : ℕ} (hℓ : 1≤ℓ) (hn : ℓ<n) :
    0 < PowerSeries.coeff n (numeratorPS s d ℓ) := by
  by_cases hsmall : ℓ=1
  · subst ℓ
    have hbase : basePS s 1 = 1 := by
      ext i
      cases i <;> simp [basePS, binomialPS, PowerSeries.coeff_one]
    have hdiff : diffRatio s d 1 = incrementPS s d 0 := by
      simp [diffRatio, fwdDiff, ratioPS]
    rw [numeratorPS, hbase, one_mul, hdiff]
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    simp only [incrementPS, PowerSeries.coeff_mk]
    have hbound := single_le_sum
      (f := fun j => riseCoeff s (j+1)*d^(j+1)*(t.choose j : ℝ)*(0:ℝ)^(t-j))
      (s := range (t+1))
      (fun j _ => by
        have := (riseCoeff_pos hs (j+1)).le
        positivity)
      (mem_range.mpr (Nat.lt_succ_self t))
    have hpositive : 0 < riseCoeff s (t+1)*d^(t+1)*(t.choose t : ℝ)*(0:ℝ)^(t-t) := by
      simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one]
      exact mul_pos (riseCoeff_pos hs _) (pow_pos hd _)
    simpa using lt_of_lt_of_le hpositive hbound
  · have hℓ' : 2≤ℓ := by omega
    rw [numeratorPS, PowerSeries.coeff_mul]
    have hmem : (n-ℓ,ℓ) ∈ Finset.HasAntidiagonal.antidiagonal n := by
      simp [Nat.sub_add_cancel hn.le]
    have he := single_le_sum
      (f := fun ij : ℕ × ℕ => PowerSeries.coeff ij.1 (basePS s ℓ) *
        PowerSeries.coeff ij.2 (diffRatio s d ℓ))
      (fun ij _ => mul_nonneg (basePS_nonneg hs ℓ _) (diffRatio_nonneg hs hd ℓ _)) hmem
    have hh : 0 < gammaBirmanRisingFactorial (s*d) ℓ := prod_pos fun i _ => by positivity
    have hp : 0 < PowerSeries.coeff (n-ℓ) (basePS s ℓ) *
        PowerSeries.coeff ℓ (diffRatio s d ℓ) := by
      rw [diffRatio_coeff_top hs hd]
      exact mul_pos (basePS_pos hs hℓ' _) hh
    exact lt_of_lt_of_le hp he

theorem basePS_eval {s z : ℝ} (hs : 0<s) (hz : 0≤z) (ℓ : ℕ)
    (hb : ∀ j < ℓ, (j:ℝ)*z < 1) : Evaluates (basePS s ℓ) z (baseValue s z ℓ) := by
  induction ℓ with
  | zero => simpa [basePS, baseValue] using (Evaluates.one (z := z))
  | succ k ih =>
    rw [show basePS s (k+1) = basePS s k * binomialPS s (k:ℝ) from prod_range_succ _ _,
      show baseValue s z (k+1) = baseValue s z k * blueFactor s (k:ℝ) z from prod_range_succ _ _]
    have hb0 : 0 ≤ (k:ℝ)*z := by positivity
    exact (ih (fun j hj => hb j (by omega))).mul_of_nonneg
      (binomialPS_eval s k z (by rw [abs_of_nonneg hb0]; exact hb k (by omega)))
      (basePS_nonneg hs k)
      (fun i => by simp [binomialPS]; exact mul_nonneg (riseCoeff_pos hs i).le (pow_nonneg (by positivity) i))
      hz

theorem ratioPS_eval {s d z : ℝ} (hs : 0<s) (hd : 0<d) (hz : 0≤z) (m : ℕ)
    (hb : ∀ j < m, ((j:ℝ)+d)*z < 1) : Evaluates (ratioPS s d m) z (ratioValue s d z m) := by
  induction m with
  | zero => simpa [ratioPS, ratioValue] using (Evaluates.one (z := z))
  | succ k ih =>
    rw [show ratioPS s d (k+1) = ratioPS s d k * (1+incrementPS s d k) from prod_range_succ _ _,
      show ratioValue s d z (k+1) = ratioValue s d z k *
        (1/(1-d*z/(1-(k:ℝ)*z))^s) from prod_range_succ _ _]
    have hf := Evaluates.one.add (incrementPS_eval s d z k hs hd hz (hb k (by omega)))
    rw [show (1:ℝ) + (1/(1-d*z/(1-(k:ℝ)*z))^s-1) =
        1/(1-d*z/(1-(k:ℝ)*z))^s by ring] at hf
    exact (ih (fun j hj => hb j (by omega))).mul_of_nonneg hf (ratio_nonneg hs hd k)
      (CoeffNonnegative.one.add (increment_nonneg hs hd k)) hz

theorem eval_diff_iter {s d z : ℝ} (hs : 0<s) (hd : 0<d) (hz : 0≤z) (N : ℕ)
    (hb : ∀ j < N, ((j:ℝ)+d)*z < 1) (k m : ℕ) (hm : k+m ≤ N) :
    Evaluates (SD^[k] (ratioPS s d) m) z (D^[k] (ratioValue s d z) m) := by
  induction k generalizing m with
  | zero => exact ratioPS_eval hs hd hz m (fun j hj => hb j (by omega))
  | succ k ih =>
    simp only [iterate_succ_apply', fwdDiff]
    exact (ih (m+1) (by omega)).sub (ih m (by omega))

end Birman
