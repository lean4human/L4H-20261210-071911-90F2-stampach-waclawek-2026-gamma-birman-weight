import Target
import BirmanWeight

open Finset Function
open scoped BigOperators

theorem wishpool_solution : wishpool_target_prop := by
  intro ℓ hℓ p hp
  let s : ℝ := p-1
  let d : ℝ := 1/p
  let C := gammaBirmanRisingFactorial (s*d) ℓ
  let P := Birman.numeratorPS s d ℓ
  have hp0 : 0<p := by linarith
  have hs : 0<s := by dsimp [s]; linarith
  have hd : 0<d := one_div_pos.mpr hp0
  have hd1 : d<1 := (div_lt_one hp0).mpr hp
  have hC : 0<C := prod_pos fun i _ => by positivity
  have hsd : s*d=1-1/p := by dsimp [s,d]; field_simp
  refine ⟨fun k => PowerSeries.coeff (ℓ+1+k) P / C,
    fun k => div_pos (Birman.numerator_pos hs hd hℓ (by omega)) hC, ?_⟩
  intro n hn
  let z : ℝ := 1/(n:ℝ)
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hz : 0≤z := (one_div_pos.mpr hn0).le
  have hnl : (ℓ:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hb : ∀ j : ℕ, j<ℓ → ((j:ℝ)+d)*z < 1 := by
    intro j hj
    have hj' : (j:ℝ)+1 ≤ (ℓ:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
    change ((j:ℝ)+d)*(1/(n:ℝ)) < 1
    rw [mul_one_div]
    exact (div_lt_one hn0).mpr (by linarith)
  have hb' (j : ℕ) (hj : j<ℓ) : (j:ℝ)*z < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) hz) (hb j hj)
  have hbase := Birman.basePS_eval hs hz ℓ hb'
  have hdiff := Birman.eval_diff_iter hs hd hz ℓ hb ℓ 0 (by simp)
  have he : Birman.Evaluates P z (Birman.baseValue s z ℓ *
      Birman.D^[ℓ] (Birman.ratioValue s d z) 0) :=
    hbase.mul_of_nonneg hdiff (Birman.basePS_nonneg hs ℓ) (Birman.diffRatio_nonneg hs hd ℓ) hz
  have hprefix : ∑ i ∈ range (ℓ+1), PowerSeries.coeff i P * z^i = C*z^ℓ := by
    rw [sum_range_succ, sum_eq_zero (fun i hi => by
      rw [Birman.numerator_low hs hd (mem_range.mp hi), zero_mul])]
    rw [zero_add, Birman.numerator_top hs hd]
  have htail : HasSum (fun k => PowerSeries.coeff (ℓ+1+k) P * z^(ℓ+1+k))
      (Birman.baseValue s z ℓ * Birman.D^[ℓ] (Birman.ratioValue s d z) 0 - C*z^ℓ) := by
    simp_rw [Nat.add_comm (ℓ+1) _]
    apply (hasSum_nat_add_iff (f := fun n => PowerSeries.coeff n P * z^n) (ℓ+1)).mpr
    rwa [hprefix, sub_add_cancel]
  have hscaled := htail.mul_left ((n:ℝ)^ℓ / C)
  have hcoeff (k : ℕ) :
      ((n:ℝ)^ℓ / C) * (PowerSeries.coeff (ℓ+1+k) P * z^(ℓ+1+k)) =
      (PowerSeries.coeff (ℓ+1+k) P / C) / (n:ℝ)^(k+1) := by
    rw [show ℓ+1+k = ℓ+(k+1) by omega, pow_add]
    simp only [z, one_div, inv_pow]
    field_simp
  simp_rw [hcoeff] at hscaled
  have hunit : ((n:ℝ)^ℓ/C)*(C*z^ℓ)=1 := by
    simp only [z, one_div, inv_pow]
    field_simp
  rw [mul_sub, hunit] at hscaled
  rw [Birman.gamma_weight_reduction n ℓ p hℓ hn hp]
  change HasSum _ ((n:ℝ)^ℓ * (_ / gammaBirmanRisingFactorial (1-1/p) ℓ)-1)
  convert hscaled using 1
  rw [← hsd]
  change (n:ℝ)^ℓ * (_ / C) - 1 = ((n:ℝ)^ℓ / C) * _ - 1
  ring
