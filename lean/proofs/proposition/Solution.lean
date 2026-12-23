import Target
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
open scoped Topology

theorem wishpool_solution : wishpool_target_prop := by
  let a : ℝ := Real.sqrt (Real.sqrt 2)
  have aPos : 0 < a := by dsimp [a]; positivity
  have aSq : a^2 = Real.sqrt 2 := Real.sq_sqrt (by positivity)
  have aPow : a^4 = 2 := by rw [show a^4 = (a^2)^2 by ring, aSq, Real.sq_sqrt (by norm_num)]
  have sqrtGrowth : Tendsto Real.sqrt atTop atTop := Real.tendsto_sqrt_atTop
  have inv : Tendsto (fun x : ℝ => (Real.sqrt x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp sqrtGrowth
  have invsq := inv.pow 2
  have first : Tendsto (fun x : ℝ => Real.sqrt (1+((Real.sqrt x)⁻¹)^2)) atTop (𝓝 1) := by
    have inner := (tendsto_const_nhds (x := (1:ℝ))).add invsq
    have t := Real.continuous_sqrt.continuousAt.tendsto.comp inner
    change Tendsto (fun x : ℝ => Real.sqrt (1+((Real.sqrt x)⁻¹)^2))
      atTop (𝓝 (Real.sqrt (1+(0:ℝ)^2))) at t
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0), add_zero, Real.sqrt_one] using t
  have second : Tendsto (fun x : ℝ => Real.sqrt (1-a^3*(Real.sqrt x)⁻¹)) atTop (𝓝 1) := by
    have inner := (tendsto_const_nhds (x := (1:ℝ))).sub (inv.const_mul (a^3))
    have t := Real.continuous_sqrt.continuousAt.tendsto.comp inner
    change Tendsto (fun x : ℝ => Real.sqrt (1-a^3*(Real.sqrt x)⁻¹))
      atTop (𝓝 (Real.sqrt (1-a^3*(0:ℝ)))) at t
    simpa only [mul_zero, sub_zero, Real.sqrt_one] using t
  have num : Tendsto (fun x : ℝ => a*((Real.sqrt x)⁻¹+a^3)) atTop (𝓝 2) := by
    have t := (inv.add_const (a^3)).const_mul a
    have eq : a*(0+a^3) = 2 := by rw [zero_add, show a*a^3 = a^4 by ring, aPow]
    rwa [eq] at t
  have denom := first.add second
  have quotientLimit := num.div denom (by norm_num : (1:ℝ)+1 ≠ 0)
  have limit : Tendsto (fun x : ℝ => a*((Real.sqrt x)⁻¹+a^3) /
      (Real.sqrt (1+((Real.sqrt x)⁻¹)^2) + Real.sqrt (1-a^3*(Real.sqrt x)⁻¹))) atTop (𝓝 1) := by
    change Tendsto (fun x : ℝ => a*((Real.sqrt x)⁻¹+a^3) /
      (Real.sqrt (1+((Real.sqrt x)⁻¹)^2) + Real.sqrt (1-a^3*(Real.sqrt x)⁻¹)))
      atTop (𝓝 (2/((1:ℝ)+1))) at quotientLimit
    convert quotientLimit using 1
    norm_num
  apply limit.congr'
  filter_upwards [sqrtGrowth.eventually_ge_atTop (a^3+1)] with x hx
  have rootPos : 0 < Real.sqrt x := lt_of_lt_of_le (by positivity : 0 < a^3+1) hx
  have xPos : 0 < x := (Real.sqrt_pos).mp rootPos
  have rootSq : (Real.sqrt x)^2 = x := Real.sq_sqrt xPos.le
  have comp : cestnikProfile (cestnikProfile x)^2 = a^3 * Real.sqrt x := by
    change (a * Real.sqrt (a * Real.sqrt x))^2 = _
    rw [mul_pow,Real.sq_sqrt (show 0 ≤ a*Real.sqrt x from mul_nonneg aPos.le rootPos.le)]
    ring
  have subNonneg : 0 ≤ x-a^3*Real.sqrt x := by
    nlinarith [mul_nonneg (show 0 ≤ Real.sqrt x - a^3 by linarith) rootPos.le]
  have eq₁ : x+1 = x*(1+((Real.sqrt x)⁻¹)^2) := by
    calc
      _ = (Real.sqrt x)^2 + 1 := by rw [rootSq]
      _ = (Real.sqrt x)^2*(1+((Real.sqrt x)⁻¹)^2) := by field_simp [rootPos.ne']
      _ = _ := by rw [rootSq]
  have eq₂ : x-a^3*Real.sqrt x = x*(1-a^3*(Real.sqrt x)⁻¹) := by
    calc
      _ = (Real.sqrt x)^2 - a^3*Real.sqrt x := by rw [rootSq]
      _ = (Real.sqrt x)^2*(1-a^3*(Real.sqrt x)⁻¹) := by field_simp [rootPos.ne']
      _ = _ := by rw [rootSq]
  let u := Real.sqrt (1+((Real.sqrt x)⁻¹)^2)
  let v := Real.sqrt (1-a^3*(Real.sqrt x)⁻¹)
  have upos : 0 < u := by dsimp [u]; positivity
  have vnon : 0 ≤ v := Real.sqrt_nonneg _
  have denomPos : 0 < u+v := add_pos_of_pos_of_nonneg upos vnon
  have firstRoot : Real.sqrt (x+1) = Real.sqrt x * u := by
    rw [eq₁, Real.sqrt_mul xPos.le]
  have secondRoot : Real.sqrt (x-a^3*Real.sqrt x) = Real.sqrt x * v := by
    rw [eq₂, Real.sqrt_mul xPos.le]
  have uSq : u^2 = 1+((Real.sqrt x)⁻¹)^2 := Real.sq_sqrt (by positivity)
  have vSq : v^2 = 1-a^3*(Real.sqrt x)⁻¹ := by
    apply Real.sq_sqrt
    have h : a^3 ≤ Real.sqrt x := by linarith
    exact sub_nonneg.mpr ((mul_inv_le_iff₀ rootPos).2 (by simpa using h))
  change a*((Real.sqrt x)⁻¹+a^3)/(u+v) =
    cestnikProfile (x+1)-cestnikProfile (x-cestnikProfile (cestnikProfile x)^2)
  rw [comp]
  change _ = a*Real.sqrt (x+1)-a*Real.sqrt (x-a^3*Real.sqrt x)
  rw [firstRoot,secondRoot]
  apply (div_eq_iff denomPos.ne').2
  calc
    a*((Real.sqrt x)⁻¹+a^3) =
      a*Real.sqrt x*(u^2-v^2) := by
        rw [uSq,vSq]
        field_simp [rootPos.ne']
        ring
    _ = (a*(Real.sqrt x*u)-a*(Real.sqrt x*v))*(u+v) := by ring
