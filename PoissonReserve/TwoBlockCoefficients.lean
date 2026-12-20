module

public import PoissonReserve.TwoBlockGeometry
public import PoissonReserve.SmallCoefficientBounds
public import PoissonReserve.PhysicalCompression


@[expose] public section

noncomputable section
open scoped BigOperators
namespace PoissonReserve.R019
open R018

variable {E B : Type*} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]

theorem redirection_two_block_degree_three (net : RedirectionIncidence E B)
    (hs : Fintype.card B=2) (h : ℝ) (h0 : 0≤h) (h1 : h≤1)
    (w : E→ℝ) (hw : ∀e,0≤w e) :
    6*arrayCoefficient (redirectionInclusion net h) w 3 ≤
      (27/32)*(((3+h)/18)*(∑e,w e))^3 := by
  have hsum0 : 0≤∑e,w e := Finset.sum_nonneg (fun e _ => hw e)
  have hr := compatible_support_rank net.source net.column net.columnInjective
  rw [hs] at hr
  by_cases hc : Fintype.card E≤3
  · have hh := array_degree_three_card_le_three (redirectionInclusion net h) w ((3+h)/18)
      (by positivity) hw hc (two_block_triple_inclusion net hs h h0 h1)
    exact hh.trans (mul_le_mul_of_nonneg_right (by norm_num : (9/16:ℝ)≤27/32)
      (by positivity : 0≤(((3+h)/18)*(∑e,w e))^3))
  · have hcard : Fintype.card E=4 := by omega
    obtain ⟨a,b,e,f,hae,hbf,hsab,hse,hsf,hpa,hpb,hU⟩ := two_block_four_layout net hs hcard
    have hwa := hw a
    have hwb := hw b
    have hwe := hw e
    have hwf := hw f
    have hab : a≠b := by intro hab; exact hsab (congrArg net.source hab)
    have haf : a≠f := by intro haf; exact hsab ((congrArg net.source haf).trans hsf)
    have hbe : b≠e := by intro hbe; exact hsab (hse.symm.trans (congrArg net.source hbe.symm))
    have hef : e≠f := by intro hef; exact hsab (hse.symm.trans ((congrArg net.source hef).trans hsf))
    have h₁ := two_block_private_triple_inclusion net hs h h0 h1 a b e hae hse hsab hpb
    have h₂ : redirectionInclusion net h {a,b,f}≤(27/16)*((3+h)/18)^3 := by
      simpa only [Finset.insert_comm b a] using
        two_block_private_triple_inclusion net hs h h0 h1 b a f hbf hsf hsab.symm hpa
    have h₃ := two_block_triple_inclusion net hs h h0 h1 {a,e,f} (by simp [hae,haf,hef])
    have h₄ := two_block_triple_inclusion net hs h h0 h1 {b,e,f} (by simp [hbe,hbf,hef])
    have hm₁ := mul_le_mul_of_nonneg_right h₁ (show 0≤w a*w b*w e by positivity)
    have hm₂ := mul_le_mul_of_nonneg_right h₂ (show 0≤w a*w b*w f by positivity)
    have hm₃ := mul_le_mul_of_nonneg_right h₃ (show 0≤w a*w e*w f by positivity)
    have hm₄ := mul_le_mul_of_nonneg_right h₄ (show 0≤w b*w e*w f by positivity)
    have hsum : (∑x,w x)=w a+w b+w e+w f := by
      rw [hU]
      simp [hab,hae,haf,hbe,hbf,hef,add_assoc]
    have hh := two_block_degree_three_homogeneous (w a) (w b) (w e) (w f) (hw a) (hw b) (hw e) (hw f)
    have hhh := mul_le_mul_of_nonneg_left hh (show 0≤((3+h)/18)^3 by positivity)
    rw [arrayCoefficient_three_four_expansion _ w a b e f hab hae haf hbe hbf hef hU,hsum]
    nlinarith

theorem redirection_two_block_degree_four (net : RedirectionIncidence E B)
    (hs : Fintype.card B=2) (h : ℝ) (h0 : 0≤h) (h1 : h≤1)
    (w : E→ℝ) (hw : ∀e,0≤w e) :
    24*arrayCoefficient (redirectionInclusion net h) w 4 ≤
      (243/512)*(((3+h)/18)*(∑e,w e))^4 := by
  have hsum0 : 0≤∑e,w e := Finset.sum_nonneg (fun e _ => hw e)
  have hr := compatible_support_rank net.source net.column net.columnInjective
  rw [hs] at hr
  by_cases hc : Fintype.card E<4
  · rw [arrayCoefficient_above_rank _ _ 4 hc,mul_zero]
    positivity
  · have hcard : Fintype.card E=4 := by omega
    obtain ⟨a,b,e,f,hae,hbf,hsab,hse,hsf,_hpa,_hpb,hU⟩ := two_block_four_layout net hs hcard
    have hwa := hw a
    have hwb := hw b
    have hwe := hw e
    have hwf := hw f
    have hab : a≠b := by intro hab; exact hsab (congrArg net.source hab)
    have haf : a≠f := by intro haf; exact hsab ((congrArg net.source haf).trans hsf)
    have hbe : b≠e := by intro hbe; exact hsab (hse.symm.trans (congrArg net.source hbe.symm))
    have hef : e≠f := by intro hef; exact hsab (hse.symm.trans ((congrArg net.source hef).trans hsf))
    have hq := two_block_quadruple_inclusion net hs h h0 h1 {a,b,e,f} (by simp [hab,hae,haf,hbe,hbf,hef])
    have hmul := mul_le_mul_of_nonneg_right hq (show 0≤w a*w b*w e*w f by positivity)
    have hsum : (∑x,w x)=w a+w b+w e+w f := by
      rw [hU]
      simp [hab,hae,haf,hbe,hbf,hef,add_assoc]
    have hh := two_block_degree_four_homogeneous (w a) (w b) (w e) (w f) (hw a) (hw b) (hw e) (hw f)
    have hhh := mul_le_mul_of_nonneg_left hh (show 0≤((3+h)/18)^4 by positivity)
    rw [arrayCoefficient_four_four_expansion _ w a b e f hab hae haf hbe hbf hef hU,hsum]
    nlinarith

end PoissonReserve.R019
