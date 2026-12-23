import TorusFiveChordTables
namespace Torus.Chord
open Polynomial Finset
open scoped Classical
variable {p a b k t n m : ℕ} [Fact p.Prime]
noncomputable section
local notation "F" => ZMod p
local notation "P" => Polynomial (ZMod p)

variable {D:Polynomial (ZMod p)} {A B:Fin b → Polynomial (ZMod p)}

def Oblique (D:P) : Prop := ∀ U V:P, ∀ c:F, D*U^2=C c*V^2 → U=0

theorem Oblique.ne (o:Oblique D) : D≠0 := by
  intro e
  have h : (1:P)=0 := o 1 0 0 (by simp [e])
  simp at h

theorem freeze (x:F) (Q:P) : (X-C x)^p ∣ Q^p-C (eval x Q) := by
  have t:=pow_dvd_pow_of_dvd (X_sub_C_dvd_sub_C_eval (a:=x) (p:=Q)) p
  rw [sub_pow_char Q,←map_pow,ZMod.pow_card] at t
  exact t

theorem freeze_sum (x:F) (A:Fin b → P) : (X-C x)^p ∣ foldAt A (X^p)-foldAt A (C x) := by
  rw [foldAt,foldAt,←sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [←mul_sub,sub_pow_char X,←map_pow,ZMod.pow_card]
  exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow _ _ _) _

theorem zero_fold (ha:Small A a) (lt:a<p) (hb:b<p) (e:foldAt A (X^p)=0) : A=0 := by
  apply flat_zero _ hb
  intro x
  have d:=freeze_sum x A
  rw [e,zero_sub,dvd_neg] at d
  apply eq_zero_of_dvd_of_natDegree_lt d
  rw [natDegree_pow,natDegree_X_sub_C,mul_one]
  exact (ha.bound (C x)).trans_lt (by simpa using lt)

theorem frozen_rule (ha:Small A a) (hb:Small B a) (hd:D.natDegree≤4)
    (room:2*a+4<p) (h:D*foldAt A (X^p)^2=D^p*foldAt B (X^p)^2) (x:F) :
    D*foldAt A (C x)^2=C (eval x D)*foldAt B (C x)^2 := by
  apply sub_eq_zero.mp
  refine eq_zero_of_dvd_of_natDegree_lt (p:=(X-C x)^p) ?_ ?_
  · let J:=Ideal.span ({(X-C x)^p}:Set P)
    let f:=Ideal.Quotient.mk J
    have same (U V:P) (g:(X-C x)^p ∣ U-V) : f U=f V :=
      Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr g)
    have z:=congrArg f h
    rw [map_mul,map_mul,map_pow _ _ 2,map_pow _ _ 2,same _ _ (freeze x D),
      same _ _ (freeze_sum x A),same _ _ (freeze_sum x B)] at z
    apply Ideal.mem_span_singleton.mp
    apply (Ideal.Quotient.eq (I:=J)).mp
    rw [map_mul,map_mul,map_pow,map_pow]
    exact z
  rw [natDegree_pow,natDegree_X_sub_C,mul_one]
  have u:=(ha.bound (C x))
  have v:=(hb.bound (C x))
  simp only [natDegree_C,mul_zero,add_zero] at u v
  apply (natDegree_sub_le _ _).trans_lt
  apply max_lt
  · apply natDegree_mul_le.trans_lt
    rw [natDegree_pow];omega
  · apply (natDegree_C_mul_le _ _).trans_lt
    rw [natDegree_pow];omega

#print axioms frozen_rule
end
end Torus.Chord
