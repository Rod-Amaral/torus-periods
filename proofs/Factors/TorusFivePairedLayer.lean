import TorusFivePairedBill

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

def shell (a k : ℕ) := (univ : Finset (Fin (W a))).filter fun i =>
  (2:ℤ)^k ∣ i.val ∧ ¬(2:ℤ)^(k+1) ∣ i.val

theorem shell_size (hi : k≤a) : (shell a k).card*2^k=2^a := by
  have cnt {j : ℕ} (hj : j≤a+1) :
      (univ.filter fun i : Fin (W a) => (2:ℤ)^j ∣ (i.val:ℤ)).card=2^(a+1-j) := by
    simpa only [Nat.cast_ofNat] using count_dvd Nat.prime_two hj
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun i : Fin (W a) => (2:ℤ)^k ∣ (i.val:ℤ))
    (fun i => (2:ℤ)^(k+1) ∣ (i.val:ℤ))
  rw [filter_filter,filter_filter,cnt (show k≤a+1 by omega)] at h
  have e (i : Fin (W a)) : ((2:ℤ)^k ∣ (i.val:ℤ) ∧ (2:ℤ)^(k+1) ∣ (i.val:ℤ)) ↔
      (2:ℤ)^(k+1) ∣ (i.val:ℤ) := ⟨And.right,fun hd =>
    ⟨(pow_dvd_pow _ (Nat.le_succ k)).trans hd,hd⟩⟩
  simp_rw [e] at h
  rw [cnt (show k+1≤a+1 by omega)] at h
  have v := congrArg (·*2^k) h
  change (2^(a+1-(k+1))+(shell a k).card)*2^k=2^(a+1-k)*2^k at v
  rw [add_mul,Nat.succ_sub_succ_eq_sub,Nat.pow_sub_mul_pow _ hi,
    Nat.pow_sub_mul_pow _ (show k≤a+1 by omega),pow_succ] at v
  omega

variable {u : ℤ} {S T : Finset (ZMod p)}
noncomputable def Board.around (B : Board a p) (z : ZMod p) (l : ℕ) (b : ℤ) (r : ZMod p) :=
  univ.filter fun i => B.X i=r ∧ B.Y i=z ∧ Agree l b (B.x i) ∧ ¬Agree (a+1) b (B.x i)

theorem Fork.layer (d : Fork B z b l u S T) (odd : 2<p) (r : ZMod p)
    (lo : l≤k) (hi : k≤a) :
    2^a ≤ ((B.around z l b r).filter fun i =>
      Agree k b (B.x i) ∧ ¬Agree (k+1) b (B.x i)).card * 2^k := by
  rw [←shell_size hi]
  apply Nat.mul_le_mul_right
  have pos : 0<W a := by unfold W;positivity
  apply Finset.card_le_card_of_surjOn fun i => Relations.red pos (B.x i-b)
  intro w hw
  obtain ⟨x,nx⟩ := (mem_filter.mp hw).2
  have bc : Agree k b (b+w.val) := by rw [Agree,Int.modEq_iff_dvd,add_sub_cancel_left];exact x
  obtain ⟨F,f⟩ := d.present odd (down bc lo)
  have he := (f.loc r).symm
  have hk := bc.trans (down he (show k≤a+1 by omega))
  have nk : ¬Agree (k+1) b (B.x (F r)) := by
    intro e
    apply nx
    simpa using Int.modEq_iff_dvd.mp (e.trans (down he (by omega)).symm)
  refine ⟨F r,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,f.x r,f.y r,down hk lo,
    fun h => nk (down h (by omega))⟩,hk,nk⟩,?_⟩
  have eq : B.x (F r)-b ≡ w.val [ZMOD W a] := by
    simp only [W,Nat.cast_pow,Nat.cast_ofNat]
    simpa using (f.loc r).sub_right b
  apply Fin.ext
  exact (Int.natCast_modEq_iff.mp ((Relations.red_eq pos _).trans eq)).eq_of_lt_of_lt
    (Fin.isLt _) w.isLt

#print axioms Fork.layer
end Torus.Paired
