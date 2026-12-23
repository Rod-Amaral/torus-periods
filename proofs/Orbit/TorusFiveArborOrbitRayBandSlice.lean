import TorusFiveArborOrbitRaySaddleLevel
namespace Torus.Cutoff
open Finset
variable {a b d m n k p q t j r l h:ℕ}

open Ovals Extension
variable {S T:ℕ}


def Slice (m p d T:ℕ):Prop :=
  0<T ∧ ∀k:ℕ, d≤tau (m*p) (p+p^2*(k+T)) ↔ d≤tau (m*p) (p+p^2*k)

def Layer (m p d T:ℕ):Prop :=
  ∀n,0<n→p.Coprime n→(d≤tau (m*p) (n*p) ↔ d≤tau (m*p) (n.gcd T*p))

theorem of_global (hp:p.Prime) (H:Period (m*p) d (p^2*T)):Slice m p d T:=by
  refine ⟨Nat.pos_of_mul_pos_left H.1,fun k=>?_⟩
  rw [Nat.mul_add,←Nat.add_assoc]
  exact H.2 _ (Nat.add_pos_left hp.pos _)

theorem Slice.move (h : Slice m p d T) (hm : 1<m) (hp : p.Prime)
    (large : 2*m<p) (hn : 0<n) (cn : p.Coprime n) :
    d≤tau (m*p) ((n+p*T)*p) ↔ d≤tau (m*p) (n*p) := by
  obtain ⟨_,co,e⟩ := middle_spec hm hp large
  have per := (formula_period (m*p) (hm.trans_le (Nat.le_mul_of_pos_right _ hp.pos))).1.1
  rw [e] at per
  have d := detects_of_period hm hp per
  obtain ⟨x,hx,he⟩ := Nat.chineseRemainder co 1 n
  have pos : 0<x := by
    by_contra! no
    rw [show x=0 by omega] at hx
    have := hx.gcd_eq
    rw [Nat.gcd_zero_left,Nat.gcd_one_left] at this
    exact hp.ne_one this
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' (show 1≤x by omega)).mp hx.symm
  have eq : x=1+p*k := by omega
  have a : p.Coprime x := by rw [Nat.Coprime,Nat.gcd_comm,hx.gcd_eq,Nat.gcd_one_left]
  have add {y : ℕ} (cy : p.Coprime y) : p.Coprime (y+p*T) := by
    have e : y+p*T ≡ y [MOD p] := by
      rw [mul_comm p T]
      exact (Nat.modEq_add_mul_modulus_iff.mpr (Nat.ModEq.refl _)).symm
    rw [Nat.Coprime,Nat.gcd_comm,e.gcd_eq,Nat.gcd_comm]
    exact cy
  rw [←d.congr pos a hn cn he,←d.congr (Nat.add_pos_left pos _) (add a)
      (Nat.add_pos_left hn _) (add cn) (he.add_right (p*T)),eq]
  rw [show (1+p*k+p*T)*p=p+p^2*(k+T) by ring,show (1+p*k)*p=p+p^2*k by ring]
  exact h.2 k

theorem Slice.reduce (h : Slice m p d T) (hm : 1<m) (hp : p.Prime)
    (large : 2*m<p) : Layer m p d T := by
  intro n hn cn
  let M := p*T
  have pos : 0<M := Nat.mul_pos hp.pos h.1
  have size := hm.trans_le (Nat.le_mul_of_pos_right _ hp.pos)
  have hg := Nat.gcd_pos_of_pos_left M hn
  have cg := cn.of_dvd_right (Nat.gcd_dvd_left n M)
  have eq : n.gcd M = n.gcd T := cn.gcd_mul_left_cancel_right T
  rw [←eq]
  refine ⟨fun B=>?_,fun B=>B.trans (mono_height size (Nat.mul_pos hg hp.pos)
    (Nat.mul_dvd_mul_right (Nat.gcd_dvd_left _ _) p))⟩
  have times (k : ℕ) :
      d≤tau (m*p) ((n.gcd M + M*k)*p) ↔ d≤tau (m*p) (n.gcd M*p) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have co : p.Coprime (n.gcd M+M*k) := by
        have v : n.gcd M+M*k ≡ n.gcd M [MOD p] := by
          rw [show M*k=T*k*p by unfold M;ring]
          exact (Nat.modEq_add_mul_modulus_iff.mpr (Nat.ModEq.refl _)).symm
        rw [Nat.Coprime,Nat.gcd_comm,v.gcd_eq,Nat.gcd_comm]
        exact cg
      rw [Nat.mul_succ,←Nat.add_assoc]
      exact (h.move hm hp large (Nat.add_pos_left hg _) co).trans ih
  obtain ⟨x,hx,hg'⟩ := Nat.chineseRemainder' (n:=n) (m:=M)
    (show 0 ≡ Nat.gcd n M [MOD Nat.gcd n M] from Nat.modulus_modEq_zero.symm)
  have he : Nat.gcd n M ≡ x + n*M [MOD M] := Nat.modEq_add_mul_modulus_iff.mpr hg'.symm
  have le : Nat.gcd n M ≤ x+n*M := by
    have := Nat.le_of_dvd hn (Nat.gcd_dvd_left n M)
    have := Nat.le_mul_of_pos_right n pos
    omega
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' le).mp he
  have hd : n ∣ x + n*M :=
    Nat.dvd_add (Nat.modEq_zero_iff_dvd.mp hx) (Nat.dvd_mul_right _ _)
  rw [show x+n*M = Nat.gcd n M + M*k by omega] at hd
  exact (times k).mp (B.trans (mono_height size (Nat.mul_pos hn hp.pos)
    (Nat.mul_dvd_mul_right hd p)))

end Torus.Cutoff
