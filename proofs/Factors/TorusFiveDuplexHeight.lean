import TorusFiveDuplexCorner
namespace Torus.Duplex
open Ovals Extension
variable {p a b j : ℕ}

variable {n:ℕ}

theorem separate (hp:p.Prime) (hn:0<n) (cn:p.Coprime n) :
    tau (6*p) (n*p) = tau (6*p) (2^(n.factorization 2)*3^(n.factorization 3)*p) := by
  let v := ordCompl[2] n
  let w := ordCompl[3] v
  have hv : 0<v := Nat.ordCompl_pos 2 hn.ne'
  have hw : 0<w := Nat.ordCompl_pos 3 hv.ne'
  have three := Nat.coprime_ordCompl Nat.prime_three hv.ne'
  change Nat.Coprime 3 w at three
  have two : Nat.Coprime 2 w :=
    (Nat.coprime_ordCompl Nat.prime_two hn.ne').of_dvd_right (Nat.ordCompl_dvd v 3)
  have last : p.Coprime w := cn.of_dvd_right ((Nat.ordCompl_dvd v 3).trans (Nat.ordCompl_dvd n 2))
  have g : v.factorization 3=n.factorization 3 := by
    have nd : ¬3∣2^(n.factorization 2) :=
      Nat.prime_three.coprime_iff_not_dvd.mp ((by decide : Nat.Coprime 3 2).pow_right _)
    unfold v
    rw [Nat.factorization_div (Nat.ordProj_dvd n 2),Finsupp.tsub_apply,
      Nat.factorization_eq_zero_of_not_dvd nd,Nat.sub_zero]
  have e : 3^(n.factorization 3)*w=v := by
    rw [←g];exact Nat.ordProj_mul_ordCompl_eq_self v 3
  have t : 2^(n.factorization 2)*3^(n.factorization 3)*p*w=n*p := by
    rw [mul_right_comm _ p w,mul_assoc _ (3^_) w,e,Nat.ordProj_mul_ordCompl_eq_self]
  have six : Nat.Coprime 6 w := two.mul_left three
  rw [←t]
  have := hp.pos
  exact strip _ _ _ (by positivity) (by positivity) hw
    ((six.mul_left last).mul_left (((two.pow_left _).mul_left (three.pow_left _)).mul_left last))

theorem divides (hn:0<n) (a b:ℕ) :
    2^a*3^b∣n ↔ a≤n.factorization 2 ∧ b≤n.factorization 3 := by
  rw [←Nat.prime_two.pow_dvd_iff_le_factorization hn.ne',
    ←Nat.prime_three.pow_dvd_iff_le_factorization hn.ne']
  exact ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,
    fun h => (((by decide : Nat.Coprime 2 3).pow_left a).pow_right b).mul_dvd_of_dvd_of_dvd h.1 h.2⟩

theorem heights (hp:p.Prime) (big:41≤p) (hn:0<n) (cn:p.Coprime n) :
    tau (6*p) (n*p)=6*(p+1) ↔ baseHeight p∣n ∧
      (Corner p ∨ baseHeight p*2∣n ∨ baseHeight p*3∣n) := by
  rw [separate hp hn cn,←Hit, classify hp big]
  unfold baseHeight
  rw [mul_right_comm _ _ 2,←pow_succ,mul_assoc _ _ 3,←pow_succ,divides hn,divides hn,divides hn]
  grind

theorem all_heights (hp:p.Prime) (big:41≤p) (sum:3*(p+1)≤2^lo p+3^mid p)
    (hn:0<n) (cn:p.Coprime n) :
    tau (6*p) (n*p)=6*(p+1) ↔ baseHeight p∣n := by
  rw [heights hp big hn cn]
  exact ⟨And.left,fun h => ⟨h,Or.inl (corner hp big sum)⟩⟩

#print axioms heights
#print axioms all_heights
end Torus.Duplex
