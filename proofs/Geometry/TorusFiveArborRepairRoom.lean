import TorusFiveArborRepairShape
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Repair
open Torus.Chain Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

variable {x y v₀:ι→ZMod p} {t₀ u₀:ZMod p} {S:Event ι p} {F G:Finset (Event ι p)}

def Room (p a d:ℕ) (g:ι→Point):Prop:=
  ∀i j,i≠j → (p:ℤ)^(a-1)∣(g j).1-(g i).1 ∨ Gap p (a-1) (d+1) (g i) (g j)

omit [Fact p.Prime] in
theorem outside (V:Gap p (a-1) (d+1) (g i) (g j)):
    clash p a d g i j=∅:=by
  apply Set.eq_empty_of_forall_notMem
  intro x H
  obtain ⟨e,J,K,L⟩:=V
  apply L
  have P:=(old (b:=a+d) (g j) (x j)).sub (old (b:=a+d) (g i) (x i))
  exact (P.of_dvd (pow_dvd_pow _ (show e+(d+1)+1≤a+d by omega))).dvd_iff.mp
    (close H (by omega) K)

omit [Fact p.Prime] in
theorem inside (ha:0<a) (U:(p:ℤ)^(a-1)∣(g j).1-(g i).1):
    x∈clash p a d g i j ↔ (add p (a+d) (g i) (x i)).2≡(add p (a+d) (g j) (x j)).2
      [ZMOD (p:ℤ)^(a+d+1)]:=by
  rw [Int.modEq_iff_dvd]
  constructor
  · intro H
    simpa only [show a-1+(d+1)+1=a+d+1 by omega] using close H (show a-1<a by omega) U
  rintro T ⟨e,J,_,K⟩
  exact K ((pow_dvd_pow _ (by omega:e+(d+1)+1≤a+d+1)).trans T)

theorem higher (V:A.2≡B.2 [ZMOD (p:ℤ)^b]) (u v:ZMod p):
    (add p b A u).2≡(add p b B v).2 [ZMOD (p:ℤ)^(b+1)] ↔
      v-u=↑((A.2-B.2)/(p:ℤ)^b):=by
  have H:=Int.mul_ediv_cancel' (Int.modEq_iff_dvd.mp V.symm)
  have G:(add p b B v).2-(add p b A u).2=
      (p:ℤ)^b*((v.val:ℤ)-u.val-(A.2-B.2)/(p:ℤ)^b):=by
    simp only [add]
    linear_combination H
  rw [Int.modEq_iff_dvd,G,pow_succ,
    Int.mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero)),
    ←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
  simp [eq_comm]

theorem pair_shape (ha:0<a) (R:Room p a d g) (ij:i≠j)
    (N:clash p a d g i j≠∅):Equation (clash p a d g i j):=by
  rcases R i j ij with U|U
  · obtain ⟨x,H⟩:=Set.ne_empty_iff_nonempty.mp N
    have V:=(inside ha U).mp H
    have K:=((old _ _).symm.trans ((V.of_dvd (pow_dvd_pow _ (Nat.le_succ (a+d)))).trans (old _ _)))
    refine ⟨i,i,j,0,↑(((g i).2-(g j).2)/(p:ℤ)^(a+d)),ij,ij,?_⟩
    ext y
    simpa only [Set.mem_ofPred_eq,zero_mul,sub_zero] using
      (inside (d:=d) (x:=y) ha U).trans (higher K _ _)
  exact False.elim (N (outside U))

#print axioms pair_shape

end Repair

end Torus.Compression
