import TorusFiveArborPoolDense
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Packing
open Torus.Branch
variable {F:ι→ℕ} {cols heights:ι→ℤ} {S:Finset ι} {t:ℕ}

namespace Profile
open Torus.Compression.Sums
variable {x y u v:ℕ}

noncomputable def level (p:ℕ) [Fact p.Prime] (r:ℕ):ℕ→Finset ι→(ι→ℤ)→ℕ
  | 0,S,_=>p^r*Sums.units p r S.card
  | d+1,S,L=>∑i:ZMod p,level p r d (child p S L i) (tail p L)

def Test (p k:ℕ) [Fact p.Prime] (S:Finset ι) (L:ι→ℤ) (n:ℕ):Prop:=
  ∀r d:ℕ,r+d=k → level p r d S L≤p^k*n

theorem total (S:Finset ι) (cols:ι→ℤ):
    (∑i:ZMod p,(child p S cols i).card)=S.card:=by
  simp [Branch.child,sum_card_fiberwise_eq_card_filter]

theorem zero (d:ℕ) (S:Finset ι) (cols:ι→ℤ):level p 0 d S cols=S.card:=by
  induction d generalizing S cols with
  | zero=>simp [level,Sums.units]
  | succ d ih=>simp only [level,ih,total]

theorem size (d:ℕ) (S:Finset ι) (cols:ι→ℤ):S.card≤level p r d S cols:=by
  induction d generalizing S cols with
  | zero=>rw [level];exact units_le.mp le_rfl
  | succ d ih=>
    rw [level]
    exact (total S cols).symm.le.trans (sum_le_sum fun _ _=>ih _ _)

theorem multiple (d:ℕ) (S:Finset ι) (cols:ι→ℤ):p^r∣level p r d S cols:=by
  induction d generalizing S cols with
  | zero=>rw [level];exact dvd_mul_right _ _
  | succ d ih=>rw [level];exact dvd_sum fun _ _=>ih _ _

theorem weight (L:r+d=k):
    level p r d S cols≤p^k*need p k S cols:=by
  induction d generalizing S cols k with
  | zero=>
    rw [add_zero] at L
    subst k
    rw [level]
    apply Nat.mul_le_mul_left
    rw [units_le]
    induction r generalizing S cols with
    | zero=>simp [need]
    | succ r ih=>
      have R:(∑i:ZMod p,need p r (child p S cols i) (tail p cols))≤need p (r+1) S cols*p:=
        (ceil_iff _ _ _).mp (by rw [←need])
      rw [pow_succ,mul_assoc,mul_comm p]
      apply le_trans _ (Nat.mul_le_mul_left _ R)
      rw [mul_sum]
      exact (total S cols).symm.le.trans (sum_le_sum fun _ _=>ih)
  | succ d ih=>
    subst k
    have R:(∑i:ZMod p,need p (r+d) (child p S cols i) (tail p cols))≤
        need p (r+d+1) S cols*p:=(ceil_iff _ _ _).mp (by rw [←need])
    rw [level,←add_assoc,pow_succ,mul_assoc,mul_comm p]
    apply le_trans _ (Nat.mul_le_mul_left _ R)
    rw [mul_sum]
    exact sum_le_sum fun _ _=>ih rfl

#print axioms weight

end Profile

end Packing

end Torus.Compression
