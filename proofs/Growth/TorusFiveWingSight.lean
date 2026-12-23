import TorusFiveWingSplit
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

def counts (z:ℕ→ℤ) (h:K) (p:ℤ) (d:ℕ) : Map':=fun i u=>tag z h i p d u

theorem hits_eq (z:ℕ→ℤ) (h i:K) (d:ℕ) (E:p ≡ q [ZMOD (3:ℤ)^d]):
    hits z h i p d=hits z h i q d:=by
  unfold hits
  refine sum_congr rfl fun _ _=> sum_congr rfl fun _ _=>?_
  split
  next v=>exact (ite_eq_left (v.trans E)).symm
  next v=>exact (ite_eq_right (fun g=>v (g.trans E.symm))).symm

theorem aug_plus (p:ℤ) (d:ℕ) (u v:K):
    augment (augment p d u) d v ≡ augment p d (u+v) [ZMOD (3:ℤ)^(d+1)]:=by
  have E: ((u.val:ℤ)+v.val) ≡ (u+v).val [ZMOD 3]:=by
    rw [show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff]
    simp
  unfold augment
  rw [add_assoc,←mul_add,pow_succ]
  exact (E.mul_left').add_left p

theorem aug_shift (p:ℤ) (d:ℕ) (u r:K):
    augment (augment p (d+1) u) d r ≡ augment p d r [ZMOD (3:ℤ)^(d+1)]:=by
  exact Int.modEq_iff_dvd.mpr ⟨-(u.val:ℤ),by unfold augment;ring⟩

theorem far_shift (z:ℕ→ℤ) (h:K) (p:ℤ) (d:ℕ) (u r:K):
    farther z h (augment p (d+1) u) d r=farther z h p d r:=by
  unfold farther strip bulk
  congr 1 <;> exact sum_congr rfl (fun _ _=>hits_eq _ _ _ _ (aug_shift _ _ _ _))

theorem at_digit (z:ℕ→ℤ) (h i:K) (p:ℤ) (d:ℕ) (u r:K):
    outside z h i (augment p (d+1) u) d r=
    farther z h p d r+3*beam (counts z h p (d+1)) i u r:=by
  rw [split_cost,far_shift]
  unfold nearer beam counts tag
  rw [hits_eq z h (i+1) _ (aug_plus p (d+1) u r),
      hits_eq z h (i-1) _ (aug_plus p (d+1) u (-r)),sub_eq_add_neg u r]

theorem census (z:ℕ→ℤ) (h i:K) (p:ℤ) (d:ℕ):
    (∑u:K,tag z h i p (d+2) u)=hits z h i p (d+2):=by
  simp only [tag_count]
  rw [sum_comm,hits_count]
  refine sum_congr rfl fun j _=>?_
  rw [sum3 _ 0,zero_add,show (0:K)-1=2 by decide,total]

theorem active (z:ℕ→ℤ) (h i:K) (p:ℤ) (d:ℕ):
    ActiveAt z h i p d ↔ 0<hits z h i p (d+2):=by
  rw [hits_count]
  unfold ActiveAt
  constructor
  · rintro ⟨j,k,H⟩
    exact (card_pos.mpr ⟨k,H⟩).trans_le
      (single_le_sum (f:=fun t=>#(take z h i p d t)) (fun _ _=>Nat.zero_le _) (mem_univ j))
  intro V
  by_contra! L
  have E (j:K):take z h i p d j=∅:=eq_empty_of_forall_notMem (L j)
  simp [E] at V

#print axioms at_digit
#print axioms census

end Torus.Pencil.Fuse.Wing
