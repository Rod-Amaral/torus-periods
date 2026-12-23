import TorusFiveWingRegister
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

def SameBase (z:ℕ→ℤ) (p:ℤ):Prop:=∀h i:K,hits z h i p 2=9

theorem SameBase.fixed (H:SameBase z p) (h i u:K):
    hits z h i (augment p 2 u) 2=9:=by
  rw [←hits_eq z h i 2 (p:=p) (q:=augment p 2 u) (keep p 0 u)]
  exact H h i

theorem SameBase.empty (H:SameBase z p) (h r:K) (N:r≠0):strip z h p 1 r=0:=by
  have B (i j k:K):¬z (addr h i j k) ≡ augment p 1 r [ZMOD (3:ℤ)^2]:=by
    intro W
    have D:=Int.modEq_iff_dvd.mp ((hit_all (d:=0) (H h i) j k).symm.trans W)
    simp only [augment,add_sub_cancel_left] at D
    rcases digits r with F|F|F
    · contradiction
    · rw [F] at D;exact (by decide:¬(3:ℤ)^2 ∣ 3^1*((1:K).val:ℤ)) D
    rw [F] at D;exact (by decide:¬(3:ℤ)^2 ∣ 3^1*((2:K).val:ℤ)) D
  simp only [strip,bulk,hits,show (1:ℕ)+1=2 by decide,B,↓reduceIte,sum_const_zero]

theorem SameBase.charge (H:SameBase z p) (h i u r:K) (N:r≠0):
    outside z h i (augment p 2 u) 1 r=3*beam (counts z h p 2) i u r:=by
  rw [at_digit z h i p 1 u r,farther,H.empty _ _ N,H.empty _ _ (neg_ne_zero.mpr N),
    zero_add,zero_add]

def slot (n:ℕ) := (27-3*n)/9
def tokens (M:Map') (u i:K) := token (M i u) (slot (beam M i u 1)) (slot (beam M i u 2))
def signature (M:Map') (u:K) :=classOf (tokens M u)
def lines (z:ℕ→ℤ) (h:K) (p:ℤ) (d:ℕ):Map':=fun i=>future z h i p d

theorem registered_for (H:Feasible 3 4 9 z) (E:SameBase (trim z) p) (h i u:K):
    registered (tokens (counts (trim z) h p 2) u i) (lines (trim z) h (augment p 2 u) 1 i)=true:=by
  have V:=register H (E.fixed h i u)
  unfold left at V
  rw [E.charge _ _ _ _ (by decide),E.charge _ _ _ _ (by decide)] at V
  exact V

def GoodStart (M:Map'):Prop:=space M 9 9 ∧ ∀u i:K,tokens M u i≠8
instance (M:Map'):Decidable (GoodStart M):=by unfold GoodStart;infer_instance

theorem initial (H:Feasible 3 4 9 z) (E:SameBase (trim z) p) (h:K):
    GoodStart (counts (trim z) h p 2):=by
  have cap:FitsSlots 3 4 4 (trim z):=Feasible.slots (b:=4) (by decide:0<4) H
  constructor
  · intro i u W
    have V:ActiveAt (trim z) h i (augment p 2 u) 1:=(active _ _ _ _ 1).mpr W
    have T (r:K) (N:r≠0):beam (counts (trim z) h p 2) i u r≤9:=by
      have A:=cover_cost cap (by decide) V r (.inl N)
      rw [E.charge _ _ _ _ N] at A
      omega
    exact ⟨T 1 (by decide),T 2 (by decide)⟩
  intro u i N
  have V:=registered_for H E h i u
  rw [N] at V
  exact Bool.noConfusion (show false=true from V)

#print axioms initial

end Torus.Pencil.Fuse.Wing
