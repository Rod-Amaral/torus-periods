import TorusFiveWingBlocks
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

def classOf (R:K→ℕ):=key (R 0) (R 1) (R 2)
def sound (n m:ℕ):Prop :=
   (n=3 → m=4) ∧ (n=6 → m=44) ∧ (n=9 → m=444 ∨ m=555)
instance (n m:ℕ):Decidable (sound n m):=by unfold sound;infer_instance

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192
theorem sound_case : ∀a b c:Fin 4,∀u:K,∀x y:Fin 4,let M:=stripe a b c
    thick M ∨ x.val<3 ∨ y.val<3 →
      sound (span M u) (classOf (shapes M x y u)):=by decide +kernel

def minBill (n x y:ℕ):ℕ:=
   if n=9 then (if x<2 ∨ y<2 then 17 else 0)
   else if n=6 then (if x=3 ∧ y=3 then 7 else if x=3 ∨ y=3 then 9 else 12)
   else if n=3 then (if x=3 ∧ y=3 then 0 else 9)
   else 0

theorem bill_case : ∀a b c:Type6,∀x y:Fin 4,∀n:Fin 10,
    sound n (key a b c) → minBill n x y≤later a b c x y:=by decide +kernel

theorem bill {s t:ℕ} (H:blocks M) (W:∀j,M j 0+M j 1+M j 2≤3)
    (L:thick M ∨ x<3 ∨ y<3) (X:x≤3) (Y:y≤3) (S:s≤3) (T:t≤3) (u:K):
    minBill (span M u) s t≤Demand (shapes M x y u) s t:=by
  obtain ⟨a,b,c,E⟩:=block_code H W
  have B (j:K):M j u≤3:=by have J:=H j u;omega
  have P:span M u<10:=by
    unfold span
    have:=B 0;have:=B 1;have:=B 2
    omega
  let R (j:K):Type6:=⟨shapes M x y u j,Nat.lt_succ_iff.mpr (small _ _ (B j))⟩
  apply bill_case (R 0) (R 1) (R 2) ⟨s,by omega⟩ ⟨t,by omega⟩ ⟨_,P⟩
  change sound (span M u) (classOf (shapes M x y u))
  rw [E] at L ⊢
  exact sound_case a b c u ⟨x,by omega⟩ ⟨y,by omega⟩ L

#print axioms bill

end Torus.Pencil.Fuse.Wing
