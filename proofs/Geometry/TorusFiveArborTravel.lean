import TorusFiveArborWide
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def stepCode (M:Map') (x y:ℕ) (u i:K):=
   pointCode (M i u) (slack x (beam (loadMap M) i u 1)) (slack y (beam (loadMap M) i u 2))
def profileOf (M:Map') (x y:ℕ) (u:K) :=arrangementOf (stepCode M x y u)
def category (n:ℕ):List Vec :=
   match n with
   | 1=>[(192,192,192)]
   | 2=>[(0,0,1793),(0,0,1792)]
   | 4=>[(16,1792,1792),(17,1793,1793),(16,352,1792),(17,353,1793)]
   | _=>[]

def displays (M:Map') (x y n:ℕ):Prop :=
  let f:=span (loadMap M)
  let W:=profileOf M x y
  match n with
  | 1 => arrangementOf f=(0,9,9) ∧ ∀u:K,f u=9 → W u∈category 1
  | 2 => arrangementOf f=(0,4,5) ∧ ∀u:K,f u=4 → W u∈category 2
  | 4 => arrangementOf f=(0,0,9) ∧ ∀u:K,f u=9 → W u∈category 4
  | _ => arrangementOf f=(0,0,9)

set_option synthInstance.maxSize 5000
instance (M:Map') (x y n:ℕ):Decidable (displays M x y n):=by
  unfold displays;dsimp only;split <;> infer_instance
def showAt (a b c:Vec) (x y w n:ℕ):Prop:=
   fitsRow (trio a b c) x y w id → displays (trio a b c) x y n
instance (a b c:Vec) (x y w n:ℕ):Decidable (showAt a b c x y w n):=by unfold showAt;infer_instance

def verifiedAt (s:Vec) (x y w n:ℕ):Prop :=
  deck s.1≠[] ∧ deck s.2.1≠[] ∧ deck s.2.2≠[] ∧
  ∀a∈deck s.1,∀b∈deck s.2.1,∀c∈deck s.2.2,showAt a b c x y w n
instance (s:Vec) (x y w n:ℕ):Decidable (verifiedAt s x y w n):=by unfold verifiedAt;infer_instance

theorem travel (cap:Plan z B C) (g:d+1≤B) (h:K) (p:ℤ) (u i:K):
    let R:=stepCode (layout z C h p d) (avail z C h p (d+1) 1) (avail z C h p (d+1) 2) u
    extraDeck (R i)≠[] → encode (layout z C h (addDigit p d u) (d+1) i)∈extraDeck (R i):=by
  simp only [stepCode,layoutSize,show d+2=d+1+1 from rfl,←nextRoom]
  obtain ⟨S,P⟩:=gather cap h i (addDigit p d u) (by omega : d≤B)
  exact wideRule P (refines (p:=p) (u:=u) cap (by omega : d≤B) P)
    (roomAt_le _ _ _ _ _ _ _) (roomAt_le _ _ _ _ _ _ _) (canPay cap h i _ g)

#print axioms travel

end Torus.Pencil.Fuse.Arbor
