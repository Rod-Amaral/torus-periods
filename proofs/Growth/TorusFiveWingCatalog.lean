import TorusFiveWingMark
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

def token (n x y:ℕ) : ℕ :=
  if n=0 then 0
  else if n=3 then if x=3 ∧ y=3 then 2 else 1
  else if n=6 then if x=3 ∧ y=3 then 5 else if x=3 ∨ y=3 then 4 else 3
  else if n=9 then if x=3 ∧ y=3 then 7 else if 2≤x ∧ 2≤y then 6 else 8
  else 8

def childKey (M:Map') (x y:ℕ) (u:K) := classOf (shapes M x y u)
def catalog (t a b c:ℕ):Bool:=
  match t with
  | 0 => a==0 && b==0 && c==0
  | 1 => a==0 && b==0 && c==4
  | 2 => a==0 && b==0 && c==5
  | 3 => a==0 && b==0 && c==44
  | 4 => a==0 && ((b==0 && c==44)||(b==4 && c==4))
  | 5 => a==0 && ((b==0 && c==55)||(b==4 && c==4))
  | 6 => a==0 && ((b==111 && c==222)||(b==112 && c==122))
  | 7 => (a==0 && ((b==111 && c==222)||(b==112 && c==122))) ||
         (a==1 && ((b==11 && c==233)||(b==22 && c==112)))
  | _ => false

def sortCode (t a b c:ℕ):Bool:=
  catalog t (low3 a b c) (mid3 a b c) (high3 a b c)
def registered (t:ℕ) (f:K→ℕ):Bool:=sortCode t (f 0) (f 1) (f 2)

def mass (a:ℕ):ℕ:=if a=0 then 0 else if a=1 then 1 else if a≤3 then 2 else 3
def points (k:ℕ):ℕ:=mass (k/100)+mass (k/10%10)+mass (k%10)
theorem weigh : ∀a b c:Type6,
    points (key a b c)=mass a+mass b+mass c:=by decide +kernel

theorem weigh_n (n f:ℕ) (H:n≤3):mass (top n f)=n:=by
  interval_cases n <;> simp [top,basic,alt,mass] <;> split <;> decide

theorem points_col (H:∀j u,M j u≤3) (x y:ℕ) (u:K):points (childKey M x y u)=span M u:=by
  let R (j:K):Type6:=⟨next M x y j u,Nat.lt_succ_iff.mpr (small _ _ (H j u))⟩
  have E:=weigh (R 0) (R 1) (R 2)
  change points (childKey M x y u)=mass (next M x y 0 u)+mass (next M x y 1 u)+
    mass (next M x y 2 u) at E
  rw [E,span,next,next,next,weigh_n _ _ (H _ _),weigh_n _ _ (H _ _),weigh_n _ _ (H _ _)]

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192
theorem partial_case : ∀a b c:Fin 4,∀x y:Fin 4,let M:=stripe a b c
    let n:=span M 0+span M 1+span M 2
    n<9 → space M x y → registered (token n x y) (childKey M x y)=true:=by decide +kernel

def fork (e:Bool):Letter:=if e then 5 else 6
theorem whole_case : ∀a b c:Bool,∀u v w:K,∀x y:Fin 4,
    let M:=picture (fork a) (fork b) (fork c) u v w
    space M x y → registered (token 9 x y) (childKey M x y)=true:=by decide +kernel

#print axioms points_col
#print axioms partial_case
#print axioms whole_case

end Torus.Pencil.Fuse.Wing
