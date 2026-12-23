import TorusFiveEnvCompress
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

/- The index of a multiset 0 ≤ l ≤ m ≤ n, ordered by largest element
   and then by middle element. Each entry takes five bits. -/
def place (a b c:ℕ) : ℕ:=
   let l:=low3 a b c
   let m:=mid3 a b c
   let n:=high3 a b c
   n*(n+1)*(n+2)/6 + m*(m+1)/2 + l

def spot (x y:ℕ):ℕ:= (max x y)*(max x y+1)/2+min x y
def cell (v n:ℕ):ℕ:=(v >>> (5*n))%32

def cost (a b c:ℕ):ℕ:=cell
   700655629788317911127210807515170868659870170746518963233311569148738452180322812928
   (place a b c)

def later (a b c x y:ℕ) : ℕ:=cell
   149188538732990427602999979195958554788010087579427966286121786630839388507183864243060446188974410367834477117012090573038562766169449771664988623122420339572409687621222346312031830546445560080662801060922261466132043357329647413106048192556133290101447710911775849987136412998977433579562454988895288201982804859981460537996069217927234744051052943814389297348488304240441513769739532405742921380120645119605407814302984003787436202821969553026238776691721308796511157186096782138380738460141174755015011228327252260325350293921506979142262858779013126660265685479340957806774406617978623465346314505813628529657671735847819814804733132334062440499224624017019999372450158144935437296152286796796245182584067858482526215505719135506786748851048658215726470113188584972458047029675663835946929846302443639725383141276310514774327461314297856
   (10*place a b c+spot x y)

set_option synthInstance.maxSize 5000
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem credit : ∀a b c:Type6,∀x y:Fin 4,
    cost a b c ≤ x.val+y.val+later a b c x y:=by decide +kernel

theorem base_case : ∀a b c:Type6,∀x y z:Fin 4,
    flex (key a b c) (low3 x y z) (mid3 x y z) (high3 x y z)=true →
    cost a b c ≤ x.val+y.val+z.val:=by decide +kernel

theorem allow : ∀a b c:Type6,∀x y:Fin 4,
    cost (pick a true) (pick b true) (pick c true) ≤
      cost (pick a false) b c ∧
    later a b c x y ≤ later (pick a false) b c x y:=by decide +kernel

theorem swap : ∀a b c:Type6,∀x y:Fin 4,
    cost a b c=cost b c a ∧ later a b c x y=later b c a x y:=by decide +kernel

#print axioms credit
#print axioms base_case

end Torus.Pencil.Fuse.Wing
