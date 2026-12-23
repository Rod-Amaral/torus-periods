import TorusFiveWingSigned
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

def forms (n:ℕ):List Vec:=
   match n with
   | 1 => [(0,900,1801),(300,1200,1202),(300,1200,1203),(300,1200,1204),
           (300,600,1805),(300,600,1806),(400,1100,1203),(807,807,1108),
           (500,1009,1210),(500,1009,1211),(500,1000,1203),(700,800,1203),
           (700,807,1210),(700,807,1212),(800,913,1000),(807,913,1000),
           (807,914,1000),(600,914,1212),(600,900,1203),(600,914,1200),
           (600,914,1210),(600,914,1211),(900,913,914),(914,914,914)]
   | 2 => [(807,807,1108),(300,1200,1203),(300,1200,1204),(600,914,1212),
           (600,900,1203),(600,914,1200),(600,914,1210),(600,914,1211),
           (900,913,914),(914,914,914)]
   | 3 => [(0,1300,1400),(300,1200,1203),(300,1200,1204),(600,914,1212),
           (600,900,1203),(600,914,1200),(600,914,1210),(600,914,1211),
           (900,913,914),(914,914,914)]
   | 4 => [(0,1200,1515),(0,1316,1400)]
   | 5 => [(0,1200,1517),(0,1318,1419)]
   | 6 => [(0,600,1820),(0,921,1522),(300,300,1820),(0,700,1723),
           (0,824,1600)]
   | 7 => [(0,600,1823),(300,300,1825)]
   | 8 => [(0,0,1226),(0,627,627),(0,0,1228),(300,300,627)]
   | 9 => [(0,0,300)]
   | _ => []

def cardId (M:Map') (x y:ℕ) (u:K):ℕ:=
   100*span (loadMap M) u+ruleId (arrangementOf (score M x y u)) rulebook

def record (M:Map') (x y:ℕ) := arrangementOf (cardId M x y)

def records (a b x y n:ℕ):Prop :=
   ∀r∈available a,r.2.1≤r.1 → r.2.2≤r.1 → ∀s∈available b,∀t∈available b,
     within (trio r s t) x y → record (trio r s t) x y∈forms n

set_option synthInstance.maxSize 5000
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
instance (a b x y n:ℕ):Decidable (records a b x y n):=by unfold records;infer_instance

theorem form60 : records 5 6 0 0 6:=by decide +kernel
theorem form70 : records 5 6 0 1 7:=by decide +kernel
theorem form71 : records 5 6 1 0 7:=by decide +kernel
theorem form80 : records 0 3 0 0 8:=by decide +kernel
theorem form81 : records 3 1 0 0 8:=by decide +kernel
theorem form90 : records 1 0 0 0 9:=by decide +kernel

#print axioms form60
#print axioms form81

end Torus.Pencil.Fuse.Wing
