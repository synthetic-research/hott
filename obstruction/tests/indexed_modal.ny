import "indexed"
import "modal"
import "outer_fragment"

def no_crisp_indexed (claim :♭| IndexedBisimulationPrinciple) : Empty
  ≔ separate_crisp
      (indexed_collision claim K Unit R counter_bisim k0 k1 () () ())

def no_crisp_forward (claim :♭| IndexedForwardLifting) : Empty
  ≔ separate_crisp
      (forward_collision claim K Unit R counter_bisim k0 k1 () () ())
