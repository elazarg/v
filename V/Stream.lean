import V.Stream.Sound
import V.Stream.Parser

namespace V.Stream

def Func.formula (f : Func) : String := f.work.bill.render 1

def Func.widthFormula (f : Func) : String := f.output.bill.render 1

end V.Stream
